#!/usr/bin/env bash
# Standalone stock-Lean-4 kernel & axiom verifier for aimbit-ni/math.
# Discovers entries dynamically from `lakefile.toml` (no separate project list or hardcoded counts).
#
# Usage:
#   bash scripts/verify_all.sh [--axioms-only] [entries/<slug> ...]
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
EXPECTED_LEAN_VER="$(sed -E 's/^.*:v?//' "$ROOT/lean-toolchain" | tr -d '[:space:]')"

AXIOMS_ONLY=0
FILTERS=()
for arg in "$@"; do
  if [[ "$arg" == "--axioms-only" ]]; then
    AXIOMS_ONLY=1
  elif [[ "$arg" == -* ]]; then
    echo "usage: bash scripts/verify_all.sh [--axioms-only] [entries/<slug> ...]" >&2
    exit 2
  else
    FILTERS+=("${arg%/}")
  fi
done

is_lean4_tool() {
  local name="$1" cand="$2"
  [[ -x "$cand" ]] || return 1
  if [[ "$name" == "lean" ]]; then
    "$cand" --version 2>/dev/null | grep -q "Lean (version 4" &&
      [[ "$("$cand" --short-version 2>/dev/null)" == "$EXPECTED_LEAN_VER" ]]
  else
    "$cand" --version 2>/dev/null | grep -q "Lake version"
  fi
}

resolve_bin() {
  local name="$1" env_val="$2" cand
  for cand in \
    "$env_val" \
    "$HOME/.elan/bin/$name" \
    "$HOME/.elan/toolchains/leanprover--lean4---v$EXPECTED_LEAN_VER/bin/$name" \
    "$(command -v "$name" 2>/dev/null || true)"; do
    if [[ -n "$cand" ]] && is_lean4_tool "$name" "$cand"; then
      printf '%s\n' "$cand"
      return 0
    fi
  done
  echo "error: Lean 4 '$name' ($EXPECTED_LEAN_VER) not found in ~/.elan or PATH" >&2
  exit 2
}

LEAN_BIN="$(resolve_bin lean "${LEAN_BIN:-}")"
LAKE_BIN="$(resolve_bin lake "${LAKE_BIN:-}")"
export LEAN_BIN LAKE_BIN AXIOMS_ONLY

python3 - ${FILTERS[@]+"${FILTERS[@]}"} <<'PY'
from pathlib import Path
import os
import re
import subprocess
import sys
import tempfile
import tomllib

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
lean_bin = os.environ["LEAN_BIN"]
lake_bin = os.environ["LAKE_BIN"]
axioms_only = os.environ["AXIOMS_ONLY"] == "1"
raw_filters = [f.removeprefix("./") for f in sys.argv[1:]]

cfg = tomllib.loads(Path("lakefile.toml").read_text(encoding="utf-8"))
libs = cfg.get("lean_lib", [])
if not libs:
    sys.exit("No [[lean_lib]] entries found in lakefile.toml")

if raw_filters:
    selected = []
    for f in raw_filters:
        norm = f if f.startswith("entries/") else f"entries/{f}"
        matches = [lib for lib in libs if lib.get("srcDir") == norm or lib.get("name") == f]
        if not matches:
            sys.exit(f"Unknown entry filter: {f}")
        for m in matches:
            if m not in selected:
                selected.append(m)
    libs = selected

def strip_lean_comments(src: str) -> str:
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if depth == 0 and src[i:i+2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i:i+2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i:i+2] == "-/":
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(src[i])
            i += 1
    return "".join(out)

for lib in libs:
    src_dir = Path(lib["srcDir"])
    for f in sorted(src_dir.rglob("*.lean")):
        code = strip_lean_comments(f.read_text(encoding="utf-8"))
        for tok in ("native_decide", "bv_decide", "sorry", "admit"):
            if re.search(rf"\b{tok}\b", code):
                sys.exit(f"FORBIDDEN token '{tok}' in {f}")
print(f"[source] PASS: 0 sorry/admit/native_decide/bv_decide tokens across {len(libs)} selected entry/entries.")

use_lake = Path(".lake/packages/mathlib").is_dir()
lean_base = os.environ.get("LEAN_BASE_PATH", "")
if not use_lake and not lean_base:
    sys.exit("error: run 'lake exe cache get && lake build' first (or set LEAN_BASE_PATH).")

pattern = re.compile(
    r"\s*'(\S+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
)

with tempfile.TemporaryDirectory(prefix="math-verify-") as tmp:
    out_dir = Path(tmp) / "olean"
    out_dir.mkdir()
    env = os.environ.copy()

    if use_lake:
        if not axioms_only:
            targets = [lib["name"] for lib in libs]
            res = subprocess.run([lake_bin, "build", *targets])
            if res.returncode != 0:
                sys.exit(res.returncode)
        lean_cmd = [lake_bin, "env", "lean", "-DElab.async=false", "-E", "hasSorry"]
    else:
        env["LEAN_PATH"] = os.pathsep.join([str(out_dir), str(lean_base)])
        built = set()

        def compile_mod(src_dir: Path, rel: str, stack: tuple[str, ...] = ()):
            olean = out_dir / Path(rel).with_suffix(".olean")
            if olean in built:
                return
            if rel in stack:
                sys.exit(f"Import cycle at {src_dir}/{rel}")
            dep_env = env | {"LEAN_SRC_PATH": os.pathsep.join([str(src_dir), str(lean_base)])}
            deps = subprocess.check_output(
                [lean_bin, "--src-deps", str(src_dir / rel)], env=dep_env, text=True
            ).splitlines()
            prefix = f"{src_dir.as_posix()}/"
            for d in deps:
                if d.startswith(prefix):
                    compile_mod(src_dir, d[len(prefix):], (*stack, rel))
            olean.parent.mkdir(parents=True, exist_ok=True)
            print(f"[kernel] {src_dir}/{rel}")
            subprocess.check_call(
                [lean_bin, "-j4", "-DElab.async=false", "-E", "hasSorry", "-R", str(src_dir), "-o", str(olean), str(src_dir / rel)],
                env=env,
            )
            built.add(olean)

        for lib in libs:
            src_dir = Path(lib["srcDir"])
            for root_mod in lib["roots"]:
                compile_mod(src_dir, f"{root_mod.replace('.', '/')}.lean")
        lean_cmd = [lean_bin, "-DElab.async=false", "-E", "hasSorry"]

    total_checked = 0
    for lib in libs:
        src_dir = lib["srcDir"]
        roots = lib["roots"]
        manifest = Path(src_dir) / "Axioms.lean"
        if not manifest.is_file():
            sys.exit(f"Missing manifest: {manifest}")

        # 1. Per-entry kernel Environment & 1:1 manifest coverage check (no global project list)
        imports = "\n".join(["import Lean", *[f"import {r}" for r in roots]])
        roots_lean = ", ".join(f"`{r}" for r in roots)
        audit_file = Path(tmp) / f"Audit_{lib['name']}.lean"
        audit_file.write_text(f"""{imports}
open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let roots : List Name := [{roots_lean}]
  let owns (m : Name) : Bool := roots.any (·.isPrefixOf m)
  let mut manifest : NameSet := {{}}
  for line in (← IO.FS.readFile "{manifest.as_posix()}").splitOn "\\n" do
    let code := (line.splitOn "--").headD ""
    let words := (code.split Char.isWhitespace).toStringList.filter (· != "")
    let ["#print", "axioms", target] := words | continue
    let name := target.toName
    if manifest.contains name then throwError "Duplicate #print axioms target {{target}} in {manifest.as_posix()}"
    unless env.contains name do throwError "Unknown constant {{target}} in {manifest.as_posix()}"
    let some idx := env.getModuleIdxFor? name | throwError "No imported module for {{target}}"
    let modName := env.header.modules[idx.toNat]!.module
    unless owns modName do throwError "{{target}} belongs to {{modName}} outside {src_dir}"
    manifest := manifest.insert name
  let mut mods := 0
  let mut thms := 0
  let mut defs := 0
  let mut exported := 0
  for mod in env.header.modules, data in env.header.moduleData do
    unless owns mod.module do continue
    mods := mods + 1
    for cinfo in data.constants do
      let n := cinfo.name
      match cinfo with
      | .axiomInfo _ => throwError "FORBIDDEN custom axiom in {{mod.module}}: {{n}}"
      | .opaqueInfo _ => throwError "FORBIDDEN opaque constant in {{mod.module}}: {{n}}"
      | .thmInfo _ => thms := thms + 1
      | .defnInfo _ => defs := defs + 1
      | _ => continue
      for ax in ← collectAxioms n do
        unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
          throwError "FORBIDDEN axiom {{ax}} used by {{n}} in {{mod.module}}"
      if (cinfo matches .thmInfo _) && !isPrivateName n && !n.hasMacroScopes && !n.isInternalDetail &&
          (declRangeExt.find? (level := .server) env n).isSome then
        unless manifest.contains n do
          throwError "Exported theorem {{n}} from {{mod.module}} missing from {manifest.as_posix()}"
        exported := exported + 1
  IO.println s!"[env-audit] {src_dir}: {{mods}} modules, {{thms}} TheoremVal & {{defs}} DefinitionVal constants, {{exported}} exported theorems covered."
""", encoding="utf-8")
        res_env = subprocess.run([*lean_cmd, str(audit_file)], env=env, capture_output=True, text=True)
        if res_env.returncode != 0 or res_env.stderr.strip():
            sys.exit(f"Environment audit failed for {src_dir}:\n{res_env.stdout}\n{res_env.stderr}")
        print(res_env.stdout.strip())

        # 2. Explicit #print axioms manifest check
        expected_names = []
        for raw in manifest.read_text(encoding="utf-8").splitlines():
            words = raw.partition("--")[0].split()
            if words[:2] == ["#print", "axioms"]:
                if len(words) != 3:
                    sys.exit(f"Malformed #print axioms in {manifest}: {raw}")
                expected_names.append(words[2])
        if not expected_names:
            sys.exit(f"No #print axioms targets in {manifest}")

        res = subprocess.run([*lean_cmd, str(manifest)], env=env, capture_output=True, text=True)
        if res.returncode != 0 or res.stderr.strip():
            sys.exit(f"FAIL in {manifest} (rc={res.returncode}):\n{res.stdout}\n{res.stderr}")
        pos = 0
        for name in expected_names:
            match = pattern.match(res.stdout, pos)
            if not match or match[1] != name:
                sys.exit(f"Output mismatch for {name} in {manifest}")
            if match[2] is not None:
                bad = {a.strip() for a in match[2].split(",")} - ALLOWED
                if bad:
                    sys.exit(f"FORBIDDEN AXIOMS for {name} in {manifest}: {bad}")
            pos = match.end()
        if res.stdout[pos:].strip():
            sys.exit(f"Unexpected trailing output in {manifest}: {res.stdout[pos:].strip()}")
        print(f"[axioms] {manifest}: {len(expected_names)} unique declarations verified (standard axioms only)")
        total_checked += len(expected_names)

print(f"ALL PASS: {total_checked} explicit manifest checks + per-entry kernel Environment audits verified.")
PY
