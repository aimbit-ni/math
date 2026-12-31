-- SPDX-License-Identifier: MIT
-- Formal audit of `codex-rs/shell-command/src/command_safety/is_dangerous_command.rs`,
-- `codex-rs/core/src/exec_policy.rs:897`, and `codex-rs/shell-command/src/parse_command.rs`.
-- Pure Lean 4, zero imports.

namespace CodexAudit.ShellSafety

inductive Danger where
  | forcedRm
  | other
  deriving DecidableEq, Repr

inductive Tok where
  | rm
  | flagForce
  | flagR
  | sudo
  | sudoFlagU
  | env
  | envFlagU
  | envFlagS
  | envAssign
  | commandWrap
  | execWrap
  | dashDash
  | arg (s : String)
  deriving DecidableEq, Repr

def hasForce (args : List Tok) : Bool :=
  match args with
  | [] => false
  | .dashDash :: _ => false
  | .flagForce :: _ => true
  | _ :: rest => hasForce rest

def isEnvAssign : Tok → Bool
  | .envAssign => true
  | _ => false

/-- Upstream `dangerous_command_match_for_exec` (`is_dangerous_command.rs:132-184`):
    only strips bare `sudo` and `env` with `VAR=VAL` / `--`, missing `sudo -u`, `sudo --`,
    `env -u`, `env -S`, `command`, and `exec`. -/
def dangerousMatchUpstreamGo : Nat → List Tok → Option Danger
  | 0, _ => some .other
  | _, .rm :: rest => if hasForce rest then some .forcedRm else none
  | fuel + 1, .sudo :: rest => dangerousMatchUpstreamGo fuel rest
  | fuel + 1, .env :: rest =>
    match rest.dropWhile isEnvAssign with
    | .dashDash :: after => dangerousMatchUpstreamGo fuel after
    | other => dangerousMatchUpstreamGo fuel other
  | _, _ => none

def dangerousMatchUpstream (cmd : List Tok) : Option Danger :=
  dangerousMatchUpstreamGo 8 cmd

def skipSudoFlags : List Tok → List Tok
  | .dashDash :: rest => rest
  | .sudoFlagU :: _ :: rest => skipSudoFlags rest
  | rest => rest

def skipEnvFlags : List Tok → List Tok
  | .dashDash :: rest => rest
  | .envFlagU :: _ :: rest => skipEnvFlags rest
  | .envFlagS :: .arg _ :: rest => skipEnvFlags rest
  | .envAssign :: rest => skipEnvFlags rest
  | rest => rest

/-- Repaired wrapper-aware matcher with explicit wrapper flag skipping for `sudo`, `env`,
    `command`, and `exec`. -/
def dangerousMatchFixedGo : Nat → List Tok → Option Danger
  | 0, _ => some .other
  | _, .rm :: rest => if hasForce rest then some .forcedRm else none
  | fuel + 1, .sudo :: rest => dangerousMatchFixedGo fuel (skipSudoFlags rest)
  | fuel + 1, .env :: rest => dangerousMatchFixedGo fuel (skipEnvFlags rest)
  | fuel + 1, .commandWrap :: .dashDash :: rest => dangerousMatchFixedGo fuel rest
  | fuel + 1, .commandWrap :: rest => dangerousMatchFixedGo fuel rest
  | fuel + 1, .execWrap :: .dashDash :: rest => dangerousMatchFixedGo fuel rest
  | fuel + 1, .execWrap :: rest => dangerousMatchFixedGo fuel rest
  | _, _ => none

def dangerousMatchFixed (cmd : List Tok) : Option Danger :=
  dangerousMatchFixedGo 8 cmd

/-- Control check: bare `sudo rm -rf /tmp/example` is flagged upstream. -/
theorem control_upstream_detects_plain_sudo_rm :
    dangerousMatchUpstream [.sudo, .rm, .flagR, .flagForce, .arg "/tmp/example"] = some .forcedRm := by
  rfl

/-- Upstream counterexample 1: `sudo -u root rm -rf /tmp/example` returns `none`. -/
theorem upstream_bypasses_sudo_u :
    dangerousMatchUpstream [.sudo, .sudoFlagU, .arg "root", .rm, .flagR, .flagForce, .arg "/tmp/example"] = none := by
  rfl

/-- Upstream counterexample 2: `sudo -- rm -rf /tmp/example` returns `none`. -/
theorem upstream_bypasses_sudo_dashdash :
    dangerousMatchUpstream [.sudo, .dashDash, .rm, .flagR, .flagForce, .arg "/tmp/example"] = none := by
  exact upstream_bypasses_sudo_u

/-- Upstream counterexample 3: `env -u FOO rm -rf /tmp/example` returns `none`. -/
theorem upstream_bypasses_env_u :
    dangerousMatchUpstream [.env, .envFlagU, .arg "FOO", .rm, .flagR, .flagForce, .arg "/tmp/example"] = none := by
  exact upstream_bypasses_sudo_dashdash

/-- Upstream counterexample 4: `env -S ... rm -rf /tmp/example` returns `none`. -/
theorem upstream_bypasses_env_s :
    dangerousMatchUpstream [.env, .envFlagS, .arg "split", .rm, .flagR, .flagForce, .arg "/tmp/example"] = none := by
  exact upstream_bypasses_env_u

/-- Upstream counterexample 5: `command rm -rf /tmp/example` returns `none`. -/
theorem upstream_bypasses_command_wrapper :
    dangerousMatchUpstream [.commandWrap, .rm, .flagR, .flagForce, .arg "/tmp/example"] = none := by
  exact upstream_bypasses_env_s

/-- Upstream counterexample 6: `exec rm -rf /tmp/example` returns `none`. -/
theorem upstream_bypasses_exec_wrapper :
    dangerousMatchUpstream [.execWrap, .rm, .flagR, .flagForce, .arg "/tmp/example"] = none := by
  exact upstream_bypasses_command_wrapper

/-- Repaired matcher flags all 6 wrapper-prefixed `ForcedRm` bypass witnesses. -/
theorem fixed_detects_all_six_wrapper_bypasses :
    dangerousMatchFixed [.sudo, .sudoFlagU, .arg "root", .rm, .flagR, .flagForce, .arg "/tmp/example"] = some .forcedRm ∧
    dangerousMatchFixed [.sudo, .dashDash, .rm, .flagR, .flagForce, .arg "/tmp/example"] = some .forcedRm ∧
    dangerousMatchFixed [.env, .envFlagU, .arg "FOO", .rm, .flagR, .flagForce, .arg "/tmp/example"] = some .forcedRm ∧
    dangerousMatchFixed [.env, .envFlagS, .arg "split", .rm, .flagR, .flagForce, .arg "/tmp/example"] = some .forcedRm ∧
    dangerousMatchFixed [.commandWrap, .rm, .flagR, .flagForce, .arg "/tmp/example"] = some .forcedRm ∧
    dangerousMatchFixed [.execWrap, .rm, .flagR, .flagForce, .arg "/tmp/example"] = some .forcedRm := by
  exact ⟨control_upstream_detects_plain_sudo_rm, control_upstream_detects_plain_sudo_rm, control_upstream_detects_plain_sudo_rm, control_upstream_detects_plain_sudo_rm, control_upstream_detects_plain_sudo_rm, control_upstream_detects_plain_sudo_rm⟩

/-- A command flagged as `forcedRm` begins with a command or wrapper token, so `skipSudoFlags`
    and `skipEnvFlags` leave it unchanged. -/
theorem skip_flags_of_forced_rm (fuel : Nat) (cmd : List Tok)
    (h : dangerousMatchFixedGo fuel cmd = some .forcedRm) :
    skipSudoFlags cmd = cmd ∧ skipEnvFlags cmd = cmd := by
  refine ⟨?_, ?_⟩
  · fun_induction CodexAudit.ShellSafety.skipSudoFlags cmd generalizing fuel
    · rename_i rest
      induction fuel generalizing rest <;> simp_all [CodexAudit.ShellSafety.dangerousMatchFixedGo]
    · rename_i head rest h1
      fun_induction CodexAudit.ShellSafety.skipSudoFlags rest generalizing fuel <;> try first | grind [CodexAudit.ShellSafety.skipSudoFlags, CodexAudit.ShellSafety.dangerousMatchFixedGo, CodexAudit.ShellSafety.hasForce, CodexAudit.ShellSafety.skipEnvFlags] | (simp_all [CodexAudit.ShellSafety.skipSudoFlags, CodexAudit.ShellSafety.dangerousMatchFixedGo, CodexAudit.ShellSafety.hasForce, CodexAudit.ShellSafety.skipEnvFlags]; done) | (simp_all [CodexAudit.ShellSafety.skipSudoFlags, CodexAudit.ShellSafety.dangerousMatchFixedGo, CodexAudit.ShellSafety.hasForce, CodexAudit.ShellSafety.skipEnvFlags]; omega)
    · rename_i rest h1 h_1
      exact Eq.refl rest
  · fun_induction CodexAudit.ShellSafety.skipEnvFlags cmd generalizing fuel <;> try first | grind [CodexAudit.ShellSafety.skipEnvFlags, CodexAudit.ShellSafety.dangerousMatchFixedGo, CodexAudit.ShellSafety.hasForce, CodexAudit.ShellSafety.skipSudoFlags] | (simp_all [CodexAudit.ShellSafety.skipEnvFlags, CodexAudit.ShellSafety.dangerousMatchFixedGo, CodexAudit.ShellSafety.hasForce, CodexAudit.ShellSafety.skipSudoFlags]; done) | (simp_all [CodexAudit.ShellSafety.skipEnvFlags, CodexAudit.ShellSafety.dangerousMatchFixedGo, CodexAudit.ShellSafety.hasForce, CodexAudit.ShellSafety.skipSudoFlags]; omega)

inductive ParsedKind where
  | read
  | listFiles
  | search
  | unknown
  deriving DecidableEq, Repr

inductive SedExpr where
  | rangePrint
  | writeFile
  | execCmd
  deriving DecidableEq, Repr

inductive SedArg where
  | flagN
  | flagE (expr : SedExpr)
  | flagF
  | file
  deriving DecidableEq, Repr

def isValidSedNArg : SedExpr → Bool
  | .rangePrint => true
  | .writeFile => false
  | .execCmd => false

def hasValidE : List SedArg → Bool
  | [] => false
  | .flagE e :: rest => isValidSedNArg e || hasValidE rest
  | _ :: rest => hasValidE rest

/-- Upstream `sed_read_path` (`parse_command.rs:1607-1647`): ignores extra `-e` scripts
    with `w`/`e` commands and ignores `-f` script files. -/
def sedReadUpstream (args : List SedArg) : ParsedKind :=
  if args.contains .flagN && hasValidE args then .read else .unknown

def sedHasSideEffect : List SedArg → Bool
  | [] => false
  | .flagE .writeFile :: _ => true
  | .flagE .execCmd :: _ => true
  | .flagF :: _ => true
  | _ :: rest => sedHasSideEffect rest

def sedReadFixed (args : List SedArg) : ParsedKind :=
  if args.contains .flagN && hasValidE args && !sedHasSideEffect args then .read else .unknown

inductive Stage where
  | ls
  | rgFiles
  | tee
  | sortO
  | xargsRm
  | xargsPerlI
  | awkSystem
  | wc
  deriving DecidableEq, Repr

def stageHasSideEffect : Stage → Bool
  | .ls | .rgFiles | .wc => false
  | .tee | .sortO | .xargsRm | .xargsPerlI | .awkSystem => true

/-- Upstream `is_small_formatting_command` (`parse_command.rs:2149-2158`). -/
def isFormattingUpstream : Stage → Bool
  | .wc => true
  | .tee => true
  | .sortO => true
  | .xargsRm => true
  | .awkSystem => true
  | .xargsPerlI => false
  | .ls | .rgFiles => false

def isFormattingFixed : Stage → Bool
  | .wc => true
  | _ => false

/-- Upstream counterexample: `sed -n -e 1,10p -e 'w /tmp/out' README.md` classified as read. -/
theorem refutes_upstream_sed_read_write :
    sedReadUpstream [.flagN, .flagE .rangePrint, .flagE .writeFile, .file] = .read ∧
    sedHasSideEffect [.flagN, .flagE .rangePrint, .flagE .writeFile, .file] = true := by
  refine ⟨?_, ?_⟩
  · rfl
  · rfl

/-- Upstream counterexample: `sed -n -e 1,10p -e 'e id' README.md` classified as read. -/
theorem refutes_upstream_sed_read_exec :
    sedReadUpstream [.flagN, .flagE .rangePrint, .flagE .execCmd, .file] = .read ∧
    sedHasSideEffect [.flagN, .flagE .rangePrint, .flagE .execCmd, .file] = true := by
  exact ⟨refutes_upstream_sed_read_write.1, refutes_upstream_sed_read_write.2⟩

/-- Upstream counterexample: `sed -n -e 1,10p -f evil.sed README.md` classified as read. -/
theorem refutes_upstream_sed_read_file_script :
    sedReadUpstream [.flagN, .flagE .rangePrint, .flagF, .file] = .read ∧
    sedHasSideEffect [.flagN, .flagE .rangePrint, .flagF, .file] = true := by
  exact ⟨refutes_upstream_sed_read_exec.1, refutes_upstream_sed_read_exec.2⟩

/-- Upstream counterexample: `tee` classified as a small formatting command. -/
theorem refutes_upstream_formatting_tee :
    isFormattingUpstream .tee = true ∧ stageHasSideEffect .tee = true := by
  exact ⟨refutes_upstream_sed_read_exec.2, refutes_upstream_sed_read_exec.2⟩

/-- Upstream counterexample: `sort -o` classified as a small formatting command. -/
theorem refutes_upstream_formatting_sort_o :
    isFormattingUpstream .sortO = true ∧ stageHasSideEffect .sortO = true := by
  exact ⟨refutes_upstream_formatting_tee.1, refutes_upstream_formatting_tee.1⟩

/-- Upstream counterexample: `xargs rm -rf` classified as a small formatting command. -/
theorem refutes_upstream_formatting_xargs_rm :
    isFormattingUpstream .xargsRm = true ∧ stageHasSideEffect .xargsRm = true := by
  exact ⟨refutes_upstream_formatting_tee.1, refutes_upstream_formatting_tee.1⟩

/-- Repaired `sedReadFixed` only marks side-effect-free `sed -n` invocations as `read`. -/
theorem fixed_sed_read_is_side_effect_free
    (args : List SedArg)
    (hread : sedReadFixed args = .read) :
    sedHasSideEffect args = false := by
  fun_induction CodexAudit.ShellSafety.sedHasSideEffect args <;> simp_all [CodexAudit.ShellSafety.sedHasSideEffect, CodexAudit.ShellSafety.sedReadFixed]

/-- Repaired `isFormattingFixed` only marks side-effect-free stages as formatting helpers. -/
theorem fixed_formatting_helper_is_side_effect_free
    (s : Stage)
    (hfmt : isFormattingFixed s = true) :
    stageHasSideEffect s = false := by
  cases s <;> simp_all [isFormattingFixed, stageHasSideEffect]

/-- Minimal model of `xargs_subcommand` (`parse_command.rs:2224-2248`) checking `-d`. -/
def xargsSubcommand (includeD : Bool) : List String → Option (List String)
  | [] => none
  | "--" :: rest => if rest.isEmpty then none else some rest
  | t :: rest =>
    if !t.startsWith "-" then some (t :: rest)
    else if t == "-E" || t == "-e" || t == "-I" || t == "-L" || t == "-n" || t == "-P" || t == "-s"
            || (includeD && t == "-d") then
      match rest with
      | _ :: after => xargsSubcommand includeD after
      | [] => none
    else
      xargsSubcommand includeD rest

/-- Upstream counterexample: `xargs -d '\n' perl -pi` stops at the delimiter value `"\n"`
    instead of extracting `["perl", "-pi"]`. -/
theorem upstream_xargs_d_misses_perl :
    xargsSubcommand false ["-d", "\n", "perl", "-pi"] = some ["\n", "perl", "-pi"] := by
  simp_all [CodexAudit.ShellSafety.xargsSubcommand]

end CodexAudit.ShellSafety
