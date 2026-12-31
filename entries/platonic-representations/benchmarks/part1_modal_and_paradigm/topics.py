# SPDX-License-Identifier: MIT
"""Semantic super-topics for the wit_1024 captions, and the ten splits into anchor and held-out topics.

`load_topics` returns the labels used in all experiments: a fixed annotation of every caption
(wit_topics.json), made by a language model from the caption text alone before any alignment result
was computed.
`assign_topics` is an independent keyword + TF-IDF labeller. It proved too noisy for short captions
and is kept only to measure agreement.

`SPLITS` lists all choose(5, 3) = 10 splits as (three anchor topics, two held-out topics), in the order in
which the experiments run them. Importing this file needs only the standard library.
"""
import itertools
import json
import os
import re

TOPICS = ["People", "Places", "Vehicles_Tech", "Nature_Science", "Maps_Documents"]
PRIMARY = (2, 3)      # held out first: Vehicles_Tech and Nature_Science; fixed before any result was computed
HELD_OUT = [PRIMARY] + [c for c in itertools.combinations(range(len(TOPICS)), 2) if c != PRIMARY]
SPLITS = [(tuple(t for t in range(len(TOPICS)) if t not in held), held) for held in HELD_OUT]
RULES = {
    "People": r"""portrait|singer|actor|actress|player|playing|plays|played|coach|performing|performs?|performance|concert|
        band|musician|composer|president|minister|king|queen|emperor|prince|princess|duke|bishop|pope|saint|governor|senator|
        politician|author|writer|poet|director|artist|athlete|footballer|boxer|wrestler|men|man|woman|women|boys?|girls?|
        children|family|crowd|dancers?|team|drafted|speaking|signing|interview|he|she|his|her|general|captain|soldiers?|
        students?|workers|people|festival|wearing|championships?|cup|league|games|olympics|with the|himself|sings""",
    "Places": r"""church|cathedral|chapel|abbey|temple|mosque|synagogue|monastery|house|houses|hall|castle|palace|building|
        buildings|library|school|college|university|campus|museum|hotel|theatre|theater|street|streets|road|avenue|square|
        plaza|town|village|city|downtown|tower|bridge|gate|entrance|station|lighthouse|cemetery|memorial|monument|statue|
        hospital|courthouse|farm|cottages?|ruins|interior|exterior|facade|faade|altar|skyline|stadium|mall|headquarters|
        fort|barn|mansion|historic|located|view|park|garden|harbou?r|market|shop|mill|dam|office""",
    "Vehicles_Tech": r"""aircraft|airplane|plane|helicopter|jet|fighter|boeing|airbus|bomber|ship|ships|uss|hms|carrier|
        submarine|boat|ferry|yacht|train|trains|locomotive|tram|trams|bus|buses|car|cars|truck|vehicle|engine|motorcycle|
        bicycle|tank|tanks|rifle|gun|guns|pistol|missile|rocket|spacecraft|satellite|camera|phone|computer|console|
        radio|receiver|machine|guitar|telescope|robot|device|class|railcar|automobile|artillery|cannon|turbine|laptop""",
    "Nature_Science": r"""species|flowers?|flowering|leaves|leaf|plant|plants|tree|trees|forest|fruit|seeds?|bird|birds|fish|
        insect|butterfly|moth|beetle|spider|dog|dogs|cat|horse|horses|cattle|snake|frog|lizard|skull|fossil|skeleton|
        male|female|juvenile|specimen|river|lake|mountains?|mount|valley|beach|island|sea|glacier|volcano|waterfall|
        creek|hills?|cave|desert|rock|rocks|crystal|mineral|chemical|formula|molecule|protein|cells?|structure|
        diffraction|galaxy|nebula|moon|planet|eclipse|disease|brain|bone|tissue|virus|bacteria|food|dish|mushroom""",
    "Maps_Documents": r"""map|maps|location|located in the|diagram|figure|fig|chart|graph|plot|logo|flag|coat of arms|seal|
        coin|coins|stamp|stamps|banknote|poster|cover|page|manuscript|document|letter|postcard|illustration|drawing|
        engraving|engraved|painting|print|inscription|symbol|sign|table|boundaries|route|territory|counties|county of|
        borders?|icon|screenshot|title|book|newspaper|card|license|badge|medal|schematic|cartoon|brochure|depicting|
        depiction|depicted""",
}
RULES = {k: re.compile(r"\b(?:" + re.sub(r"\s+", " ", v).replace("| ", "|").strip() + r")\b", re.I) for k, v in RULES.items()}
# Typical Wikipedia portrait captions: "Rojas in 2011", "Jan Grabowski in 1973", "Fisher c. 1904".
NAME_YEAR = re.compile(r"^(?:[A-Z][\w'.-]+ ){1,4}(?:in|at|during|c\.|circa|,)\b.{0,60}$")
NAME_ONLY = re.compile(r"^[A-Z][\w'.-]+ [A-Z][\w'.-]+(?: [A-Z][\w'.-]+)?\.?$")


def load_topics():
    import numpy as np

    d = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "wit_topics.json")))
    assert d["topics"] == TOPICS and len(d["labels"]) == 1024
    return np.array(d["labels"])


def rule_label(t):
    s = [len({m.lower() for m in RULES[k].findall(t)}) for k in TOPICS]
    if max(s) == 0:
        return 0 if NAME_YEAR.match(t) or NAME_ONLY.match(t) else -1
    return s.index(max(s)) if s.count(max(s)) == 1 else -1


def assign_topics(captions):
    """Return (labels, was_decided_by_rule)."""
    import numpy as np
    from sklearn.feature_extraction.text import TfidfVectorizer
    from sklearn.linear_model import LogisticRegression

    y = np.array([rule_label(t) for t in captions])
    known = y >= 0
    X = TfidfVectorizer(sublinear_tf=True, stop_words="english").fit_transform(captions)
    clf = LogisticRegression(C=10, class_weight="balanced", max_iter=2000).fit(X[known], y[known])
    y[~known] = clf.predict(X[~known])
    return y, known


if __name__ == "__main__":
    from assets import load_wit

    cap = load_wit()[1]
    y, (k, known) = load_topics(), assign_topics(cap)
    print({t: int((y == i).sum()) for i, t in enumerate(TOPICS)})
    print("agreement with keyword labeller: rule-decided %.3f (n=%d), all %.3f" % ((y == k)[known].mean(), known.sum(), (y == k).mean()))
