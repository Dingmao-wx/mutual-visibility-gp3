# Mutual visibility in graphs with general position number three

The [LaTeX source](manuscript/manuscript.tex) and the code used to check the finite parts of the proof.

## Build the paper

Run `latexmk -pdf manuscript.tex` in `manuscript/`.

## Reproduce the checks

Use Python 3.10 or later, Lean 4.19.0, and CaDiCaL 2.1.2. From the repository root:

```sh
python -m pip install python-sat==1.9.dev25
python experiments/reproduce.py lean
python experiments/reproduce.py example
python experiments/regenerate_cnfs.py
```

The last command verifies all 34 DIMACS hashes against the [manifest](experiments/certificates/manifest.json). To generate a fresh proof for one case:

```sh
python experiments/regenerate_cnfs.py --stem d5-n12-s8-m5-minimal --output work
cadical -q --lrat --no-binary work/d5-n12-s8-m5-minimal.cnf work/d5-n12-s8-m5-minimal.lrat
lean --run lean/CheckCertificates.lean work/d5-n12-s8-m5-minimal
```

CaDiCaL returns exit code 20 for UNSAT. Replace the case name with any manifest stem. The independent [CakeML checker](https://github.com/tanyongkiam/cake_lpr/tree/033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2) also accepts the DIMACS and LRAT paths.

The remaining control scripts in `experiments/` check the finite tables, pinned graphs, and order-nine examples.

Download the certificate archives from the [public reproducibility release](https://github.com/Dingmao-wx/mutual-visibility-gp3/releases/tag/artifact-2026-12-08). Reassemble order-17.zip.part01 through part09 in order, place the resulting ZIP with the other archives in `experiments/certificates/`, then run `python experiments/reproduce.py replay`. The [logs](experiments/verification) record both checkers and the controls. The [Lean statement index](supplement/LEAN-STATEMENTS.md) gives the scope of the formal checks. The graph reductions are proved in the paper.
