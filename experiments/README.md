# Reproducibility

Use Python 3.10 or later and Lean 4.19.0. The replay uses the supplied DIMACS/LRAT pairs and has no SAT-solver dependency. Run the commands below from the result directory. If Lean is installed in a separate location, provide its executable with the option --lean. Scratch files go in the parent project's tmp directory by default. For a standalone extraction, use --scratch to choose an appropriate directory for temporary files.

~~~text
python experiments/reproduce.py example
python experiments/reproduce.py hashes
python experiments/reproduce.py lean
python experiments/reproduce.py replay --group marked-diameter
python experiments/reproduce.py replay --group order-12
python experiments/reproduce.py replay --group all
~~~

The hashes and replay commands require the separately supplied ZIP files in experiments/certificates. The example, Lean build and CNF regeneration commands run with the files in this repository and the documented tool dependencies.

Hashes are checked over the uncompressed bytes before certificate replay. The all-groups replay processes one pair at a time because some individual certificates are hundreds of megabytes. The old PASS logs are stored alongside their corresponding inputs in the ZIP files.

## Proof coverage

| Branch | Range | Certificates |
| --- | --- | ---: |
| Marked diameter | At most 3, exactly 4 | 2 |
| Fixed order | 12 to 19, marked diameter from 5 to the maximum encoded value | 32 |

The certificate files, ZIP groups and exact values for each branch are listed in [manifest.json](certificates/manifest.json). LRAT checking proves the unsatisfiability of the supplied formulas. The graph-to-CNF correspondence is currently documented as a mathematical argument.

## Encoding sources

The original generators are included as search.py and local_routes_cnf.py. Their optional solver dependency is python-sat 1.9.dev25. They are separate from replay, which checks the archived byte-for-byte inputs. The manifest specifies the archived leaf-interval setting explicitly. Five archived leaf-enabled formulas omit the 840 optional interval clauses. The source defaults are preserved for new generations.

Run the following to regenerate every archived CNF and compare its exact bytes by SHA-256:

~~~text
python experiments/regenerate_cnfs.py
~~~

Use the option --pysat-dir if python-sat is installed in a separate directory. Use --group marked-diameter, or --group order-12 through order-19, for a subset. This check does not call a SAT solver. See [regeneration checks](verification/cnf-regeneration.log).

The sharp-seven.json file is an adjacency list and its marked subset. The independent breadth-first search checks each unordered marked pair in the graph obtained by deleting the other marks, and verifies the absence of a general-position quadruple. The target_met field is false because that program's target is an eight-point counterexample. The example realizes exactly seven.

## Archive verification

Lean 4.19.0 built all 26 supplied modules. An additional shortest-path lemma was checked after the package build.
The SHA-256 checks cover all 34 certificate records. Three certificates were also replayed directly from the new archives, namely the two marked-diameter cases and the order-twelve case. The other archived PASS logs come from the original certificate runs.

- [Lean build](verification/lean-build.log)
- [Archive hash verification](verification/archive-hashes.log)
- [New certificate replays](verification/lrat-replay.log)

The local profile computations cited in the integrated manuscript were rerun in Lean 4.19.0. See [profile computation replay](verification/manuscript-local-checks.log).
