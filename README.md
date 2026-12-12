# Linear-Radius Hardness for Sidestep Hamiltonian Cycle

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25120739.svg)](https://doi.org/10.5281/zenodo.25120739)

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.25.0-4B5563)](lean/lean-toolchain)

**Research note.** Under edge-edit distance, Sidestep Hamiltonian Cycle is
NP-hard at radius $\lfloor N/60000\rfloor$ on $N$ vertices. Together with
[Bonnet's $N/3$ algorithm](https://doi.org/10.4230/LIPIcs.ESA.2026.73),
this gives a linear hardness scale. **The optimal coefficient remains open.**

[Paper PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Proof in English](paper/proof.md) · [中文证明](paper/proof.zh-CN.md)

[Audit and integer-budget correction](AUDIT.md) · [Lean specialization](lean/Audit.lean) · [Exact upper-bound checks](verification/upper-check.json)

A rounding issue in the direct path-completion step of the cited upper
bound can cost one extra edge. The audit gives a counterexample family
to that step and a repair at the same budget. Neither the upper-bound
statement nor this note's hardness theorem changes.

## Why the reduction works

The solver may edit the graph before returning either a Hamiltonian cycle
or a negative answer. The reduction makes every graph in the allowed
edit ball have the same answer.

Take the graph of weight-one edges of a symmetric (1,2)-TSP instance.
A tour's excess cost over the vertex count is its number of missing
adjacencies. Join the graph to a clique of universal vertices. These
vertices can bridge missing adjacencies even after adversarial edits.
Conversely, removing the new vertices from any Hamiltonian cycle leaves
only a bounded number of gaps. The two bounds fit inside the explicit
[TSP hardness gap of Karpinski and Schmied, §8](https://arxiv.org/pdf/1304.6800#page=9).

## What was checked

- [Join.lean](lean/Join.lean): the two robust implications for arbitrary
  finite edit sets, including placement of all damaged universal vertices.
- [Radius.lean](lean/Radius.lean): exact integer thresholds and rounding.
- [Linear.lean](lean/Linear.lean): `SidestepLinear.linear_gap` combines
  these results on loopless graphs. The radius uses the **output** order.
- [Audit.lean](lean/Audit.lean): the literal edge-set symmetric difference,
  explicit rounded cutoffs, the obstruction family and the endpoint-counting
  step in the repaired upper bound.
- [Kernel log](verification/lean-check.txt): exit 0. The main theorem uses
  only `propext`, `Classical.choice`, and `Quot.sound`. The same sources
  also [pass on Lean 4.33.1](verification/lean-check-4.33.1.txt).
- [Exact Python checks](verification/verify.py): 179,424 explicit positive
  cycles and 12,981 negative instances checked by exact dynamic programming
  or the degree obstruction. Tests use every labeled five-vertex graph
  with at most one edit, and the nine-vertex cycle, empty graph and star
  with at most two edits. The [counts](verification/verification.json)
  are finite checks, not the proof.

The starting (1,2)-TSP gap is a published theorem. The polynomial-time
reduction and the treatment of bounded-size instances are explained in
the note. These parts are **not** claimed as an end-to-end Lean
formalization of NP-hardness.

## Reproduce

With Lean managed by elan, Python 3.10 or newer, and Bash, run from the
repository root:

```bash
(cd lean && lake update && lake exe cache get)
bash verification/verify.sh lean
```

If a prebuilt Mathlib checkout at the [pinned revision](lean/lakefile.toml)
is available, use `bash verification/verify.sh "$MATHLIB_DIR"` instead.
The script compiles the four Lean files into a fresh temporary directory,
checks the printed axiom lists and runs the Python checks. The finite
checks alone need only `python3 verification/verify.py` (join) and
`python3 verification/verify_upper.py` (upper-bound audit).

[Machine-readable result](RESULT.json) · [File checksums](SHA256SUMS)

The mathematical exploration, proof drafting and formalization were
AI-assisted. This note has not been peer reviewed and makes no claim
of priority.

