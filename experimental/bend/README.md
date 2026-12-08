# Bend local multiplicity

An exploratory Bend formalization of finite per-parent `0..1` and `1..1`
multiplicity. The [experiment contract](../../docs/bend-multiplicity.md) defines
the representation, theorem, Lean comparison and assurance limits.

`model.bend` defines the independent meaning; `checker.bend` implements the
decision; `LAWS.bend` states both implications and `PROOF.bend` proves them.
`examples.bend` retains positive and negative witnesses.

`initializer/` adds a [presence-guarded initializer](../../docs/bend-initializer.md)
with partial division, independent guard meaning, correctness proofs, a Lean
observation comparison and a strict-definedness mutation. Both slices run on CPU.

From the repository root, after the normal Lean build, run:

```sh
python3 experimental/bend/check.py
```

The runner provisions checksum-pinned Bend and Bun on Linux x86_64, builds the
BendTT kernel with its separate pinned Lean toolchain, and checks proofs,
identical Lean/Bend candidates and temporary checker mutations. Git,
Python 3.12+, elan and a C toolchain are prerequisites. The first setup needs
network access. Tools and evidence stay outside the repository; `--cache` and
`--out` choose their locations. `CLAFER_BEND_CACHE` and `CLAFER_BEND_EVIDENCE`
provide the same defaults to full repository validation.

The upstream tools remain external under their own licenses; no upstream
implementation is vendored. This directory is not a maintained Clafer API.
