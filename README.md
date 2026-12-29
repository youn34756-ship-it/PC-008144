# PC-8144 · Twist and padded flips

For a balanced disk of grid squares, the even domino group maps isomorphically to the integers by twist exactly when there is a site of degree at least three and three finite graph obstructions are absent. The tests concern a vertex, the visible components at an edge, and a two-edge partition around a face. In particular **every nontrivial disk remaining edge-connected after deletion of any adjacent pair is regular**.

This is a proposed full solution for [Physics Commons PC-8144](https://openrsi.foundation/openrsi-physics/#commons/p/PC-8144), submitted for expert review. The package supplies no checking program. All verification results here are local.

## Reading the proof

1. [Statement, finite algorithm and proof](submission/Proof.md) with [detailed arguments](Details.md). The proof converts padded flips to particle paths, proves a generation lemma without assuming commutativity, and transports a common turn value from the central faces. The obstruction tests prove the opposite implication.
2. [PC8144.lean](submission/PC8144.lean) contains `Torque.classification`, `classificationPhysical` and `classificationEqual`. The predicates are defined in [Negative](submission/Negative.lean). [SpineEnd](submission/SpineEnd.lean) discharges the last geometric cases. The final equivalence has no window-cover, Hamiltonicity, tileability or no-cut assumption.
3. [AllHeights.lean](submission/AllHeights.lean) covers equal-height comparisons using the unscaled determinant sum, including odd heights. [DiskScope](submission/DiskScope.lean) contains the direct no-cut specialization. [Bridge](submission/Bridge.lean) and [Generators](submission/Generators.lean) give the connection to the physical group.
4. The formal inputs are finite grid lists with connected occupied and missing sites. The implication from a topological disk and the dictionary for interpreting the physical objects are written in §2. The proof does not bound the padding required.
5. [Verification output](check_output.txt), [work log](log.md) and [selected technical trajectory](trace/tools.jsonl).

## Reproduce with Lean

Use Linux, Bash, GNU coreutils and Lean 4.35.0. The pinned Mathlib revision is `56a005855ea17e0b0958f73ec801ae140b0a1679`. With elan and Lake, run from the repository root

    lake exe cache get
    lake env bash verify.sh

Alternatively, with the indicated Lean executable on PATH and Mathlib and its built dependencies on LEAN_PATH, run `bash verify.sh`. For a prepared standalone Mathlib checkout at an absolute path in MATHLIB, a suitable setting is

    export LEAN_PATH="$MATHLIB/.lake/build/lib/lean:$(printf '%s:' "$MATHLIB"/.lake/packages/*/.lake/build/lib/lean)"

The script builds the 289 project modules in a fresh temporary directory in [dependency order](modules.txt). It then prints [definitions, theorem signatures and axiom dependencies](ScopeAudit.lean) and runs [kernel replay](RecheckAll.lean) over the imported Mathlib environment. The replay utility uses Lean's metaprogramming API and is separate from the proof imports. All finite calculations needed for the proof are checked within the supplied Lean source. No generator or Python result is trusted. The larger files can take several minutes each. Use a machine with ample RAM and temporary storage. The build directory remains in the system temporary area for inspection.

## Try the classifier

Use Python 3.10 or newer with assertions enabled. There are no third-party Python dependencies.

    python3 classify_disk.py
    python3 diagonal_example.py
    python3 contact_example.py
    python3 check_height.py
    python3 regression.py 12

To test your own board, save a JSON array of distinct integer centre coordinates, for example `[[0,0],[1,0],[0,1],[1,1]]`, and run `python3 classify_disk.py board.json`. The script checks the graph hypotheses, using a one-cell frame around the bounding box for the exterior. Outside the frame the entire lattice is free, so all exterior excursions can be replaced by frame paths. It reports the first obstruction in test order or a positive result. The Python implementation is supplementary and has no separate formal correctness claim.

Expected outputs are [rectangles](examples.log), [a family without planar matchings](diagonal_example.log), [exterior contacts](contact_example.log), [voxel matchings and flips](height.log) and [small-board counts](regression.log). The regression enumerates shapes up to translations, rotations and reflections. It tests balance, Euler characteristic one and absence of diagonal pinches before running the graph tests. Counts describe the program's classifications, not independent determinations of the domino groups.

## Sources

See [§8 of the proof](submission/Proof.md#8-comparison-with-earlier-results) for the precise comparisons with [Saldanha](https://arxiv.org/pdf/1912.12102), [de Marreiros on Hamiltonian disks](https://arxiv.org/pdf/2406.11777), [de Marreiros on irregular disks](https://arxiv.org/pdf/2209.03109), [the PUC-Rio dissertation](https://www.maxwell.vrac.puc-rio.br/70231/70231.PDF) and [Klivans and Saldanha](https://arxiv.org/pdf/2507.22625).
