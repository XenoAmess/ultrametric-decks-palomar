# Minimum Reconstruction Orders for Three-Level Ultrametric Spaces

Jin Xu · [Preprint v1 and reproduction package](https://doi.org/10.5281/zenodo.25635367)

This is the Lean 4.37.1 proof snapshot for the v1 preprint. Each space has
b rows of m points, with three nonempty cells per row and fixed distance
levels. The deck counts all subsets of exactly k points up to isometry.

The comparison includes the thresholds 156, 409 and 488 by residue,
all three-row orders through m = 512, the criterion above this range,
the general upper and boundary orders, fixed row size, explicit examples
and auxiliary lemmas. Existence of a nine-point instance remains open.

* Challenge.lean specifies 246 statements using only Mathlib imports.
  Its proof placeholders are confined to that independent statement file.
* Solution.lean imports the proofs via Ultra.lean. The generated modules
  certify the finite exclusions by kernel computation.
* formalization.yaml maps the targets to their roles in the paper.
  The 18 groups and the original table generators are in the preprint archive.
* paper-release.json identifies the exact edition and the DOI series.

The comparison version uses the Lean module system, an explicit result
type on the changed-fibre set, grouping of related recursive definitions\nto avoid differing generated matcher names, and extra import edges to schedule costly
computations. It omits the unused historical pilot table. The proof bodies
and mathematical inputs come from the preprint archive. OpenAI Codex assisted
with the mathematics, formalization, checks and writing, as described in the
preprint. This repository carries the MIT license.

With the pinned Lean toolchain installed, run the following in a clean checkout.

~~~sh
lake exe cache get
lake build Challenge Solution
~~~

The manual workflow runs Palomar's full mechanical preflight at a fixed source
commit. This repository does not assert a registry decision or a journal review.
