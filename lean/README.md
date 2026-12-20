# Partial formalization for version 2.0

The files use Lean 4.19.0 and the mathlib revision in [lakefile.toml](lakefile.toml). Run the following commands in this directory with Lean and Python 3.10 or later installed.

```sh
lake update
lake exe cache get
lake build
lake env python verify.py --report repeat.txt
```

[verify.py](verify.py) recompiles the eight modules and the aggregate import from source into a new temporary directory. It enables warnings as errors, inventories the named theorem declarations and requests their axioms individually. The [saved output](verification.txt) includes SHA-256 values of the Lean sources. The recorded run used the pinned mathlib dependency environment on Windows. On another platform the version line can differ.

## Correspondence with the paper

* [Contact](AncillaProof/Contact.lean) treats the contact inequality for a translated convex function, equality at the atoms and averaging of quadratic forms. The variables in the translated domain are displacements from the maximizing state.
* [Cut](AncillaProof/Cut.lean) proves the Dirichlet identity and the cut estimate from an array with zero row sums, signed off-diagonal entries and a contraction bound at the specified vector.
* [Rotation](AncillaProof/Rotation.lean) uses two pairs of opposite directions and the relation between the two averaged second-order terms and the weight of a single edge.
* [RankBound](AncillaProof/RankBound.lean) sums the resulting inequalities, proves the reciprocal estimate and detects equality of the weights.
* [Chain](AncillaProof/Chain.lean) combines these steps in `Ancilla.roof_bound`. The vector `x` is the displacement of the maximizing state from the uniform state. The finite mean-zero ensemble is `z`, with probabilities `p`. The real numbers `s,r` represent the test rank and the support rank, respectively. The disjunction in `hchart` permits a nonpositive gradient pairing for deficient atoms. The other case supplies the spectral data and the feasible variations for a full-rank atom on its support.
* [Bounds](AncillaProof/Bounds.lean) covers the peak, monotonicity and balancing comparisons for the active-rank formula.
* [Spectral](AncillaProof/Spectral.lean) includes finite rounding and flattening identities and estimates for the pointwise calculation.
* [Order](AncillaProof/Order.lean) covers the block ratio, the rational margin and the exact integer comparisons at the two small odd ranks.

The existence of a maximizing state, an optimal ensemble and the spectral data for these variations is justified in the paper. The formal results assume the corresponding convex, finite-dimensional or scalar hypotheses. No formal claim is made for the full operator representation, purification, Haar averaging, sharp order classification or quantitative stability argument. See [the manuscript](../paper.pdf) for the complete mathematical proofs.
