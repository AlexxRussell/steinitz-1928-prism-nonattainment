# Non-attainment of the isoperimetric infimum for prism types

Alexander J. D. Russell · [ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460) · [Paper](https://doi.org/10.5281/zenodo.25723848) · [Lean 4.33.1 release](https://github.com/AlexxRussell/steinitz-1928-prism-nonattainment/tree/v1.0.0)

Can a convex polyhedron with the face lattice of an $n$-gonal prism minimize the quotient $S^3/V^2$ within that type? Here $S$ is surface area and $V$ is volume. The answer is **no for every $n\ge6$**, even when the caps are free to tilt and change shape.

## The infimum and its limits

Write $b_n$ for the infimum. Every prism of this type has a quotient strictly above $b_n>0$, and another prism of the same type has a smaller quotient. Scale a minimizing sequence to unit volume and put a marked vertex at the origin. Some subsequence converges in Hausdorff distance. Any nonempty compact limit of a unit-volume minimizing sequence is a convex polyhedron of unit volume and quotient $b_n$ outside the original prism type.

[Steinitz's question](https://doi.org/10.1515/crll.1928.159.133) concerns $n\ge8$. The [modern formulation](https://hexagonmath.org/pdf/2612.07480v1#page=41) includes the hexagonal and heptagonal cases. The pentagonal case and the identity of the optimal limiting type remain open in this work.

## Reading the statements

* `steinitz_prism_full` uses two caps and a cyclic sequence of sides. Each vertex lies on its cap and two consecutive sides, with strict slack at every other face. Surface area is computed on the body itself. For an interior point and a supporting plane at height $h$, three times the volume of the pyramid over the contact set divided by $h$ is the face contribution. This formula applies to the limit as well. The [intrinsic area proof](PrismProofs/SteinitzPrism/IntrinsicArea.lean) relates it to the labelled surface sum.
* `steinitz_prism_labels` applies to **every** converging choice of labelled vertices and normals. Two vertices coalesce or a triple of incident normals becomes linearly dependent.
* `steinitz_prism_margin` gives a positive gap above $b_n$ if the squared vertex separations and absolute determinants of the incident normal triples have a common positive lower bound at unit volume.

## Proof route

At a proposed minimum, varying the full belt of quadrilaterals bounds a weighted sum from above. Varying a single quadrilateral gives an incompatible lower bound. The [local polynomial estimates](PrismProofs/SteinitzPrism/SimplexBounds.lean) and [comparison bodies](PrismProofs/SteinitzPrism/Comparators.lean) treat the two size ranges with exact arithmetic. The [body argument](PrismProofs/SteinitzPrism/BodyConclusion.lean) gives compactness and the change of type. [Closing](PrismProofs/SteinitzPrism/Closing.lean) handles the original labels and the uniform gap.

## Verification

[Challenge.lean](Challenge.lean) states the results independently of the [proof library](PrismProofs.lean). [Solution.lean](Solution.lean) supplies the proofs and prints their axiom dependencies. Only the Challenge contains placeholders. The [comparator configuration](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`.

With Elan, Git and bubblewrap on Linux, run the following commands at the repository root. The toolchain and manifest pin Lean and Mathlib to 4.37.1.

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

The [GitHub Actions workflow](.github/workflows/palomar.yml) runs Palomar's full mechanical preflight on pushes to `palomar`. [formalization.yaml](formalization.yaml) records provenance, scope, automated assistance and review. The [MIT licence](LICENSE) applies to my Lean code. The original paper retains its own licence.
