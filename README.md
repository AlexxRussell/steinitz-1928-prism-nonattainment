# Non-attainment of the isoperimetric infimum for prism types

**Alexander J. D. Russell** · [ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460) · Version 1.0.0 · Zenodo DOI: [10.5281/zenodo.25723848](https://doi.org/10.5281/zenodo.25723848)

For every integer $n\ge6$, each convex polyhedron of the combinatorial type of an $n$-gonal prism admits another of the same type with strictly smaller $S^3/V^2$. Here $S$ is total surface area and $V$ is volume. Neither parallelism nor congruence of the caps is assumed. This answers [Question 20(2) of *Forgotten open questions*](https://hexagonmath.org/pdf/2612.07480v1#page=42), including the hexagonal and heptagonal cases.

Normalize a minimizing sequence to volume one and translate a marked vertex to the origin. Some subsequence converges in Hausdorff distance. Every nonempty compact limit at unit volume is a convex polyhedron of volume one, with the infimal quotient and a different face lattice. In a converging labeling, either two vertices coalesce or an incident triple of unit normals becomes dependent. The result leaves the pentagonal question and the identity of the best limiting type open.

## Reading the proof

1. [Read the paper](paper/prism.pdf). The two necessary second-variation inequalities are incompatible. One uses the entire cycle of quadrilaterals and the other uses one quadrilateral at a time. A change of variables makes the latter test quadratic. Appendix A supplies all 112 rational controls, shared by the two size ranges.
2. [Inspect the formal statement](lean/Verify.lean) at `steinitz_prism_full`. Appendix B explains the representation of polyhedra, the area and volume functions, and the finite arithmetic. The [two corollaries](lean/SteinitzPrism/Closing.lean) give a uniform gap under separation and the singularity statement in the original labels.
3. [Run the Lean checks](lean/README.md) with Lean 4.33.1 and the locked dependencies. The formal proof checks the finite inequalities inside the kernel.
4. [Reproduce the arithmetic independently](arithmetic/README.md) by expanding polynomials and by interpolating rational values. These scripts are optional for Lean. The [typesetting instructions](paper/README.md) explain how to rebuild the PDF.

The file `SHA256SUMS` covers every other file in this directory and its subdirectories. From this directory run `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS` before building.

## Acknowledgements and use of automated tools

I directed the investigation and take responsibility for the mathematics and its interpretation. AI tools assisted with proof search, exact computation, formalization, review and writing. The formal proof can be checked with the unmodified Lean kernel using only `propext`, `Classical.choice` and `Quot.sound`.

## License

Dual license: CC-BY-4.0 for the manuscript and explanatory prose; MIT (see [LICENSE-CODE.txt](LICENSE-CODE.txt)) for the Lean formalization and arithmetic scripts.
