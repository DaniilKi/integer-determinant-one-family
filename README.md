# An integer determinant-one family with exactly d generic preimages: integral normalisation and exact fibre rule

Archived on Zenodo: paper 05, [doi:10.5281/zenodo.24899014](https://doi.org/10.5281/zenodo.24899014); extension degrees, [doi:10.5281/zenodo.24899016](https://doi.org/10.5281/zenodo.24899016).

**Daniil Kiselev · Research preprint**

[Read the paper (PDF)](papers/05-integral-family.pdf) · [Proof on GitHub](sources/05-integral-family.md) · [Lean theorem statements](lean/IntegerFamily.lean) · [Lean audit](lean/IntegerFamilyAudit.lean)

For every integer **d >= 3**, the paper gives a polynomial map of complex three-space with integer coefficients, Jacobian determinant +1, and exactly d preimages over a nonempty Zariski-open set. For every target with r != 0 the fibre is the set of simple roots of one polynomial h of degree d, and the identity d h - v h' = -(d-2)v^2 - (d-1) l v + d u gives fibre sizes d, d-2, d-3 or d-4, so the map is surjective exactly for d >= 5.

**Priority.** All-degree families with the same generic fibre size and the same surjectivity threshold are due to Alexis Gallagher ([preprint](https://doi.org/10.5281/zenodo.21479195), [construction](https://jacobianfun.org/jacobian-explained)) and, as a public note, trevor050 ([gist](https://gist.github.com/trevor050/d460aecef73931964802dd14e442c86d)); a rescaling of Alpöge's map to determinant 1 was posted by N8 Programs on X on 20 July 2026; the tangent-line mechanism is Speyer's, written up by [Gao](https://arxiv.org/abs/2608.00222). The claim here is only the integral normalisation, the exact fibre rule for every target, and the short proof. Revised 6 December 2026.

## Sequel: extension degrees

[Extension degrees for the fibres of an integer determinant-one family (PDF)](papers/extension-degrees/extension-degrees.pdf) · [source](papers/extension-degrees/manuscript.md) · [checks](papers/extension-degrees/checks/)

Over a finite field, a target that has a preimage over the algebraic closure has one over an extension of degree at most d, and this is sharp; the universal extension degree u(d) is computed for d = 3..24 (u(5)=30, u(13)=25740), satisfies (1/60-o(1))d <= log u(d) <= (1/3+o(1))d, and its rate does not converge (odd limit 1/3 relies on published theorems of Alsetri, Shao and Green taken as black boxes). A bitangent target can force four prime degrees at once (d = 284). The paper has a Status and scope section listing imported theorems; review is internal (AI research agents) and no outside specialist has reviewed it. The rate 13/40 along d = 2p is not claimed.

## Reproduce

Exact checks: `python -X utf8 checks/check_integer_family.py` (determinant, integrality and fibre sizes for d = 3..8; last line PASS). The Lean project checks the normalization **k = c = d − 2**, including the determinant, fibre description, generic degree and surjectivity threshold. With Git and elan installed, run:

```sh
cd lean
lake build
lake env lean IntegerFamilyAudit.lean
```

The four Lean files added on 6 December 2026 (`IntegerTangentGeometry.lean`, `IntegerTangentFibres.lean`, `GoodCharFibre.lean`, `OmittedTargets.lean`) were each compiled alone through a gate; the full project has NOT been rebuilt with them; there is no independent kernel replay of the new declarations. The toolchain and dependency revisions are pinned. The [saved external kernel audit](lean/Item5ExternalAudit.txt) identifies the export, checker and permitted axioms.

[LaTeX source](sources/05-integral-family.tex) (predates the 6 December 2026 revision; the PDF and the Markdown source are current)
