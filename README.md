# An integer determinant-one family of every generic fibre degree

**Daniil Kiselev · Research preprint**

[Read the three-page paper (PDF)](papers/05-integral-family.pdf) · [Proof on GitHub](sources/05-integral-family.md) · [Lean theorem statements](lean/IntegerFamily.lean) · [Lean audit](lean/IntegerFamilyAudit.lean)

For every integer **d ≥ 3**, the paper gives a polynomial map of complex three-space with integer coefficients, Jacobian determinant +1, and exactly d preimages over a nonempty Zariski-open set. It describes every exceptional fibre and proves surjectivity exactly for d ≥ 5.

The proof recovers the preimages from simple roots of one polynomial. Combining that polynomial with its derivative produces a quadratic that bounds the total excess multiplicity. The paper handles the remaining coordinate plane separately.

The contribution is the explicit integral normalization and short fibre calculation. The paper credits Gallagher’s earlier all-degree construction and the earlier image calculation. See [Gao’s account](https://arxiv.org/abs/2608.00222) and [the earlier exact-image note](https://gist.github.com/trevor050/d460aecef73931964802dd14e442c86d).

## Reproduce

The Lean project checks the normalization **k = c = d − 2**, including the determinant, fibre description, generic degree and surjectivity threshold. With Git and elan installed, run:

```sh
cd lean
lake build
lake env lean IntegerFamilyAudit.lean
```

The toolchain and dependency revisions are pinned. The [saved external kernel audit](lean/Item5ExternalAudit.txt) identifies the export, checker and permitted axioms.

[LaTeX source](sources/05-integral-family.tex)
