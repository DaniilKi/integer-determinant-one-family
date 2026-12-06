---
title: "An integer determinant-one family with exactly $d$ generic preimages: integral normalisation and exact fibre rule"
author: "Daniil Kiselev"
date: "Revised 6 December 2026 (replaces the version titled *An integer determinant-one family of every generic fibre degree*); Lean coverage and checks extended the same day"
---

## Abstract

For every integer $d\ge3$ we give an explicit polynomial map $F_d:\mathbb C^3\to\mathbb C^3$ with integer coefficients, Jacobian determinant identically $+1$, and exactly $d$ preimages over a nonempty Zariski-open set. For every target with $r\ne0$ the fibre is the set of simple roots of one explicit polynomial $h$ of degree $d$. The quadratic identity $d\,h-v\,h'=-(d-2)v^2-(d-1)l\,v+d\,u$ then shows that the fibre has exactly $d$, $d-2$, $d-3$ or $d-4$ points, so $F_d$ is surjective exactly when $d\ge5$. All-degree families with the same generic fibre size, and the same surjectivity threshold, were found earlier by Gallagher and, in a public note, by trevor050; Gao has written up the underlying tangent-line mechanism. What we claim as ours is only the integral normalisation, the exact fibre rule for every target, and the short proof. For $k=c=d-2$ the determinant, the fibre description, the fibre sizes, the surjectivity threshold and the omitted targets are verified in Lean; the fibre description is also verified in Lean over every field in which $(d-1)(d-2)$ is invertible.

## 1. Prior work and what is claimed

Alpöge's three-dimensional counterexample to the Jacobian conjecture (announced 19 July 2026) was followed by Gallagher's family of such maps of every generic fibre degree (20 July 2026), described at [[4]](#ref4) as a weighted lift of a one-variable polynomial seed; for each $n\ge3$ a suitable seed gives a map with determinant $1$ and generic fibre of $n$ points. Speyer gave a geometric explanation in which the fibre is cut out by tangent lines to a plane curve, and Gao [[1]](#ref1) gives a self-contained account of this mechanism and extends it to higher dimensions. Two expositions of Alpöge's map itself should be named: Tao [[8]](#ref8) (21 July 2026) explains its three-to-one fibres through a cubic that generically splits into three linear factors, and van den Essen [[9]](#ref9) derives by elementary means a map $F$ with $L_2\circ A\circ L_1=F$ for Alpöge's map $A$ and explicit diagonal linear maps $L_1,L_2$. A public note by the account trevor050 (20 July 2026, marked "not independently reviewed") [[2]](#ref2) displays a family $G_d$ built from $h(T,C)=T^2g(CT)$, states that over a target with $c\ne0$ the finite preimages are the simple roots of a one-variable polynomial, and gives the image exactly: for $d=3$ and $d=4$ a curve $\mathbb C^*$ is omitted, and for $d\ge5$ the map is surjective. This is the same threshold as ours. Migus [[5]](#ref5) (23 July 2026) determines the generic degrees of real polynomial Keller maps with non-dense image (the even integers $d\ge4$, in every dimension $n\ge3$) and realises them in dimension three by an explicit family; we have read only its abstract and have not compared its family with ours. We have read these pages as summaries; we have not verified their statements, and we have not compared their formulas with ours term by term, so we do not know whether our maps are linearly or polynomially equivalent to theirs. Whether Gallagher's determinant-one maps have integer coefficients we have not checked (the page we read gives an integer-coefficient example only with determinant $-6$).

Consequently **we claim novelty only for three things**: (i) the explicit formulas below, whose three coordinates are polynomials with coefficients in $\mathbb Z$ and whose determinant is exactly $+1$ in every degree; (ii) the exact fibre rule for every complex target, including the targets on the discriminant and on the plane $r=0$; (iii) the short proof, which uses one polynomial $h$ and one quadratic identity. Bare existence of an integral determinant-one map with $d$ generic preimages is easy and not new: translate a rational one so that the origin is fixed, normalise its linear part, and replace $G(X)$ by $G(MX)/M$ for a common denominator $M$. For Alpöge's map a rescaling to determinant $1$ was posted by the account N8 Programs on 20 July 2026 [[6]](#ref6), within hours of the announcement; the post presents it as an instance of the theorem of Connell and van den Dries [[7]](#ref7) that a counterexample to the Jacobian conjecture, if one exists, can be taken with integer coefficients and Jacobian determinant $1$ (we quote that theorem as the post states it and have not opened [[7]](#ref7); the post's map is shown as an image, which we have not transcribed or compared with $F_3$). The explicit family and its fibre calculation are the content of this note.

## 2. The map and the statements

Fix $d\ge3$ and put
$$b=d-1,\quad c=d-2,\quad m=bk,\quad \gamma=\frac1{ck},$$
where $k$ is a positive integer multiple of $c$. **We use $k=c=d-2$ throughout the proofs and in the Lean verification.** The research record uses the larger parameter $k=c\,b^{\max(0,d-4)}$; the argument below uses only $c\mid k$, so it applies to that parameter too, and for $d=3,4$ the two choices coincide. Set
$$t=1+mXY,\qquad A=1+kX(XZ-dY),\qquad R=XA.$$
On $X\ne0$ put $U=1/(mX)$, $V=t/X$ and
$$P=-UV-\frac{\gamma}{b}V^2+\gamma R^cV^d,\qquad Q=-bU-2\gamma V+d\gamma R^cV^{d-1}.$$
The map is $F_d=(P,Q,R)$. For a target $(p,q,r)$ put $a=r^c$, $l=q/\gamma$, $u=bp/\gamma$ and
$$h(v)=r^c v^d-v^2-l\,v+u .$$

**Theorem 1.** For every $d\ge3$ and every positive multiple $k$ of $c=d-2$, $P$ and $Q$ extend to elements of $\mathbb Z[X,Y,Z]$, and $\det\partial(P,Q,R)/\partial(X,Y,Z)=+1$. The set of targets over which $F_d$ has exactly $d$ preimages contains a nonempty Zariski-open set.

**Theorem 2 (fibres).** Let $k=c=d-2$.

1. If $r\ne0$, the fibre over $(p,q,r)$ is in bijection with the set of simple roots of $h$ (roots of multiplicity one), by $v=V$.
2. If $r=0$, the fibre consists of one point on the plane $X=0$ together with the two points given by the two roots of the quadratic $h=-v^2-lv+u$ if its discriminant $l^2+4u$ is nonzero. So it has $3$ points, or $1$ point if $l^2+4u=0$.
3. For $r\ne0$ the number of simple roots of $h$ is exactly $d$, $d-2$, $d-3$ or $d-4$, according as the pattern of repeated roots is: none; one double root; one triple root; two double roots. No other pattern occurs.
4. $F_d$ is surjective if and only if $d\ge5$. For $d=3$ the omitted targets are $(p,q,r)=(-\tfrac1{54r^2},-\tfrac1{3r},r)$, $r\ne0$, and for $d=4$ they are $(\tfrac1{48r^2},0,r)$, $r\ne0$.

## 3. Proof of Theorem 1

*Integrality.* Put $L=X(XZ-dY)$ and $M=XY$, so $A=1+kL$ and $t=1+mM$. Clearing denominators,
$$P=\frac{bA^ct^d-ct-t^2}{cmX^2},\qquad Q=\frac{dA^ct^{d-1}-2t-c}{ckX}.$$
Expand the numerators as polynomials in $L,M$. For $P$ the constant term is $b-c-1=0$ and the linear part is $bck\,L+m(bd-c-2)M=cm(L+dM)=cmX^2Z$, because $bd-c-2=cd$ and $bk=m$. A term $L^iM^j$ with $i+j\ge2$ carries a factor $X^2$, since $L$ and $M$ are multiples of $X$. Its coefficient (it comes from $bA^ct^d$, apart from the $-t^2$ term) is divisible by $cm$: if $i\ge2$ it is divisible by $bk^2$, and $cm=cbk$ divides $bk^2$ because $c\mid k$; if $i=1$ then $j\ge1$ and its coefficient is $b\,c\,k\,\mathrm{C}(d,j)\,m^j$, a multiple of $cm$; if $i=0$ then $j\ge2$ and it is divisible by $m^2$ (also for the term $-t^2$), and $cm\mid m^2$ because $c\mid k\mid m$. For $Q$ the constant term is $d-2-c=0$; the linear part is $dck\,L+m(db-2)M$ with $db-2=(d-2)(d+1)$, so both coefficients are multiples of $ck$; every higher coefficient is divisible by $k^2$, hence by $ck$; every nonconstant monomial carries a factor $X$. So $P,Q\in\mathbb Z[X,Y,Z]$; $R=X+kX^2(XZ-dY)$ is already integral. Along the way, on $X=0$ we get $P=Z+(\text{const})Y^2$ and $Q=-Y$.

*Determinant.* On $X\ne0$ the map factors as $(X,Y,Z)\mapsto(U,V,R)\mapsto(P,Q,R)$. The first Jacobian is triangular with diagonal $-1/(mX^2),\,m,\,kX^3$ and determinant $-kX$. For the second, differentiating at fixed $R$,
$$P_UQ_V-P_VQ_U=-VQ_V+bP_V=-bU,$$
because the terms in $V$ and in $R^cV^{d-1}$ cancel separately: the first gives $2\gamma V-2\gamma V$ and the second gives $\gamma R^cV^{d-1}(-d(d-1)+bd)=0$. The product is $bkXU=1$. The determinant is a polynomial by integrality, so the identity $=1$ holds on all of $\mathbb C^3$. $\square$ (Openness: Theorem 2 below.)

## 4. Proof of Theorem 2

*(1) The inverse polynomial.* Let $(X,Y,Z)$ with $X\ne0$ map to $(p,q,r)$. Substituting $U,V$ in the formulas for $P,Q$ gives $h(V)=0$ and $h'(V)=bU/\gamma$ (the second from $Q=q$, the first from $P=p$ after eliminating $U$). Conversely, given a simple root $v$ of $h$, set
$$u'=\frac\gamma b\,h'(v)\ne0,\quad X=\frac1{mu'},\quad Y=\frac{v-1/X}{m},\quad Z=\frac{r-X+dkX^2Y}{kX^3}.$$
These reconstruct $U=u'$, $V=v$, $R=r$; the derivative equation recovers $Q=q$ and then $h(v)=0$ recovers $P=p$. The two maps are mutually inverse, so on the chart $X\ne0$ the fibre is in bijection with the simple roots. If $r\ne0$ then $R=XA\ne0$, so $X\ne0$ and the chart contains the whole fibre. This is (1).

*(2) The plane $r=0$.* Here $h=-v^2-lv+u$ and its simple roots give exactly the points with $X\ne0$ by the chart argument. On $X=0$ we have $R=0$, $Q=-Y$ and $P=Z+\text{const}\cdot Y^2$, so each target with $r=0$ has exactly one preimage there. (Over $\mathbb C$ the quadratic has two simple roots, or one double root and none.)

*(3) The quadratic identity.* For $r\ne0$ the polynomial $h$ has degree $d$, and
$$d\,h(v)-v\,h'(v)=-(d-2)v^2-(d-1)l\,v+d\,u .$$
This is a quadratic with nonzero leading coefficient $-(d-2)$. Every root of $h$ of multiplicity $\mu$ is a root of $\gcd(h,h')$ of multiplicity at least $\mu-1$, and $\gcd(h,h')$ divides this quadratic. Hence $\sum(\mu-1)\le2$ over repeated roots, which leaves four patterns: no repeated root, one double root, one triple root, two double roots. They give $d$, $d-2$, $d-3$, $d-4$ simple roots respectively.

*(4) Image.* For $d\ge5$ every target with $r\ne0$ has at least $d-4\ge1$ simple roots, and every target with $r=0$ has a preimage by (2): $F_d$ is surjective. For $d=3$ a target with $r\ne0$ is omitted exactly when $h$ has no simple root, that is, $h=a(v-\rho)^3$; matching coefficients gives $\rho=1/(3a)$, $l=-1/(3a)$, $u=-1/(27a^2)$, which in the original coordinates are the stated targets (here $\gamma=1$, $b=2$, $a=r$). For $d=4$ it is omitted exactly when $h=a(v^2-\beta)^2$; the missing cubic coefficient forces opposite roots, $\beta=1/(2a)$, $l=0$, $u=1/(4a)$ (here $\gamma=1/4$, $b=3$, $a=r^2$). Both patterns occur, so $d=3,4$ are not surjective.

*Nonempty open set (Theorem 1).* Take the set $r\ne0$ with nonzero discriminant of $h$. It is nonempty: at $r=1,q=0$ a repeated root of $h$ would be a root of $dv^{d-1}-2v$, finitely many values, each forbidding one value of $p$. On it there are $d$ simple roots, hence $d$ preimages. $\square$

**Remark (other characteristics).** The proofs of parts (1) and (2) use only that $b,c,k,m$ are invertible. So for every field $K$ in which $(d-1)(d-2)\ne0$, and every target $(p,q,r)\in K^3$, the set of preimages in $K^3$ of the map obtained by reading the integer polynomials $P,Q,R$ in $K$ is in bijection with the simple roots of $h$ lying in $K$, together with one further point exactly when $r=0$. If moreover $K$ is algebraically closed and $d\ge5$, the map is surjective, because the quadratic of part (3) still has the nonzero leading coefficient $-(d-2)$. Both statements are verified in Lean (`GoodChar.fibreEquiv`, `GoodChar.surjective_of_five`). The counts of exceptional targets in the next remark are proved only in characteristic zero. The sequel [[3]](#ref3) uses this over finite fields.

**Remark (sizes of the exceptional sets).** In each slice $r\ne0$, after the change of coordinates $L=rq/\gamma$, $M=r^2bp/\gamma$ and $w=rv$, the inverse equation is $G(w)-Lw+M=0$ with $G(w)=w^d-w^2$: the fibre is the set of transverse intersections of a line with the graph of $G$. The targets with $d-3$ preimages are the $d-2$ points of the cuspidal tangent lines, and those with $d-4$ preimages are the $(d-2)(d-3)/2$ bitangent lines. These counts are proved by hand in the research record (file `INTEGER_FIBRE_FAMILY.md`) and are not reproved by hand here. They are proved in Lean, over an algebraically closed field of characteristic zero, in `lean/IntegerTangentGeometry.lean` and `lean/IntegerTangentFibres.lean`: `triple_count` (there are $d-2$ cuspidal targets in each slice), `bitangent_count` (there are $n(n+1)/2$ bitangent targets, $n=d-3$), and `physical_card` (the fibre over a target with $r\ne0$ has $d-3$, $d-4$, $d-2$ or $d$ points according as the normalised line is a cuspidal tangent, a bitangent, another tangent, or transverse).

## 5. Checks

`checks/check_integer_family.py` (Python with SymPy and NumPy, exact integer arithmetic; last line `PASS`) does the following for $d=3,\dots,8$ with $k=c$, and for $d=5,6$ also with $k=c\,b^{\max(0,d-4)}$.

* $P$ and $Q$ are obtained by exact polynomial division over $\mathbb Z$ (remainder zero, product checked back), and $\det\partial(P,Q,R)/\partial(X,Y,Z)$ is expanded and equals $1$ identically.
* The quadratic identity of §4(3) is verified symbolically.
* For $k=c$ and each $d\le8$ the value of the map is tabulated at **all** $101^3$ points of $\mathbb F_{101}^3$; the size of every fibre, including all targets with $r=0$, equals the number of simple roots of $h$ in $\mathbb F_{101}$ (plus one when $r=0$), as Theorem 2 predicts.
* For every target $(L,M)$ in $\mathbb F_\ell^2$, $\ell\in\{101,103,107,109,113,127,131\}$, the number of simple roots of $w^d-w^2-Lw+M$ over $\overline{\mathbb F}_\ell$ lies in $\{d,d-2,d-3,d-4\}$, with $0$ occurring exactly for $d=3,4$; for $d\ge5$ all four values occur.

Two further scripts were written independently of the first (own polynomial and finite-field arithmetic, no shared code).

* `checks/h3_general_k.py`: for $d=3,\dots,9$ and $k\in\{c,2c,3c,5c,7c,c\,b^{\max(0,d-4)}\}$, exact integrality of $P,Q$ (coefficient by coefficient), $\det=1$, and $Q(0,Y,Z)=-Y$, $P(0,Y,Z)=Z+CY^2$; for $k=c+1$ (not a multiple of $c$) integrality fails for every $d=4,\dots,9$.
* `checks/h1_law_bruteforce.py`: for $20$ pairs $(d,\ell)$ with $3\le d\le13$ and $\ell\nmid(d-1)(d-2)$, and extension degrees $e$ up to $6$ ($67$ triples $(d,\ell,e)$, fields of up to $729$ elements), the map with $k=c$ is evaluated at all points of $\mathbb F_{\ell^e}^3$; the number of preimages of every target in $\mathbb F_\ell^3$ equals the number of simple roots of $h$ in $\mathbb F_{\ell^e}$ (plus one when $r=0$).

These finite checks support the theorems; the proofs are the hand proofs above.

## 6. Lean statements

The Lean project in `lean/` treats $d=n+3$ and $k=c=d-2$. Its polynomials $P,Q$ are given by explicit division-free expressions (`IntegralExtension.outputs`), and `IntegralExtension.numerators` proves $b\,A^ct^d-ct-t^2=bc^2X^2P$ and $d\,A^ct^{d-1}-2t-c=c^2XQ$ in every commutative ring; in $\mathbb Z[X,Y,Z]$ these identities determine $P$ and $Q$, so they are the polynomials of §2. The table lists which declaration corresponds to which statement and under which hypotheses.

| Statement | Lean declaration | File | Setting in Lean |
|:---------------------------|:--------------------------------------|:-----|:-------------------------|
| Thm 1, integrality | `numerators`, `outputs_zero` | E | any commutative ring |
| Thm 1, determinant | `determinant_one` | F | $\mathbb Z[X,Y,Z]$ |
| Thm 1, open set with $d$ preimages | `generic_degree` | F | alg. closed, char. $0$ |
| Thm 2 (1); one extra point iff $r=0$ | `fibreEquiv` | F | field, char. $0$ |
| the same in good characteristic | `fibreEquiv`, `card_fibre` | G | field, $(d-1)(d-2)\ne0$ |
| Thm 2 (2), $1$ or $3$ points | `boundary_card` | T | alg. closed, char. $0$ |
| Thm 2 (3), identity | `quadratic_remainder` | I | any field |
| Thm 2 (3), sizes $d,d-2,d-3,d-4$ | `physical_card` | T | alg. closed, char. $0$ |
| Thm 2 (4), threshold | `surjective_iff` | F | alg. closed, char. $0$ |
| Thm 2 (4), surjective for $d\ge5$ | `surjective_of_five` | G | alg. closed, $(d-1)(d-2)\ne0$ |
| preimage over an extension of degree $\le d$ | `preimage_over_small_extension` | G | field, $(d-1)(d-2)\ne0$, $r\ne0$ |
| Thm 2 (4), omitted targets, all $r\ne0$ | `cubic_omitted_iff`, `quartic_omitted_iff` | O | alg. closed, char. $0$ |
| Remark, counts $d-2$, $(d-2)(d-3)/2$ | `triple_count`, `bitangent_count` | U | alg. closed, char. $0$ |

Files: E = `IntegralExtension.lean`, I = `IntegerFibre.lean`, F = `IntegerFamily.lean` (these three in the original project, namespaces `IntegralExtension`, `IntegerFibre`, `IntegerFamily`); G = `GoodCharFibre.lean` (namespace `GoodChar`), O = `OmittedTargets.lean` (namespace `OmittedTargets`), U = `IntegerTangentGeometry.lean`, T = `IntegerTangentFibres.lean` (both in namespace `IntegerTangent`).

What the Lean statements do not say. (i) Nothing is formalised for $k\ne c$. (ii) Theorem 2 (3) is formalised through the geometry of the normalised line, not through the words "pattern of repeated roots": `physical_card` distinguishes the cases by membership in the finite sets `tripleTargets` and `bitangentTargets` and by the existence of a tangent root, and `mem_tripleTargets`, `bitangent_graph_iff` identify these sets with "some root of multiplicity at least three" and "two distinct roots at which the polynomial and its derivative vanish". (iii) The hand proof of integrality in §3 (divisibility of coefficients) is not what Lean checks; Lean checks the explicit quotient. (iv) In positive characteristic only the fibre description, the surjectivity for $d\ge5$ and the bound $d$ on the degree of an extension containing a preimage are formalised.

## Status and scope

*Hand proofs.* Theorems 1 and 2 are hand proofs over $\mathbb C$ (the argument works over any field of characteristic zero, and in characteristic $\ell$ not dividing the denominators). The sizes of the exceptional sets in the Remark are quoted, not reproved. *Exact computations.* The checks of §5 are exact computations at finitely many degrees and fields. *Lean.* For each $d=n+3$ and the normalisation $k=c=d-2$, every part of Theorems 1 and 2 has a Lean counterpart, listed with its hypotheses in §6. The ten files of the original project (`IntegerFamily.lean` and its imports) prove `determinant_one`, `evaluation`, `fibreEquiv`, `generic_degree` and `surjective_iff`; an independent kernel check with Nanoda accepted an export of 18 named declarations of that project, these five among them (20,334 declarations checked, zero errors, only the axioms `propext`, `Quot.sound`, `Classical.choice`; see `lean/Item5ExternalAudit.txt`). Four further files were added on 6 December 2026: `IntegerTangentGeometry.lean` and `IntegerTangentFibres.lean` (fibre sizes and counts of exceptional targets; written with the original project, not published before), `GoodCharFibre.lean` (good characteristic) and `OmittedTargets.lean` (omitted targets for every $r\ne0$). These four were compiled with Lean 4.35.0-rc3 against the same sources and each main declaration depends only on the same three axioms, but they have not been replayed with an independent kernel checker, and the complete project has not been rebuilt with `lake build` since they were added. The Lean files do not cover any $k\ne c$. *Review.* The review so far is internal: AI research agents, including a second agent that re-derived the integrality and determinant argument and ran the checks, and a third that compared every Lean statement with the numbered statements, wrote the two independent checks of §5 and the two new Lean files. No outside specialist has reviewed this note. *Prior work.* The all-degree construction and the image threshold are due to Gallagher and (as a public note) trevor050, the tangent-line mechanism to Speyer and Gao; Migus has an explicit family for the even degrees in the real setting; priority for the explicit integral formulas is not established and we claim only what is listed at the end of §1. The sequel [[3]](#ref3) studies the finite-field extension degrees needed to recover the fibres of this family.

*AI assistance.* This work was produced with AI research agents (OpenAI Codex and Anthropic Claude) directed by the author.

## References

1. <a id="ref1"></a>S. Gao, *Counterexamples to the Jacobian conjecture in dimensions greater than two*, arXiv:[2608.00222](https://arxiv.org/abs/2608.00222) (v1 31 July 2026, v2 4 November 2026).
2. <a id="ref2"></a>trevor050, public exact-image note on the all-degree family, [GitHub gist](https://gist.github.com/trevor050/d460aecef73931964802dd14e442c86d), 20 July 2026 (not independently reviewed).
3. <a id="ref3"></a>D. Kiselev, *Extension degrees for the fibres of an integer determinant-one family*, this repository, `papers/extension-degrees/`.
4. <a id="ref4"></a>Alexis Gallagher, *An infinite family of counterexamples to the Jacobian Conjecture in dimension three: every generic fiber degree $n\ge3$ occurs*, preprint, Zenodo, 20 July 2026, doi:[10.5281/zenodo.21479195](https://doi.org/10.5281/zenodo.21479195) (description read); and [*The Jacobian counterexample, explained*](https://jacobianfun.org/jacobian-explained) (weighted-lift family; page updated 22 July 2026).
5. <a id="ref5"></a>P. Migus, *Generic degrees of real polynomial Keller maps with non-dense image*, arXiv:[2607.21572](https://arxiv.org/abs/2607.21572) (v1 23 July 2026; abstract read only).
6. <a id="ref6"></a>N8 Programs, post on X, 20 July 2026, `x.com/N8Programs/status/2079061392649302185` (read 6 December 2026; the map is given as an image).
7. <a id="ref7"></a>E. Connell, L. van den Dries, *Injective polynomial maps and the Jacobian conjecture*, J. Pure Appl. Algebra 28 (1983), 235–239 (not opened; cited as quoted in [6]).
8. <a id="ref8"></a>T. Tao, [*A digestion of the Jacobian conjecture counterexample*](https://terrytao.wordpress.com/2026/07/21/a-digestion-of-the-jacobian-conjecture-counterexample/), blog post, 21 July 2026 (first part read).
9. <a id="ref9"></a>A. van den Essen, *An elementary way to find a counterexample to the Jacobian Conjecture*, arXiv:[2609.17795](https://arxiv.org/abs/2609.17795) (v1 15 September 2026; Section 5 read).
