# An integer determinant-one family of every generic fibre degree

**Daniil Kiselev**

**Abstract.** An explicit integral normalization gives a determinant-one map of complex three-space in every generic degree $d\ge3$. Simple roots of one polynomial count the points in every fibre. The map is surjective exactly when $d\ge5$. The all-degree family over the rationals precedes this normalization.

## Theorem

For every integer \(d\ge3\), the map below belongs to \(\mathbb Z[X,Y,Z]^3\), has Jacobian determinant identically \(+1\), and has exactly \(d\) distinct complex preimages over every point of a nonempty Zariski-open subset of \(\mathbb C^3\). Every complex fibre is described below. The map is surjective exactly when \(d\ge5\).

Use the normalization \(k=c=d-2\) throughout.
\[
b=d-1,\quad c=d-2,\quad k=c,\quad m=bk,\quad \gamma=1/(ck).
\]
Set \(t=1+mXY,\ A=1+kX(XZ-dY),\ R=XA\). On \(X\ne0\) set \(U=1/(mX),\ V=t/X\), and define
\[
P=-UV-\frac{\gamma}{b}V^2+\gamma R^cV^d,\qquad
Q=-bU-2\gamma V+d\gamma R^cV^{d-1}.
\]
The output coordinates are \((P,Q,R)\) in that order.

## 1. Cancellation in the integer polynomial ring

Put \(L=X(XZ-dY)\) and \(M=XY\), so \(A=1+kL,\ t=1+mM\). Clearing denominators gives
\[
P=\frac{bA^ct^d-ct-t^2}{cmX^2},\qquad
Q=\frac{dA^ct^{d-1}-2t-c}{ckX}.
\]
Expand each numerator first in the two indeterminates \(L,M\). Both constant terms vanish. For \(P\), the linear part is
\[
bckL+(bd-c-2)mM=cm(L+dM)=cmX^2 Z.
\]
Every term of degree at least two in \(L,M\) is divisible by \(cmX^2\) after substitution. Indeed, both \(L,M\) are multiples of \(X\). A term involving \(L\) comes from \(bA^ct^d\) and its coefficient is divisible by \(bk^2\), since \(k\mid m\). A pure \(M\)-term of degree at least two has coefficient divisible by \(m^2\). Both \(bk^2\) and \(m^2\) are multiples of \(cm\), since \(c\mid k\) and \(m=bk\).

For \(Q\), the linear part is \(dckL+(db-2)mM\). Here \(db-2=(d-2)(d+1)\), so both coefficients are multiples of \(ck\). Every higher coefficient is divisible by \(k^2\), hence by \(ck\). Every nonconstant monomial supplies a factor \(X\). Thus \(P,Q\) extend to integer polynomials on all of affine space. The displayed \(R\) is already integral.

## 2. The determinant, including its sign

On \(X\ne0\) the map factors through \((U,V,R)\). The first Jacobian is triangular, with diagonal entries \(-1/(mX^2),m,kX^3\), so its determinant is \(-kX\). For the second, differentiate at fixed \(R\). The determinant is
\[
P_UQ_V-P_VQ_U=-VQ_V+bP_V=-bU.
\]
Indeed, the terms proportional to \(V\) and \(R^cV^{d-1}\) cancel separately. Multiplying the determinants gives \(bkXU=1\). Section 1 makes the determinant a polynomial, so this identity extends over \(X=0\).

## 3. Exactly \(d\) preimages on a specified open set

For target \((p,q,r)\) define
\[
h(v)=r^c v^d-v^2-(q/\gamma)v+(b/\gamma)p.
\]
For any preimage with \(X\ne0\), substitution gives \(h(V)=0\) and \(h'(V)=bU/\gamma\). Conversely, for any simple root \(v\), set
\[
u=(\gamma/b)h'(v),\quad X=\frac1{mu},\quad
Y=\frac{v-1/X}{m},\quad Z=\frac{r-X+dkX^2Y}{kX^3}.
\]
These formulas reconstruct \(U=u,\ V=v,\ R=r\). The derivative equation recovers \(Q=q\), and then \(h(v)=0\) recovers \(P=p\). Thus each simple root gives exactly one preimage in this chart.

Take the open set where \(r\ne0\) and the discriminant of \(h\) is nonzero. It is nonempty: fix \(r=1,q=0\); a repeated root would have to be one of the finitely many roots of \(dv^{d-1}-2v\), and each forbids only one value of \(p\). On the open set the polynomial has degree \(d\) and \(d\) distinct simple roots. Since \(R=XA\), no point over \(r\ne0\) can have \(X=0\). The reconstructed points therefore exhaust the fibre. This proves the theorem for arbitrary \(d\).

## Scope

The argument actually uses only \(k\) a positive multiple of \(c\), with \(m=bk\) and \(\gamma=1/(ck)\). The accompanying Lean theorems verify the stated normalization \(k=c=d-2\), including the determinant, the fibre description, the generic degree and the surjectivity threshold. Historical priority for the construction is a separate question.
## Every complex fibre and the surjectivity threshold

For \(r\ne0\) the fibre is exactly the set of simple roots of h, including on the discriminant. Write \(a=r^c,\ l=q/\gamma,\ u=bp/\gamma\). Then

\[d h(v)-v h^\prime(v)=-(d-2)v^2-(d-1)l v+d u.\]

This nonzero quadratic is divisible by \(\gcd(h,h^{\prime})\). The sum of (multiplicity minus one) over repeated roots is therefore at most two. The possibilities are one double, two doubles, one triple, or no repeated roots. Counting the simple roots gives \(d-2,d-4,d-3\) or \(d\) respectively whenever that pattern occurs. Every target with \(r\ne0\) has a preimage for \(d\ge5\).

For r=0, h is a quadratic. Its simple roots still give exactly the points with \(X\ne0\). The plane X=0 contributes exactly one additional point. The linear terms in L,M in section 1 give \(Q=-Y\) there, and \(P=Z+C Y^2\) for a constant depending on the scaling. All quadratic terms there are multiples of Y² after division by X², and higher terms vanish. These fibres have one or three points.

The omitted targets are exactly the following, with \(r\ne0\). For d=3 a hole requires \(h=a(v-1/(3a))^3\), so \(l=-1/(3a)\) and \(u=-1/(27a^2)\). For d=4 it requires two double roots. The missing cubic coefficient forces opposite roots, so \(h=a(v^2-1/(2a))^2,\ l=0,\ u=1/(4a)\). Both factorizations give holes. For all \(d\ge5\) the image is all of complex affine three-space.

See [Gao on Gallagher's all-degree construction](https://arxiv.org/abs/2608.00222) and the earlier [public exact-image note](https://gist.github.com/trevor050/d460aecef73931964802dd14e442c86d) giving the same surjectivity threshold for a displayed family. The argument above applies to this integral normalization. Equivalence and historical priority require a formula-by-formula comparison.

Bare integral existence also follows by translating a rational determinant-one map to fix the origin, normalizing its linear part, and replacing $G(X)$ by $G(MX)/M$ for a common denominator $M$. The explicit formulas and fibre calculation give the content of this note. [Gallagher’s construction](https://jacobianfun.org/jacobian-explained).
