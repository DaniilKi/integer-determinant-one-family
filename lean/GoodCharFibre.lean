/-
GoodCharFibre.lean  (hardening unit integer-family-05, 6 December 2026)

The fibre rule of the integer determinant-one family F_d, d = n + 3, k = c = d - 2, over EVERY field K in
which (d-2) = n+1 and (d-1) = n+2 are invertible ("good characteristic").  The published Lean
(`IntegerFamily.fibreEquiv`) assumes `CharZero K`.

Paper statements covered:
* Paper 05, Theorem 2 (1) and the "one point on X = 0" part of (2), now in every good characteristic;
* sequel "Extension degrees ...", Theorem 1: the sentence "the preimages in K^3 correspond to the simple
  roots of f in K" (here with the polynomial h in the variable v = V, before the substitution w = r v),
  for every field K, in particular K = F_{q^e}; and part 1 (r = 0 always has a K-rational preimage);
* sequel Theorem 1 (4), last clause: for d >= 5 there are no geometric holes in good characteristic
  (`surjective_of_five`).

Trust boundary.  `value n` is the evaluation, through `Int.castRingHom K`, of the same three integer
polynomials `IntegerFamily.polynomials n` used by the published project (so "reduction modulo p" is modelled
exactly).  NOT formalised here: the arithmetic count A(e) over finite fields (which roots of an irreducible
factor lie in F_{q^e}), the gcd formula, the sizes d, d-2, d-3, d-4 in positive characteristic.

Imports the module `IntegerFamily` as built in the shared project (sources byte-identical to the published
repository).  The proofs of `outputs_on_chart`, `sourceEquiv`, `fullEquiv`, `exists_simple` follow the published
proofs with the hypothesis `CharZero K` replaced by the two non-vanishing hypotheses.
-/
import IntegerFamily
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.Tower

namespace GoodChar

open IntegerFibre IntegralExtension Polynomial

variable {K : Type*} [Field K]

/-- Third coordinate R = X (1 + k X (X Z - d Y)), k = d - 2 = n + 1. -/
def third (n : ℕ) (x y z : K) : K :=
  x*(1+((n:K)+1)*x*(x*z-((n:K)+3)*y))

/-- The three integer polynomials of the published project, evaluated in an arbitrary field. -/
noncomputable def value (n : ℕ) (s : K × K × K) : K × K × K :=
  let e := MvPolynomial.eval₂Hom (Int.castRingHom K) ![s.1,s.2.1,s.2.2]
  ((IntegerFamily.polynomials n).1 |> e,(IntegerFamily.polynomials n).2.1 |> e,
    (IntegerFamily.polynomials n).2.2 |> e)

/-- The inverse polynomial h(v) = r^(d-2) v^d - v^2 - (q/γ) v + (d-1) p/γ, γ = 1/(d-2)^2. -/
noncomputable def target (n : ℕ) (p q r : K) : K[X] :=
  inversePolynomial n (r^(n+1)) (q/(1/((n:K)+1)^2)) (((n:K)+2)*p/(1/((n:K)+1)^2))

private theorem map_tail {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (t z : R) (n : ℕ) : f (tail t z n) = tail (f t) (f z) n := by
  induction n with
  | zero => simp [tail]
  | succ n ih => simp [tail,ih]

theorem evaluation (n : ℕ) (x y z : K) :
    value n (x,y,z) = ((outputs n x y z).1,(outputs n x y z).2,third n x y z) := by
  unfold value IntegerFamily.polynomials
  simp only [outputs,mixedTail,map_tail,third,map_add,map_sub,map_mul,map_pow,
    map_natCast,map_ofNat,map_one,MvPolynomial.eval₂Hom_X']
  <;> rfl

private theorem cancel_chart_power (A t x : K) (n j : ℕ) (hx : x ≠ 0) :
    (x*A)^n * (t/x)^(n+j) = A^n*t^(n+j)/x^j := by
  rw [mul_pow, div_pow, pow_add x n j]
  field_simp
  <;> ring

private theorem cleared (n : ℕ) (b c d A t x p q : K) (hb : b ≠ 0) (hc : c ≠ 0) (hx : x ≠ 0)
    (hp : b*A^(n+1)*t^(n+3)-c*t-t^2 = b*c^2*x^2*p)
    (hq : d*A^(n+1)*t^(n+2)-2*t-c = c^2*x*q) :
    p = -(1/(b*c*x))*(t/x)-(1/c^2)/b*(t/x)^2+1/c^2*((x*A)^(n+1)*(t/x)^(n+3)) ∧
    q = -b*(1/(b*c*x))-2*(1/c^2)*(t/x)+d*(1/c^2)*((x*A)^(n+1)*(t/x)^(n+2)) := by
  rw [cancel_chart_power A t x (n+1) 2 hx, cancel_chart_power A t x (n+1) 1 hx]
  constructor
  · apply (mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hb (pow_ne_zero 2 hc)) (pow_ne_zero 2 hx)))
    calc
      b*c^2*x^2*p = _ := hp.symm
      _ = _ := by field_simp; ring
  · apply (mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hc) hx))
    calc
      c^2*x*q = _ := hq.symm
      _ = _ := by field_simp; ring

/-- The integral polynomial map agrees with the chart formulas off X = 0, in good characteristic. -/
theorem outputs_on_chart (n : ℕ) (hc : (n:K)+1 ≠ 0) (hb : (n:K)+2 ≠ 0) (x y z : K) (hx : x ≠ 0) :
    outputs n x y z =
      (first n ((third n x y z)^(n+1)) (1/((n:K)+1)^2)
          (1/(((n:K)+2)*((n:K)+1)*x)) (1/x+((n:K)+2)*((n:K)+1)*y),
        second n ((third n x y z)^(n+1)) (1/((n:K)+1)^2)
          (1/(((n:K)+2)*((n:K)+1)*x)) (1/x+((n:K)+2)*((n:K)+1)*y)) := by
  let c : K := (n:K)+1
  let b : K := (n:K)+2
  let d : K := (n:K)+3
  let t := 1+b*c*x*y
  let A := 1+c*x*(x*z-d*y)
  have hc' : c ≠ 0 := hc
  have hb' : b ≠ 0 := hb
  have hr : third n x y z = x*A := rfl
  have hv : 1/x + b*c*y = t/x := by dsimp [t]; field_simp
  obtain ⟨hp,hq⟩ := numerators n x y z
  change b*A^(n+1)*t^(n+3)-c*t-t^2 = b*c^2*x^2*(outputs n x y z).1 at hp
  change d*A^(n+1)*t^(n+2)-2*t-c = c^2*x*(outputs n x y z).2 at hq
  change outputs n x y z = (first n _ (1/c^2) (1/(b*c*x)) (1/x+b*c*y),
      second n _ (1/c^2) (1/(b*c*x)) (1/x+b*c*y))
  rw [hr,hv]
  have h := cleared n b c d A t x _ _ hb' hc' hx hp hq
  apply Prod.ext
  · simpa only [first, mul_assoc] using h.1
  · simpa only [second, mul_assoc] using h.2

def sourceFibre (n : ℕ) (p q r : K) (s : ChartInput K) : Prop :=
  outputs n s.1.val s.2.1 s.2.2 = (p,q) ∧ third n s.1.val s.2.1 s.2.2 = r

private def intermediate (n : ℕ) (γ p q r : K) (s : ChartInput K) : Prop :=
  first n (r^(n+1)) γ s.1.val s.2.1 = p ∧
    second n (r^(n+1)) γ s.1.val s.2.1 = q ∧ s.2.2 = r

/-- On X ≠ 0 the fibre over any target is in bijection with the simple roots of the inverse polynomial. -/
noncomputable def sourceEquiv (n : ℕ) (hc : (n:K)+1 ≠ 0) (hb : (n:K)+2 ≠ 0) (p q r : K) :
    {s : ChartInput K // sourceFibre n p q r s} ≃
    {v : K // (target n p q r).IsRoot v ∧ ¬ (target n p q r).derivative.IsRoot v} := by
  let c : K := (n:K)+1
  let b : K := (n:K)+2
  let d : K := (n:K)+3
  let γ := 1/c^2
  have hc' : c ≠ 0 := hc
  have hb' : b ≠ 0 := hb
  let e := sourceChart (b*c) c d (mul_ne_zero hb' hc') hc'
  have H (s : ChartInput K) : sourceFibre n p q r s ↔ intermediate n γ p q r (e s) := by
    obtain ⟨⟨x,hx⟩,y,z⟩ := s
    have he := outputs_on_chart n hc hb x y z hx
    change outputs n x y z = (first n _ γ (1/(b*c*x)) (1/x+b*c*y),
      second n _ γ (1/(b*c*x)) (1/x+b*c*y)) at he
    have hR : x+c*x^2*(x*z-d*y) = third n x y z := by
      change _ = x*(1+c*x*(x*z-d*y))
      ring
    change (outputs n x y z = (p,q) ∧ third n x y z = r) ↔
      first n (r^(n+1)) γ (1/(b*c*x)) (1/x+b*c*y) = p ∧
      second n (r^(n+1)) γ (1/(b*c*x)) (1/x+b*c*y) = q ∧ x+c*x^2*(x*z-d*y)=r
    rw [hR,he]
    by_cases h : third n x y z = r
    · simp [h]
    · simp [h]
  refine (e.subtypeEquiv H).trans (Equiv.trans ?_ (chartFibreEquiv n (r^(n+1)) γ p q
    (one_div_ne_zero (pow_ne_zero _ hc')) hb'))
  exact
    { toFun := fun s => ⟨(s.val.1.val,s.val.2.1),s.val.1.property,s.property.1,s.property.2.1⟩
      invFun := fun t => ⟨(⟨t.val.1,t.property.1⟩,t.val.2,r),t.property.2.1,t.property.2.2,rfl⟩
      left_inv := by rintro ⟨⟨u,v,w⟩,h⟩; obtain ⟨_,_,rfl⟩ := h; rfl
      right_inv := fun _ => rfl }

/-- Every fibre is its set of simple inverse roots, plus exactly one extra point if r = 0. -/
noncomputable def fullEquiv (n : ℕ) (hc : (n:K)+1 ≠ 0) (hb : (n:K)+2 ≠ 0) (p q r : K) :
    {s : K × K × K // outputs n s.1 s.2.1 s.2.2 = (p,q) ∧ third n s.1 s.2.1 s.2.2 = r} ≃
    {v : K // (target n p q r).IsRoot v ∧ ¬ (target n p q r).derivative.IsRoot v}
      ⊕ PLift (r=0) := by
  classical
  let c := (outputs n 0 (1:K) 0).1
  have hplane : outputs n 0 (-q) (p-c*(-q)^2) = (p,q) := by rw [outputs_zero]; simp [c]
  refine Equiv.trans ?_ (Equiv.sumCongr (sourceEquiv n hc hb p q r) (Equiv.refl _))
  exact
    { toFun := fun s => if hx : s.val.1=0 then
          Sum.inr ⟨by simpa [← s.property.2,hx,third]⟩
        else Sum.inl ⟨(⟨s.val.1,hx⟩,s.val.2),s.property⟩
      invFun := fun w => match w with
        | Sum.inl s => ⟨(s.val.1.val,s.val.2),s.property⟩
        | Sum.inr h => ⟨(0,-q,p-c*(-q)^2),hplane,by simp [third,h.down]⟩
      left_inv := by
        rintro ⟨⟨x,y,z⟩,hp,hr⟩
        by_cases hx : x=0
        · subst x
          rw [outputs_zero] at hp
          have hy : -y=q := congrArg Prod.snd hp
          have hz : z+c*y^2=p := congrArg Prod.fst hp
          apply Subtype.ext
          simp [← hy,← hz]
        · apply Subtype.ext
          simp [hx]
      right_inv := by
        rintro (⟨⟨⟨x,hx⟩,y,z⟩,hs⟩ | ⟨hr⟩)
        · simp [hx]
        · simp }

/-- MAIN.  Fibre rule in good characteristic: for every field K in which d-2 and d-1 are invertible and
every target (p,q,r) in K^3, the K-rational fibre of the reduced integer map is in bijection with the simple
roots in K of the inverse polynomial, plus one extra point exactly when r = 0. -/
noncomputable def fibreEquiv (n : ℕ) (hc : (n:K)+1 ≠ 0) (hb : (n:K)+2 ≠ 0) (p q r : K) :
    {s : K × K × K // value n s = (p,q,r)} ≃
    {v : K // (target n p q r).IsRoot v ∧ ¬ (target n p q r).derivative.IsRoot v}
      ⊕ PLift (r=0) := by
  refine (Equiv.subtypeEquivRight ?_).trans (fullEquiv n hc hb p q r)
  rintro ⟨x,y,z⟩
  change value n (x,y,z) = (p,q,r) ↔ outputs n x y z = (p,q) ∧ third n x y z = r
  simp [evaluation,Prod.ext_iff,and_assoc]

/-- For r ≠ 0 the number of K-rational preimages equals the number of simple roots in K. -/
theorem card_fibre (n : ℕ) (hc : (n:K)+1 ≠ 0) (hb : (n:K)+2 ≠ 0) (p q r : K) (hr : r ≠ 0) :
    Nat.card {s : K × K × K // value n s = (p,q,r)} =
      Nat.card {v : K // (target n p q r).IsRoot v ∧ ¬ (target n p q r).derivative.IsRoot v} := by
  letI : IsEmpty (PLift (r=0)) := ⟨fun h => hr h.down⟩
  exact Nat.card_congr ((fibreEquiv n hc hb p q r).trans (Equiv.sumEmpty _ _))

/-- Every target with r = 0 has a K-rational preimage (sequel, Theorem 1 (1)). -/
theorem exists_preimage_of_zero (n : ℕ) (hc : (n:K)+1 ≠ 0) (hb : (n:K)+2 ≠ 0) (p q : K) :
    ∃ s : K × K × K, value n s = (p,q,0) :=
  ⟨_, ((fibreEquiv n hc hb p q 0).symm (Sum.inr ⟨rfl⟩)).property⟩

/-- Characteristic-free copy of `FibreMultiplicity.exists_simple`. -/
theorem exists_simple (p a b : K[X])
    (hsplit : p.roots.card = p.natDegree)
    (he : a*p+b*p.derivative ≠ 0)
    (hdeg : 2*(a*p+b*p.derivative).natDegree < p.natDegree) :
    ∃ t : K, p.IsRoot t ∧ ¬ p.derivative.IsRoot t := by
  classical
  let e := a*p+b*p.derivative
  have hp : p ≠ 0 := by rintro rfl; simp at he
  by_contra! hall
  have hle : p.roots ≤ e.roots + e.roots := by
    apply Multiset.le_iff_count.mpr
    intro t
    rw [Multiset.count_add, count_roots, count_roots]
    by_cases hr : p.IsRoot t
    · have hm : 1 < p.rootMultiplicity t :=
        (one_lt_rootMultiplicity_iff_isRoot hp).2 ⟨hr, hall t hr⟩
      have hpdiv := p.pow_rootMultiplicity_dvd t
      have hdiv : (X-C t)^(p.rootMultiplicity t-1) ∣ e := by
        apply dvd_add
        · exact dvd_mul_of_dvd_right
            ((pow_dvd_pow _ (Nat.sub_le _ _)).trans hpdiv) _
        · exact dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd hpdiv) _
      have hmul := (le_rootMultiplicity_iff he).2 hdiv
      change p.rootMultiplicity t - 1 ≤ e.rootMultiplicity t at hmul
      omega
    · simp [rootMultiplicity_eq_zero hr]
  have hcard := Multiset.card_le_card hle
  rw [Multiset.card_add, hsplit] at hcard
  have := e.card_roots'
  change 2*e.natDegree < p.natDegree at hdeg
  omega

/-- In good characteristic and degree d = n + 3 ≥ 5, the inverse polynomial with nonzero leading
coefficient has a simple root in an algebraically closed field. -/
theorem exists_simple_root [IsAlgClosed K] (n : ℕ) (hc : (n:K)+1 ≠ 0) (hn : 2 ≤ n) (a l w : K)
    (ha : a ≠ 0) :
    ∃ v : K, (inversePolynomial n a l w).IsRoot v ∧ ¬ (inversePolynomial n a l w).derivative.IsRoot v := by
  let H := inversePolynomial n a l w
  have hd : H.natDegree = n+3 := by
    have hlow : (-X^2-C l*X+C w : K[X]).natDegree ≤ 2 := by compute_degree
    have he : H = C a*X^(n+3) + (-X^2-C l*X+C w) := by
      dsimp [H,inversePolynomial]; ring
    rw [he, natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul_X_pow _ _ ha]
    rw [natDegree_C_mul_X_pow _ _ ha]
    omega
  let E := C ((n : K)+3)*H + (-X)*H.derivative
  have he : E = -C ((n : K)+1)*X^2 - C (((n : K)+2)*l)*X + C (((n : K)+3)*w) := by
    simpa [E, H,sub_eq_add_neg] using quadratic_remainder n a l w
  have hedeg : E.natDegree ≤ 2 := by rw [he]; compute_degree
  have hne : E ≠ 0 := by
    intro h
    have hh : E.coeff 2 = 0 := by rw [h]; simp
    have h2 : (-C ((n : K)+1)*X^2 - C (((n : K)+2)*l)*X + C (((n : K)+3)*w) : K[X]).coeff 2
        = -((n:K)+1) := by
      rw [← C_neg, coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      simp
    rw [he, h2] at hh
    exact hc (neg_eq_zero.mp hh)
  exact exists_simple H _ _
    (IsAlgClosed.splits H).natDegree_eq_card_roots.symm hne
    (show 2*E.natDegree < H.natDegree by omega)

/-- No geometric holes for d ≥ 5 in good characteristic (sequel, Theorem 1 (4), last clause;
Paper 05, Theorem 2 (4), "if" direction, now in every good characteristic). -/
theorem surjective_of_five [IsAlgClosed K] (n : ℕ) (hc : (n:K)+1 ≠ 0) (hb : (n:K)+2 ≠ 0)
    (hn : 2 ≤ n) : Function.Surjective (value (K:=K) n) := by
  rintro ⟨p,q,r⟩
  by_cases hr : r = 0
  · subst hr
    exact exists_preimage_of_zero n hc hb p q
  · obtain ⟨v,hv,hv'⟩ := exists_simple_root n hc hn (r^(n+1)) (q/(1/((n:K)+1)^2))
      (((n:K)+2)*p/(1/((n:K)+1)^2)) (pow_ne_zero _ hr)
    exact ⟨_, ((fibreEquiv n hc hb p q r).symm (Sum.inl ⟨v,hv,hv'⟩)).property⟩

/-- Base change of the inverse polynomial: a target with coordinates in a subfield k has, over K, the
image of the polynomial over k.  (Used to read `card_fibre` for K = F_{q^e} and a target in F_q^3.) -/
theorem target_map {k : Type*} [Field k] (f : k →+* K) (n : ℕ) (p q r : k) :
    (target n p q r).map f = target n (f p) (f q) (f r) := by
  simp [target, inversePolynomial, map_ofNat]

/-- In characteristic zero these are the objects of the published project. -/
theorem value_eq_published [CharZero K] (n : ℕ) (s : K × K × K) :
    value n s = IntegerFamily.value n s := rfl

theorem target_eq_published [CharZero K] (n : ℕ) (p q r : K) :
    target n p q r = targetPolynomial n p q r := rfl

section SmallExtension

open IntermediateField

theorem target_natDegree (n : ℕ) (p q r : K) (hr : r ≠ 0) : (target n p q r).natDegree = n+3 := by
  have ha : r^(n+1) ≠ 0 := pow_ne_zero _ hr
  have hlow : (-X^2-C (q/(1/((n:K)+1)^2))*X+C (((n:K)+2)*p/(1/((n:K)+1)^2)) : K[X]).natDegree ≤ 2 := by
    compute_degree
  have he : target n p q r = C (r^(n+1))*X^(n+3) +
      (-X^2-C (q/(1/((n:K)+1)^2))*X+C (((n:K)+2)*p/(1/((n:K)+1)^2))) := by
    dsimp [target,inversePolynomial]; ring
  rw [he, natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul_X_pow _ _ ha]
  rw [natDegree_C_mul_X_pow _ _ ha]
  omega

/-- Sequel, Theorem 1 (4), "every attainable target has a preimage over an extension of degree at most d",
for an arbitrary base field K of good characteristic: if a target (p,q,r) in K^3 with r ≠ 0 has a preimage
with coordinates in some extension field Ω, then it has a preimage with coordinates in an intermediate
field L of degree at most d = n + 3 over K (L = K(v), v the root attached to the given preimage). -/
theorem preimage_over_small_extension {Ω : Type*} [Field Ω] [Algebra K Ω] (n : ℕ)
    (hc : (n:K)+1 ≠ 0) (hb : (n:K)+2 ≠ 0) (p q r : K) (hr : r ≠ 0) (s : Ω × Ω × Ω)
    (hs : value n s = (algebraMap K Ω p, algebraMap K Ω q, algebraMap K Ω r)) :
    ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧ Module.finrank K L ≤ n+3 ∧
      ∃ t : L × L × L, value n t = (algebraMap K L p, algebraMap K L q, algebraMap K L r) := by
  have hcΩ : ((n:Ω)+1) ≠ 0 := by
    intro h
    apply hc
    apply (algebraMap K Ω).injective
    simpa using h
  have hbΩ : ((n:Ω)+2) ≠ 0 := by
    intro h
    apply hb
    apply (algebraMap K Ω).injective
    simpa [map_ofNat] using h
  have hrΩ : algebraMap K Ω r ≠ 0 := by
    intro h
    exact hr ((algebraMap K Ω).injective (by simpa using h))
  let P := target n p q r
  have hPΩ : target n (algebraMap K Ω p) (algebraMap K Ω q) (algebraMap K Ω r) =
      P.map (algebraMap K Ω) := (target_map (algebraMap K Ω) n p q r).symm
  obtain ⟨v, hv0, hv1⟩ : ∃ v : Ω, (P.map (algebraMap K Ω)).IsRoot v ∧
      ¬ (P.map (algebraMap K Ω)).derivative.IsRoot v := by
    rcases (fibreEquiv n hcΩ hbΩ _ _ _) ⟨s, hs⟩ with w | h
    · exact ⟨w.val, by rw [← hPΩ]; exact w.property⟩
    · exact absurd h.down hrΩ
  have hP0 : P ≠ 0 := by
    intro h
    have h3 := target_natDegree n p q r hr
    rw [show target n p q r = P from rfl, h, natDegree_zero] at h3
    omega
  have hav : aeval v P = 0 := by
    have h := hv0
    rwa [IsRoot.def, eval_map_algebraMap] at h
  have hint : IsIntegral K v := isAlgebraic_iff_isIntegral.mp ⟨P, hP0, hav⟩
  let L : IntermediateField K Ω := K⟮v⟯
  haveI : FiniteDimensional K L := adjoin.finiteDimensional hint
  have hfin : Module.finrank K L ≤ n+3 := by
    have h1 : Module.finrank K L = (minpoly K v).natDegree := adjoin.finrank hint
    have h2 : (minpoly K v).natDegree ≤ P.natDegree :=
      natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K v hP0 hav)
    have h3 : P.natDegree = n+3 := target_natDegree n p q r hr
    omega
  let g : L := AdjoinSimple.gen K v
  have hg : algebraMap L Ω g = v := AdjoinSimple.algebraMap_gen K v
  have hcL : ((n:L)+1) ≠ 0 := by
    intro h
    apply hc
    apply (algebraMap K L).injective
    simpa using h
  have hbL : ((n:L)+2) ≠ 0 := by
    intro h
    apply hb
    apply (algebraMap K L).injective
    simpa [map_ofNat] using h
  have hPL : target n (algebraMap K L p) (algebraMap K L q) (algebraMap K L r) =
      P.map (algebraMap K L) := (target_map (algebraMap K L) n p q r).symm
  have key (R : K[X]) : algebraMap L Ω ((R.map (algebraMap K L)).eval g) =
      (R.map (algebraMap K Ω)).eval v := by
    rw [eval_map_algebraMap, eval_map_algebraMap, ← aeval_algebraMap_apply, hg]
  have hg0 : (P.map (algebraMap K L)).IsRoot g := by
    change (P.map (algebraMap K L)).eval g = 0
    apply (algebraMap L Ω).injective
    rw [key P, map_zero]
    exact hv0
  have hg1 : ¬ (P.map (algebraMap K L)).derivative.IsRoot g := by
    intro h
    have h' : (P.map (algebraMap K L)).derivative.eval g = 0 := h
    apply hv1
    change (P.map (algebraMap K Ω)).derivative.eval v = 0
    rw [derivative_map, ← key P.derivative, ← derivative_map, h', map_zero]
  have hsimple : (target n (algebraMap K L p) (algebraMap K L q) (algebraMap K L r)).IsRoot g ∧
      ¬ (target n (algebraMap K L p) (algebraMap K L q) (algebraMap K L r)).derivative.IsRoot g := by
    rw [hPL]
    exact ⟨hg0, hg1⟩
  exact ⟨L, inferInstance, hfin, _,
    ((fibreEquiv n hcL hbL _ _ _).symm (Sum.inl ⟨g, hsimple⟩)).property⟩

end SmallExtension

end GoodChar

#print axioms GoodChar.evaluation
#print axioms GoodChar.fibreEquiv
#print axioms GoodChar.card_fibre
#print axioms GoodChar.exists_preimage_of_zero
#print axioms GoodChar.surjective_of_five
#print axioms GoodChar.target_map
#print axioms GoodChar.preimage_over_small_extension
#print axioms GoodChar.value_eq_published
#print axioms GoodChar.target_eq_published
