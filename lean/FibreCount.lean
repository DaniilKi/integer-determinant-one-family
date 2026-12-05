import FibreMap
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.ComputeDegree

namespace IntegerFibre

open IntegralExtension Polynomial

variable {K : Type*} [Field K] [CharZero K]

abbrev ChartInput (K : Type*) [Zero K] := {x : K // x ≠ 0} × K × K

def sourceFibre (n : ℕ) (p q r : K) (s : ChartInput K) : Prop :=
  outputs n s.1.val s.2.1 s.2.2 = (p,q) ∧ thirdOutput n s.1.val s.2.1 s.2.2 = r

private def intermediate (n : ℕ) (γ p q r : K) (s : ChartInput K) : Prop :=
  first n (r^(n+1)) γ s.1.val s.2.1 = p ∧
    second n (r^(n+1)) γ s.1.val s.2.1 = q ∧ s.2.2 = r

noncomputable def targetPolynomial (n : ℕ) (p q r : K) :=
  let b : K := n+2
  let γ : K := 1/((n:K)+1)^2
  inversePolynomial n (r^(n+1)) (q/γ) (b*p/γ)

/-- Exact classification on x≠0 over any target, including singular levels. -/
noncomputable def sourceFibreEquiv (n : ℕ) (p q r : K) :
    {s : ChartInput K // sourceFibre n p q r s} ≃
    {v : K // (targetPolynomial n p q r).IsRoot v ∧
      ¬ (targetPolynomial n p q r).derivative.IsRoot v} := by
  let c : K := n+1
  let b : K := n+2
  let d : K := n+3
  let γ := 1/c^2
  have hc : c ≠ 0 := by change (n:K)+1 ≠ 0; exact_mod_cast Nat.succ_ne_zero n
  have hb : b ≠ 0 := by change (n:K)+2 ≠ 0; exact_mod_cast (show n+2 ≠ 0 by omega)
  let e := sourceChart (b*c) c d (mul_ne_zero hb hc) hc
  have H (s : ChartInput K) : sourceFibre n p q r s ↔ intermediate n γ p q r (e s) := by
    obtain ⟨⟨x,hx⟩,y,z⟩ := s
    have he := outputs_on_chart n x y z hx
    change outputs n x y z = (first n _ γ (1/(b*c*x)) (1/x+b*c*y),
      second n _ γ (1/(b*c*x)) (1/x+b*c*y)) at he
    have hR : x+c*x^2*(x*z-d*y) = thirdOutput n x y z := by
      change _ = x*(1+c*x*(x*z-d*y))
      ring
    change (outputs n x y z = (p,q) ∧ thirdOutput n x y z = r) ↔
      first n (r^(n+1)) γ (1/(b*c*x)) (1/x+b*c*y) = p ∧
      second n (r^(n+1)) γ (1/(b*c*x)) (1/x+b*c*y) = q ∧ x+c*x^2*(x*z-d*y)=r
    rw [hR,he]
    by_cases h : thirdOutput n x y z = r
    · simp [h]
    · simp [h]
  refine (e.subtypeEquiv H).trans (Equiv.trans ?_ (chartFibreEquiv n (r^(n+1)) γ p q
    (one_div_ne_zero (pow_ne_zero _ hc)) hb))
  exact
    { toFun := fun s => ⟨(s.val.1.val,s.val.2.1),s.val.1.property,s.property.1,s.property.2.1⟩
      invFun := fun t => ⟨(⟨t.val.1,t.property.1⟩,t.val.2,r),t.property.2.1,t.property.2.2,rfl⟩
      left_inv := by rintro ⟨⟨u,v,w⟩,h⟩; obtain ⟨_,_,rfl⟩ := h; rfl
      right_inv := fun _ => rfl }

theorem target_degree (n : ℕ) (p q r : K) (hr : r ≠ 0) :
    (targetPolynomial n p q r).natDegree = n+3 := by
  let γ : K := 1/((n:K)+1)^2
  let low : K[X] := -X^2-C (q/γ)*X+C (((n:K)+2)*p/γ)
  have hlow : low.natDegree ≤ 2 := by dsimp [low]; compute_degree
  have e : targetPolynomial n p q r = C (r^(n+1))*X^(n+3)+low := by
    dsimp [targetPolynomial,inversePolynomial,γ,low]; ring
  rw [e,natDegree_add_eq_left_of_natDegree_lt,natDegree_C_mul_X_pow _ _ (pow_ne_zero _ hr)]
  rw [natDegree_C_mul_X_pow _ _ (pow_ne_zero _ hr)]
  omega

/-- Every separable nonzero-r fibre has exactly d=n+3 points. -/
theorem count_smooth [IsAlgClosed K] (n : ℕ) (p q r : K) (hr : r ≠ 0)
    (hs : (targetPolynomial n p q r).Separable) :
    Nat.card {s : ChartInput K // sourceFibre n p q r s} = n+3 := by
  classical
  let H := targetPolynomial n p q r
  have hd : H.natDegree = n+3 := target_degree n p q r hr
  have hn : H ≠ 0 := by intro he; simp [he] at hd
  have hsub (v : K) : (H.IsRoot v ∧ ¬ H.derivative.IsRoot v) ↔ v ∈ H.rootSet K := by
    rw [Polynomial.mem_rootSet_of_ne hn]
    change (_ ∧ _) ↔ _
    constructor
    · rintro ⟨hv,_⟩; simpa using hv
    · intro hv
      exact ⟨by simpa using hv, by simpa using hs.aeval_derivative_ne_zero hv⟩
  have e := (sourceFibreEquiv n p q r).trans (Equiv.subtypeEquivRight hsub)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Polynomial.card_rootSet_eq_natDegree hs
    (IsAlgClosed.splits_domain _), hd]

abbrev FullFibre (n : ℕ) (p q r : K) :=
  {s : K × K × K // outputs n s.1 s.2.1 s.2.2 = (p,q) ∧ thirdOutput n s.1 s.2.1 s.2.2 = r}

/-- Every fibre consists of its simple inverse roots and precisely one
extra point if r=0. PLift (r=0) is a singleton exactly on that plane. -/
noncomputable def fullFibreEquiv (n : ℕ) (p q r : K) :
    FullFibre n p q r ≃
    {v : K // (targetPolynomial n p q r).IsRoot v ∧ ¬ (targetPolynomial n p q r).derivative.IsRoot v}
      ⊕ PLift (r=0) := by
  classical
  let c := (outputs n 0 (1:K) 0).1
  have hplane : outputs n 0 (-q) (p-c*(-q)^2) = (p,q) := by rw [outputs_zero]; simp [c]
  refine Equiv.trans ?_ (Equiv.sumCongr (sourceFibreEquiv n p q r) (Equiv.refl _))
  exact
    { toFun := fun s => if hx : s.val.1=0 then
          Sum.inr ⟨by simpa [← s.property.2,hx,thirdOutput]⟩
        else Sum.inl ⟨(⟨s.val.1,hx⟩,s.val.2),s.property⟩
      invFun := fun w => match w with
        | Sum.inl s => ⟨(s.val.1.val,s.val.2),s.property⟩
        | Sum.inr h => ⟨(0,-q,p-c*(-q)^2),hplane,by simp [thirdOutput,h.down]⟩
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

end IntegerFibre
