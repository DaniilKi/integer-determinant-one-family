import IntegerFamily
import IntegerTangentGeometry

open Polynomial IntegerFibre

namespace IntegerTangent

variable {K : Type*} [Field K] [CharZero K]

/-- Slope and negative intercept in the normalized target plane. -/
noncomputable def normalizedTarget (n : ℕ) (p q r : K) : K × K :=
  let γ : K := 1/((n:K)+1)^2
  (r*(q/γ),r^2*(((n:K)+2)*p/γ))

omit [CharZero K] in
private theorem scaled_values (n : ℕ) (p q r v : K) :
    (linePolynomial n (normalizedTarget n p q r)).eval (r*v) =
      r^2*(targetPolynomial n p q r).eval v ∧
    (linePolynomial n (normalizedTarget n p q r)).derivative.eval (r*v) =
      r*(targetPolynomial n p q r).derivative.eval v := by
  simp [normalizedTarget,targetPolynomial,inversePolynomial,linePolynomial,
    derivative_add,derivative_sub,derivative_mul,derivative_pow,mul_pow]
  simp only [pow_succ]
  constructor <;> ring

/-- On r≠0 the fibre of the three evaluated integer polynomials is in
bijection with the actual transverse roots in the normalized graph. -/
noncomputable def physicalEquiv [DecidableEq K] (n : ℕ) (p q r : K) (hr : r ≠ 0) :
    {s : K × K × K // IntegerFamily.value n s = (p,q,r)} ≃
      ↥(transverseRoots n (normalizedTarget n p q r)) := by
  let b := normalizedTarget n p q r
  let P := linePolynomial n b
  have hn : P ≠ 0 := by
    intro h
    have he := congrArg (fun f : K[X] => f.derivative.derivative.eval 0) h
    simp [P,linePolynomial,derivative_add,derivative_sub,derivative_pow,derivative_mul] at he
  letI : IsEmpty (PLift (r=0)) := ⟨fun h => hr h.down⟩
  refine ((IntegerFamily.fibreEquiv n p q r).trans (Equiv.sumEmpty _ _)).trans ?_
  have test (v : K) : (r*v ∈ transverseRoots n b) ↔
      (targetPolynomial n p q r).IsRoot v ∧ ¬(targetPolynomial n p q r).derivative.IsRoot v := by
    obtain ⟨h,hd⟩ := scaled_values n p q r v
    simp only [transverseRoots,Finset.mem_filter,Multiset.mem_toFinset]
    change (r*v ∈ P.roots ∧ ¬ contact n (r*v) = b) ↔ _
    rw [mem_roots hn, ← tangent_iff n b (r*v)]
    change (P.eval (r*v) = 0 ∧ ¬(P.eval (r*v) = 0 ∧ P.derivative.eval (r*v) = 0)) ↔ _
    change P.eval (r*v) = _ at h
    change P.derivative.eval (r*v) = _ at hd
    rw [h,hd]
    simp [IsRoot,hr]
    tauto
  exact
    { toFun := fun v => ⟨r*v.val,(test _).mpr v.property⟩
      invFun := fun w => ⟨w.val/r,(test _).mp (by rw [mul_comm r,div_mul_cancel₀ _ hr]; exact w.property)⟩
      left_inv := fun v => Subtype.ext (by simp [hr])
      right_inv := fun w => Subtype.ext (by change r*(w.val/r) = _; rw [mul_comm r,div_mul_cancel₀ _ hr]) }

/-- At every fixed nonzero r, every normalized line corresponds to exactly
one physical target (p,q). -/
noncomputable def targetEquiv (n : ℕ) (r : K) (hr : r ≠ 0) : (K × K) ≃ (K × K) where
  toFun a := normalizedTarget n a.1 a.2 r
  invFun b := (b.2 / (((n:K)+1)^2*r^2*((n:K)+2)), b.1 / (((n:K)+1)^2*r))
  left_inv := by
    rintro ⟨p,q⟩
    have h₁ : (n:K)+1 ≠ 0 := by exact_mod_cast (by omega : n+1 ≠ 0)
    have h₂ : (n:K)+2 ≠ 0 := by exact_mod_cast (by omega : n+2 ≠ 0)
    apply Prod.ext <;> simp [normalizedTarget] <;> field_simp
  right_inv := by
    rintro ⟨L,M⟩
    have h₁ : (n:K)+1 ≠ 0 := by exact_mod_cast (by omega : n+1 ≠ 0)
    have h₂ : (n:K)+2 ≠ 0 := by exact_mod_cast (by omega : n+2 ≠ 0)
    apply Prod.ext <;> simp [normalizedTarget] <;> field_simp

/-- The full open-chart fibre cardinality for the original three polynomials. -/
theorem physical_card [IsAlgClosed K] [DecidableEq K] (n : ℕ) (p q r : K) (hr : r ≠ 0) :
    let b := normalizedTarget n p q r
    Nat.card {s : K × K × K // IntegerFamily.value n s = (p,q,r)} =
      if b ∈ tripleTargets n then n else if b ∈ bitangentTargets n then n+3-4
      else if (tangentRoots n b).Nonempty then n+1 else n+3 := by
  intro b
  rw [Nat.card_congr (physicalEquiv n p q r hr),Nat.card_eq_fintype_card,Fintype.card_coe]
  change (transverseRoots n b).card = _
  split_ifs with ht hb ho
  · exact transverse_at_triple n b ht
  · have := transverse_at_bitangent n b hb
    omega
  · have h := transverse_at_other n b ht hb
    simp only [ho,ite_true] at h
    omega
  · simpa [ho] using transverse_at_other n b ht hb

noncomputable def boundaryDiscriminant (n : ℕ) (p q : K) : K :=
  let γ : K := 1/((n:K)+1)^2
  (q/γ)^2+4*(((n:K)+2)*p/γ)

/-- On r=0 the exceptional plane contributes one point. The remaining points
are the nonzero square roots of the quadratic discriminant. -/
theorem boundary_card [IsAlgClosed K] [DecidableEq K] (n : ℕ) (p q : K) :
    Nat.card {s : K × K × K // IntegerFamily.value n s = (p,q,0)} =
      if boundaryDiscriminant n p q = 0 then 1 else 3 := by
  classical
  let γ : K := 1/((n:K)+1)^2
  let l := q/γ
  let u := ((n:K)+2)*p/γ
  let Δ := boundaryDiscriminant n p q
  let S := (nthRoots 2 Δ).toFinset.erase 0
  let P := targetPolynomial n p q 0
  have member (z : K) : z ∈ S ↔ z ≠ 0 ∧ z^2 = Δ := by
    simp [S,mem_nthRoots (by decide : 0 < 2)]
  have vals (v : K) : P.eval v = -v^2-l*v+u ∧ P.derivative.eval v = -(2*v+l) := by
    simp [P,targetPolynomial,inversePolynomial,γ,l,u,derivative_add,derivative_sub,derivative_mul,
      derivative_pow]
    ring
  have test (v : K) : 2*v+l ∈ S ↔ P.IsRoot v ∧ ¬ P.derivative.IsRoot v := by
    rw [member]
    simp only [IsRoot,(vals v).1,(vals v).2,neg_eq_zero]
    change (_ ∧ _ = l^2+4*u) ↔ _
    constructor
    · rintro ⟨hn,h⟩
      exact ⟨by linear_combination -h/4,hn⟩
    · rintro ⟨h,hn⟩
      exact ⟨hn,by linear_combination -4*h⟩
  let e : {v : K // P.IsRoot v ∧ ¬ P.derivative.IsRoot v} ≃ ↥S :=
    { toFun := fun v => ⟨2*v.val+l,(test _).mpr v.property⟩
      invFun := fun z => ⟨(z.val-l)/2,(test _).mp (by
        rw [show 2*((z.val-l)/2)+l = z.val by ring]; exact z.property)⟩
      left_inv := fun v => Subtype.ext (by change (2*v.val+l-l)/2 = _; ring)
      right_inv := fun z => Subtype.ext (by change 2*((z.val-l)/2)+l = _; ring) }
  let : Unique (PLift ((0:K)=0)) := ⟨⟨⟨rfl⟩⟩,fun _ => Subsingleton.elim _ _⟩
  have he := (IntegerFamily.fibreEquiv n p q 0).trans (Equiv.sumCongr e (Equiv.ofUnique _ Unit))
  rw [Nat.card_congr he,Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_coe,Fintype.card_unit]
  by_cases hd : Δ = 0
  · have empty : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun z hz => by
      obtain ⟨hn,h⟩ := (member z).mp hz
      exact pow_ne_zero 2 hn (h.trans hd))
    simp [empty,show boundaryDiscriminant n p q = 0 from hd]
  · have hn : 0 ∉ (nthRoots 2 Δ).toFinset := by simp [mem_nthRoots (by decide : 0 < 2),Ne.symm hd]
    have sep := separable_X_pow_sub_C (n := 2) Δ (by norm_num) hd
    have hS : S.card = 2 := by
      rw [show S = (nthRoots 2 Δ).toFinset from Finset.erase_eq_of_notMem hn,nthRoots,
        Multiset.toFinset_card_of_nodup (nodup_roots sep),IsAlgClosed.card_roots_eq_natDegree,natDegree_X_pow_sub_C]
    simp [hS,show boundaryDiscriminant n p q ≠ 0 from hd]

end IntegerTangent
