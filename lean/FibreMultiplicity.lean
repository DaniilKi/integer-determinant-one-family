import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith

namespace FibreMultiplicity

open Polynomial

variable {K : Type*} [Field K] [CharZero K]

/-- A split polynomial of degree greater than twice the degree of a
nonzero combination of itself and its derivative must have a simple root.
This is the multiplicity bound behind the degree-five threshold. -/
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
    · have hm : 1 < p.rootMultiplicity t := by
        apply (one_lt_rootMultiplicity_iff_isRoot_iterate_derivative hp).2
        intro i hi
        rcases (show i=0 ∨ i=1 by omega) with rfl | rfl
        · exact hr
        · simpa using hall t hr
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

end FibreMultiplicity
