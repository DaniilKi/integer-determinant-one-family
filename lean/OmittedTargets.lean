/-
OmittedTargets.lean  (hardening unit integer-family-05, 6 December 2026)

Paper 05, Theorem 2 (4), second and third sentences, for EVERY r ≠ 0 and as an "if and only if":
over an algebraically closed field of characteristic zero,
  d = 3:  (p, q, r), r ≠ 0, has no preimage  ↔  p = -1/(54 r^2) and q = -1/(3 r);
  d = 4:  (p, q, r), r ≠ 0, has no preimage  ↔  p = 1/(48 r^2) and q = 0.
The published Lean has only the two targets with r = 1 (`cubic_hole`, `quartic_hole`), and only "omitted".

Trust boundary: `IntegerFamily.value n` is the evaluation of the three integer polynomials of the published
project (k = c = d - 2, d = n + 3); the statements below are about the actual polynomial map.
Imports the module `IntegerFamily` as built in the shared project (sources byte-identical to the repository).
-/
import IntegerFamily

namespace OmittedTargets

open IntegerFibre Polynomial

variable {K : Type*} [Field K] [CharZero K]

/-- A simple root of the inverse polynomial gives a preimage. -/
private theorem preimage_of_simple (n : ℕ) (p q r v : K)
    (h0 : (targetPolynomial n p q r).IsRoot v)
    (h1 : ¬ (targetPolynomial n p q r).derivative.IsRoot v) :
    ∃ s : K × K × K, IntegerFamily.value n s = (p,q,r) :=
  ⟨_, ((IntegerFamily.fibreEquiv n p q r).symm (Sum.inl ⟨v,h0,h1⟩)).property⟩

/-- For r ≠ 0 a preimage gives a simple root of the inverse polynomial. -/
private theorem simple_of_preimage (n : ℕ) (p q r : K) (hr : r ≠ 0) (s : K × K × K)
    (hs : IntegerFamily.value n s = (p,q,r)) :
    ∃ v : K, (targetPolynomial n p q r).IsRoot v ∧ ¬ (targetPolynomial n p q r).derivative.IsRoot v := by
  rcases (IntegerFamily.fibreEquiv n p q r) ⟨s,hs⟩ with v | h
  · exact ⟨v.val, v.property⟩
  · exact absurd h.down hr

private theorem exists_root_target [IsAlgClosed K] (n : ℕ) (p q r : K) (hr : r ≠ 0) :
    ∃ t : K, (targetPolynomial n p q r).IsRoot t := by
  apply IsAlgClosed.exists_root
  intro h
  have h3 := target_degree n p q r hr
  have h0 : (targetPolynomial n p q r).natDegree = 0 :=
    natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h)
  omega

private theorem cubic_vals (p q r v : K) :
    (targetPolynomial 0 p q r).eval v = r*v^3 - v^2 - q*v + 2*p ∧
    (targetPolynomial 0 p q r).derivative.eval v = 3*r*v^2 - 2*v - q := by
  constructor
  · simp [targetPolynomial, inversePolynomial] <;> ring
  · simp [targetPolynomial, inversePolynomial, derivative_add, derivative_sub, derivative_mul,
      derivative_pow] <;> ring

private theorem quartic_vals (p q r v : K) :
    (targetPolynomial 1 p q r).eval v = r^2*v^4 - v^2 - 4*q*v + 12*p ∧
    (targetPolynomial 1 p q r).derivative.eval v = 4*r^2*v^3 - 2*v - 4*q := by
  constructor
  · simp [targetPolynomial, inversePolynomial] <;> ring
  · simp [targetPolynomial, inversePolynomial, derivative_add, derivative_sub, derivative_mul,
      derivative_pow] <;> ring

/-- Degree three: the omitted targets with r ≠ 0 are exactly (-1/(54 r^2), -1/(3 r), r). -/
theorem cubic_omitted_iff [IsAlgClosed K] (p q r : K) (hr : r ≠ 0) :
    (∀ s : K × K × K, IntegerFamily.value 0 s ≠ (p,q,r)) ↔
      (p = -1/(54*r^2) ∧ q = -1/(3*r)) := by
  constructor
  · intro hno
    have nosimple (v : K) (h0 : (targetPolynomial 0 p q r).IsRoot v) :
        (targetPolynomial 0 p q r).derivative.eval v = 0 := by
      by_contra h1
      obtain ⟨s,hs⟩ := preimage_of_simple 0 p q r v h0 h1
      exact hno s hs
    obtain ⟨t,ht⟩ := exists_root_target 0 p q r hr
    have e1 : r*t^3 - t^2 - q*t + 2*p = 0 := by
      rw [← (cubic_vals p q r t).1]; exact ht
    have e2 : 3*r*t^2 - 2*t - q = 0 := by
      rw [← (cubic_vals p q r t).2]; exact nosimple t ht
    have hv : r*((1-2*r*t)/r) + 2*r*t - 1 = 0 := by
      field_simp <;> ring
    have hroot : (targetPolynomial 0 p q r).IsRoot ((1-2*r*t)/r) := by
      change (targetPolynomial 0 p q r).eval ((1-2*r*t)/r) = 0
      rw [(cubic_vals p q r _).1]
      linear_combination ((1-2*r*t)/r-t)^2 * hv + e1 + ((1-2*r*t)/r-t)*e2
    have e3 : 3*r*((1-2*r*t)/r)^2 - 2*((1-2*r*t)/r) - q = 0 := by
      rw [← (cubic_vals p q r _).2]; exact nosimple _ hroot
    have h4 : r*((1-2*r*t)/r-t)^2 = 0 := by
      linear_combination e3 - e2 - 2*((1-2*r*t)/r-t)*hv
    have h5 : (1-2*r*t)/r - t = 0 :=
      eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h4).resolve_left hr)
    have h6 : 3*r*t = 1 := by
      have h5' : (1-2*r*t)/r = t := sub_eq_zero.mp h5
      rw [h5'] at hv
      linear_combination hv
    have ht' : t = 1/(3*r) :=
      eq_div_of_mul_eq (mul_ne_zero (by norm_num) hr) (by linear_combination h6)
    have hq : q = -t := by linear_combination t*h6 - e2
    have hp : p = -(r*t^3)/2 := by linear_combination e1/2 + t/2*hq
    constructor
    · rw [hp, ht']
      field_simp <;> ring
    · rw [hq, ht']
      ring
  · rintro ⟨hp,hq⟩ s hs
    obtain ⟨v,h0,h1⟩ := simple_of_preimage 0 p q r hr s hs
    have e1 : r*v^3 - v^2 - q*v + 2*p = 0 := by
      rw [← (cubic_vals p q r v).1]; exact h0
    have hρ : 3*r*(1/(3*r)) = 1 := by field_simp
    have hq' : q = -(1/(3*r)) := by rw [hq]; ring
    have hp' : p = -(1/(3*r))^2/6 := by rw [hp]; ring
    rw [hq', hp'] at e1
    have hz : r*(v-1/(3*r))^3 = 0 := by
      linear_combination e1 - (v^2 - 1/(3*r)*v + (1/(3*r))^2/3)*hρ
    have hv : v = 1/(3*r) :=
      sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hz).resolve_left hr))
    apply h1
    change (targetPolynomial 0 p q r).derivative.eval v = 0
    rw [(cubic_vals p q r v).2, hv, hq']
    linear_combination (1/(3*r))*hρ

/-- Degree four: the omitted targets with r ≠ 0 are exactly (1/(48 r^2), 0, r). -/
theorem quartic_omitted_iff [IsAlgClosed K] (p q r : K) (hr : r ≠ 0) :
    (∀ s : K × K × K, IntegerFamily.value 1 s ≠ (p,q,r)) ↔
      (p = 1/(48*r^2) ∧ q = 0) := by
  have hr2 : r^2 ≠ 0 := pow_ne_zero 2 hr
  constructor
  · intro hno
    have nosimple (v : K) (h0 : (targetPolynomial 1 p q r).IsRoot v) :
        (targetPolynomial 1 p q r).derivative.eval v = 0 := by
      by_contra h1
      obtain ⟨s,hs⟩ := preimage_of_simple 1 p q r v h0 h1
      exact hno s hs
    obtain ⟨t,ht⟩ := exists_root_target 1 p q r hr
    have e1 : r^2*t^4 - t^2 - 4*q*t + 12*p = 0 := by
      rw [← (quartic_vals p q r t).1]; exact ht
    have e2 : 4*r^2*t^3 - 2*t - 4*q = 0 := by
      rw [← (quartic_vals p q r t).2]; exact nosimple t ht
    obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq ((1-2*r^2*t^2)/r^2) (show 0 < 2 by norm_num)
    have hw' : r^2*w^2 = 1-2*r^2*t^2 := by
      rw [hw]
      field_simp
    -- the two roots -t + w and -t - w of the residual quadratic
    have hg1 : r^2*(-t+w)^2 + 2*r^2*t*(-t+w) + 3*r^2*t^2 - 1 = 0 := by linear_combination hw'
    have hg2 : r^2*(-t-w)^2 + 2*r^2*t*(-t-w) + 3*r^2*t^2 - 1 = 0 := by linear_combination hw'
    have root1 : (targetPolynomial 1 p q r).IsRoot (-t+w) := by
      change (targetPolynomial 1 p q r).eval (-t+w) = 0
      rw [(quartic_vals p q r _).1]
      linear_combination ((-t+w)-t)^2 * hg1 + e1 + ((-t+w)-t)*e2
    have root2 : (targetPolynomial 1 p q r).IsRoot (-t-w) := by
      change (targetPolynomial 1 p q r).eval (-t-w) = 0
      rw [(quartic_vals p q r _).1]
      linear_combination ((-t-w)-t)^2 * hg2 + e1 + ((-t-w)-t)*e2
    have e3 : 4*r^2*(-t+w)^3 - 2*(-t+w) - 4*q = 0 := by
      rw [← (quartic_vals p q r _).2]; exact nosimple _ root1
    have e4 : 4*r^2*(-t-w)^3 - 2*(-t-w) - 4*q = 0 := by
      rw [← (quartic_vals p q r _).2]; exact nosimple _ root2
    have h7 : 2*r^2*w*(w-2*t)^2 = 0 := by
      linear_combination e3 - e2 - 2*((-t+w)-t)*hg1
    have h8 : 2*r^2*w*(w+2*t)^2 = 0 := by
      linear_combination -e4 + e2 + 2*((-t-w)-t)*hg2
    have hA : w = 0 := by
      by_contra hw0
      have hne : 2*r^2*w ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hr2) hw0
      have a1 : w - 2*t = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h7).resolve_left hne)
      have a2 : w + 2*t = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h8).resolve_left hne)
      apply hw0
      linear_combination (a1 + a2)/2
    have h9 : 2*r^2*t^2 = 1 := by
      rw [hA] at hw'
      linear_combination hw'
    have hq : q = 0 := by linear_combination (t*h9)/2 - e2/4
    have hp48 : 48*r^2*p = 1 := by
      linear_combination 4*r^2*e1 - (2*r^2*t^2-1)*h9 + 16*r^2*t*hq
    exact ⟨eq_div_of_mul_eq (mul_ne_zero (by norm_num) hr2) (by linear_combination hp48), hq⟩
  · rintro ⟨hp,hq⟩ s hs
    obtain ⟨v,h0,h1⟩ := simple_of_preimage 1 p q r hr s hs
    have e1 : r^2*v^4 - v^2 - 4*q*v + 12*p = 0 := by
      rw [← (quartic_vals p q r v).1]; exact h0
    have hβ : 2*r^2*(1/(2*r^2)) = 1 := by field_simp
    have hp' : p = (1/(2*r^2))/24 := by rw [hp]; ring
    rw [hq, hp'] at e1
    have hz : r^2*(v^2-1/(2*r^2))^2 = 0 := by
      linear_combination e1 - (v^2 - (1/(2*r^2))/2)*hβ
    have hv2 : v^2 - 1/(2*r^2) = 0 :=
      eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hz).resolve_left hr2)
    apply h1
    change (targetPolynomial 1 p q r).derivative.eval v = 0
    rw [(quartic_vals p q r v).2, hq]
    linear_combination 4*r^2*v*hv2 + 2*v*hβ

end OmittedTargets

#print axioms OmittedTargets.cubic_omitted_iff
#print axioms OmittedTargets.quartic_omitted_iff
