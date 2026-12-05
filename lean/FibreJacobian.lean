import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Rat.Cast.Order

namespace FibreJacobian

open MvPolynomial

variable {K : Type*} [Field K] [CharZero K]

/-- The target-chart Jacobian at fixed R, computed using the actual
partial derivations of the bivariate polynomial ring in U and V. -/
theorem target (n : ℕ) (γ a : K) :
    let U : MvPolynomial (Fin 2) K := X 0
    let V : MvPolynomial (Fin 2) K := X 1
    let b : K := n+2
    let P := -U*V - C (γ/b)*V^2 + C (γ*a)*V^(n+3)
    let Q := -C b*U - C (2*γ)*V + C (((n : K)+3)*γ*a)*V^(n+2)
    pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q = -C b*U := by
  dsimp only
  simp only [map_sub, map_add, map_neg, pderiv_mul, pderiv_pow, pderiv_X,
    pderiv_C, zero_mul, mul_zero, mul_one, one_mul, zero_add, add_zero]
  norm_num
  have h : (n : K)+2 ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  have hc : C (γ/((n:K)+2)) * C ((n:K)+2) = (C γ : MvPolynomial (Fin 2) K) := by
    rw [← map_mul, div_mul_cancel₀ _ h]
  simp only [map_add, map_ofNat, map_natCast] at hc ⊢
  simp only [map_mul, pow_succ]
  linear_combination -2*(X (1 : Fin 2))*hc

/-- The determinant of the source chart, multiplied by the determinant
of the target chart, equals +1 on X ≠ 0 for m=bk. -/
theorem determinant_product (b k x : K) (hb : b ≠ 0) (hk : k ≠ 0) (hx : x ≠ 0) :
    (-1/(b*k*x^2) * (b*k) * (k*x^3)) * (-b*(1/(b*k*x))) = 1 := by
  field_simp
  <;> ring

end FibreJacobian
