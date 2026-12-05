import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

namespace IntegerFibre

noncomputable section

open Polynomial

variable {K : Type*} [Field K]

/-- With d=n+3, these scalar parameters are b=d-1 and d. -/
private abbrev b (n : ℕ) : K := (n : K) + 2
private abbrev d (n : ℕ) : K := (n : K) + 3

def inversePolynomial (n : ℕ) (a l w : K) : K[X] :=
  C a * X ^ (n+3) - X^2 - C l * X + C w

/-- A linear combination of the inverse polynomial and its derivative is quadratic. -/
theorem quadratic_remainder (n : ℕ) (a l w : K) :
    C (d n) * inversePolynomial n a l w -
      X * derivative (inversePolynomial n a l w) =
    -C ((n : K)+1) * X^2 - C (b n * l) * X + C (d n * w) := by
  simp [inversePolynomial, d, b, C_ofNat]
  simp only [pow_succ]
  ring

def first (n : ℕ) (a γ u v : K) : K :=
  -u*v - γ / b n * v^2 + γ*a*v^(n+3)

def second (n : ℕ) (a γ u v : K) : K :=
  -b n*u - 2*γ*v + d n*γ*a*v^(n+2)

/-- On the chart over a fixed third output, the first two outputs equal the
target precisely when v is a root and the scaled derivative recovers u. -/
theorem chart_equations (n : ℕ) (a γ u v p q : K)
    (hγ : γ ≠ 0) (hb : b n ≠ (0 : K)) :
    (first n a γ u v = p ∧ second n a γ u v = q) ↔
    ((inversePolynomial n a (q/γ) (b n*p/γ)).eval v = 0 ∧
      (derivative (inversePolynomial n a (q/γ) (b n*p/γ))).eval v = b n*u/γ) := by
  have h₁ : γ * (inversePolynomial n a (q/γ) (b n*p/γ)).eval v =
      b n*(p-first n a γ u v) - v*(q-second n a γ u v) := by
    simp [inversePolynomial, first, second, pow_succ, b, d] at *
    field_simp
    <;> ring
  have h₂ : γ * (derivative (inversePolynomial n a (q/γ) (b n*p/γ))).eval v =
      second n a γ u v - q + b n*u := by
    simp [inversePolynomial, second, b, d]
    simp only [pow_succ]
    field_simp
    <;> ring
  constructor
  · rintro ⟨rfl,rfl⟩
    constructor
    · simpa [hγ] using h₁
    · apply (eq_div_iff hγ).2
      simpa [mul_comm] using h₂
  · rintro ⟨hroot, hder⟩
    rw [hroot, mul_zero] at h₁
    rw [hder] at h₂
    field_simp [hγ] at h₂
    have hq : second n a γ u v = q := by linear_combination -h₂
    rw [hq, sub_self, mul_zero, sub_zero] at h₁
    exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp h₁.symm).resolve_left hb)).symm, hq⟩

/-- The source chart X ≠ 0 and the intermediate chart U ≠ 0 are isomorphic.
The third coordinate is the polynomial output R, with no restriction on it. -/
def sourceChart (m k d : K) (hm : m ≠ 0) (hk : k ≠ 0) :
    ({x : K // x ≠ 0} × K × K) ≃ ({u : K // u ≠ 0} × K × K) where
  toFun pt :=
    let x := pt.1.val
    let y := pt.2.1
    let z := pt.2.2
    (⟨1/(m*x), by exact one_div_ne_zero (mul_ne_zero hm pt.1.property)⟩,
      1/x + m*y, x+k*x^2*(x*z-d*y))
  invFun pt :=
    let u := pt.1.val
    let v := pt.2.1
    let r := pt.2.2
    let x := 1/(m*u)
    let y := (v-1/x)/m
    (⟨x, by exact one_div_ne_zero (mul_ne_zero hm pt.1.property)⟩, y,
      (r-x+d*k*x^2*y)/(k*x^3))
  left_inv := by
    rintro ⟨⟨x,hx⟩,y,z⟩
    ext <;> dsimp <;> field_simp [hm,hk,hx] <;> ring
  right_inv := by
    rintro ⟨⟨u,hu⟩,v,r⟩
    ext <;> dsimp <;> field_simp [hm,hk,hu] <;> ring

/-- At any fixed third output, the nonzero-source part of the fibre is in
bijection with exactly the simple roots, including over the discriminant. -/
def chartFibreEquiv (n : ℕ) (a γ p q : K) (hγ : γ ≠ 0) (hb : b n ≠ (0 : K)) :
    {uv : K × K // uv.1 ≠ 0 ∧ first n a γ uv.1 uv.2 = p ∧ second n a γ uv.1 uv.2 = q} ≃
    {v : K // (inversePolynomial n a (q/γ) (b n*p/γ)).eval v = 0 ∧
      (derivative (inversePolynomial n a (q/γ) (b n*p/γ))).eval v ≠ 0} where
  toFun uv := ⟨uv.val.2, by
    obtain ⟨hr,hd⟩ := (chart_equations _ _ _ _ _ _ _ hγ hb).mp uv.property.2
    exact ⟨hr,hd ▸ div_ne_zero (mul_ne_zero hb uv.property.1) hγ⟩⟩
  invFun v := by
    let h := inversePolynomial n a (q/γ) (b n*p/γ)
    let u := γ * h.derivative.eval v.val / b n
    have hu : u ≠ 0 := div_ne_zero (mul_ne_zero hγ v.property.2) hb
    refine ⟨(u,v.val),hu,(chart_equations _ _ _ _ _ _ _ hγ hb).mpr ⟨v.property.1,?_⟩⟩
    change h.derivative.eval v.val = b n * (γ * h.derivative.eval v.val / b n) / γ
    field_simp
  left_inv uv := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    obtain ⟨_,hd⟩ := (chart_equations _ _ _ _ _ _ _ hγ hb).mp uv.property.2
    change γ * (derivative (inversePolynomial n a (q/γ) (b n*p/γ))).eval uv.val.2 / b n = uv.val.1
    rw [hd]
    field_simp
  right_inv _ := rfl

end

end IntegerFibre
