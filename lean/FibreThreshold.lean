import IntegerFibre
import FibreMultiplicity
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.ComputeDegree

namespace IntegerFibre

open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- Every target with nonzero leading parameter in degree at least five
has a chart preimage. Repeated roots of the inverse equation are allowed. -/
theorem nonempty_chart_fibre (n : ℕ) (hn : 2 ≤ n) (a γ p q : K)
    (ha : a ≠ 0) (hγ : γ ≠ 0) :
    ∃ u v : K, u ≠ 0 ∧ first n a γ u v = p ∧ second n a γ u v = q := by
  let l := q/γ
  let w := ((n : K)+2)*p/γ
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
    have hh := congrArg (fun f : K[X] => f.coeff 2) (he.symm.trans h)
    rw [← map_neg] at hh
    simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,
      coeff_zero] at hh
    norm_num at hh
    apply (by exact_mod_cast Nat.succ_ne_zero n : (n : K)+1 ≠ 0)
    linear_combination -hh
  obtain ⟨v,hr,hv⟩ := FibreMultiplicity.exists_simple H _ _
    (IsAlgClosed.splits H).natDegree_eq_card_roots.symm hne
    (show 2*E.natDegree < H.natDegree by omega)
  have hb : (n : K)+2 ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  obtain ⟨⟨u,t⟩,hu,hp,hq⟩ :=
    (chartFibreEquiv n a γ p q hγ hb).symm ⟨v,hr,hv⟩
  exact ⟨u,t,hu,hp,hq⟩

end IntegerFibre
