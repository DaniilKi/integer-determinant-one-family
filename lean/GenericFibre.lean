import FibreCount
import Mathlib.RingTheory.Polynomial.Resultant.Basic

namespace IntegerFibre

open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

private theorem smooth_translate (h : K[X]) (hd : h.derivative ≠ 0) :
    ∃ w : K, (h+C w).Separable := by
  classical
  let bad := h.derivative.roots.toFinset.image (fun v => -h.eval v)
  obtain ⟨w,hw⟩ := bad.exists_notMem
  refine ⟨w,(isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).2 ?_⟩
  intro v
  by_cases hr : h.derivative.eval v = 0
  · left
    change (h+C w).eval v ≠ 0
    rw [eval_add,eval_C]
    intro he
    apply hw
    apply Finset.mem_image.mpr
    exact ⟨v,by simpa using ((mem_roots hd).2 hr),by linear_combination -he⟩
  · right
    simpa using hr

private abbrev Parameters (K : Type*) [CommSemiring K] := MvPolynomial (Fin 3) K

private noncomputable def universal (n : ℕ) : (Parameters K)[X] :=
  let x : Fin 3 → Parameters K := MvPolynomial.X
  let c : Parameters K := n+1
  C (x 2 ^ (n+1)) * X^(n+3) - X^2 - C (x 1*c^2)*X + C (((n:Parameters K)+2)*x 0*c^2)

/-- This explicit polynomial defines the principal open set of ordinary
degree-d fibres. The factor at coordinate 2 excludes the plane r=0. -/
noncomputable def openPolynomial (n : ℕ) : Parameters K :=
  let H := universal (K:=K) n
  MvPolynomial.X 2 * resultant H H.derivative (n+3) (n+2)

private theorem specialize (n : ℕ) (v : Fin 3 → K) :
    (universal n).map (MvPolynomial.eval v) = targetPolynomial n (v 0) (v 1) (v 2) := by
  simp [universal,targetPolynomial,inversePolynomial,div_eq_mul_inv,mul_assoc]

theorem mem_degree_open (n : ℕ) (v : Fin 3 → K) :
    MvPolynomial.eval v (openPolynomial n) ≠ 0 ↔
      v 2 ≠ 0 ∧ (targetPolynomial n (v 0) (v 1) (v 2)).Separable := by
  let H := targetPolynomial n (v 0) (v 1) (v 2)
  have he : MvPolynomial.eval v (openPolynomial n) =
      v 2 * resultant H H.derivative (n+3) (n+2) := by
    unfold openPolynomial
    rw [map_mul,MvPolynomial.eval_X, ← resultant_map_map, ← derivative_map,specialize]
  rw [he,mul_ne_zero_iff]
  by_cases hr : v 2=0
  · simp [hr]
  have hd : H.natDegree=n+3 := target_degree _ _ _ _ hr
  have hder : H.derivative.natDegree=n+2 := by rw [natDegree_derivative,hd]; omega
  have hn : H ≠ 0 := by intro h; simp [h] at hd
  rw [← hd,← hder]
  have h0 : resultant H H.derivative H.natDegree H.derivative.natDegree = 0 ↔
      ¬ H.Separable := by
    simpa [hn,Polynomial.separable_def] using
      (Polynomial.resultant_eq_zero_iff (f:=H) (g:=H.derivative))
  change (_ ∧ ¬ _ = 0) ↔ (_ ∧ H.Separable)
  simp only [h0,not_not]

theorem degree_open_nonempty (n : ℕ) :
    ∃ v : Fin 3 → K, MvPolynomial.eval v (openPolynomial n) ≠ 0 := by
  let H := targetPolynomial (K:=K) n 0 0 1
  have hd : H.natDegree = n+3 := target_degree (K:=K) n 0 0 1 one_ne_zero
  obtain ⟨w,hw⟩ := smooth_translate H (derivative_ne_zero.mpr (by change H.natDegree ≠ 0; omega))
  let c : K := n+1
  let b : K := n+2
  have hc : c ≠ 0 := by change (n:K)+1 ≠ 0; exact_mod_cast Nat.succ_ne_zero n
  have hb : b ≠ 0 := by change (n:K)+2 ≠ 0; exact_mod_cast (show n+2 ≠ 0 by omega)
  let p := w/(b*c^2)
  refine ⟨![p,0,1],(mem_degree_open _ _).2 ⟨one_ne_zero,?_⟩⟩
  change (targetPolynomial n p 0 1).Separable
  have he : targetPolynomial n p 0 1 = H+C w := by
    have h : b*p/(1/c^2)=w := by dsimp [p]; field_simp
    change inversePolynomial n (1^(n+1)) (0/(1/c^2)) (b*p/(1/c^2)) =
      inversePolynomial n (1^(n+1)) (0/(1/c^2)) (b*0/(1/c^2)) + C w
    rw [h]; simp [inversePolynomial]
  rwa [he]

end IntegerFibre
