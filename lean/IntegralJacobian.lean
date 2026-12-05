import IntegralExtension
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace IntegralJacobian

open MvPolynomial Matrix

/-- Determinant after differentiating both cleared numerator equations in
the intermediate variables x,t,A. This identity uses no division. -/
private theorem scaledDet {S : Type*} [CommRing S] (n : ℕ) (x t A P Q : S) :
    let b : S := n+2
    let c : S := n+1
    let d : S := n+3
    let B := b*c^2
    let C := c^2
    let Pt := b*d*A^(n+1)*t^(n+2)-c-2*t
    let Pa := b*c*A^n*t^(n+3)
    let Qt := d*b*A^(n+1)*t^(n+1)-2
    let Qa := d*c*A^n*t^(n+2)
    b*A^(n+1)*t^(n+3)-c*t-t^2 = B*x^2*P →
    d*A^(n+1)*t^(n+2)-2*t-c = C*x*Q →
    -2*B*x^2*P*Qt + C*x*Q*Pt + A*(Pt*Qa-Pa*Qt) = C := by
  dsimp only
  intro hp hq
  linear_combination (norm := (simp only [pow_succ]; ring))
    2*((n+3)*(n+2)*A^(n+1)*t^(n+1)-2)*hp -
      ((n+2)*(n+3)*A^(n+1)*t^(n+2)-(n+1)-2*t)*hq

abbrev ZPoly := MvPolynomial (Fin 3) ℤ

noncomputable def gradient (f : ZPoly) : Fin 3 → ZPoly := fun i => pderiv i f

noncomputable def jacobian (p q r : ZPoly) :=
  Matrix.det ![gradient p,gradient q,gradient r]

/-- The determinant of the actual integer polynomial map, with the
denominators cleared inside ℤ[x,y,z], including the divisor x=0. -/
theorem determinant_one (n : ℕ) :
    let x : ZPoly := X 0
    let y : ZPoly := X 1
    let z : ZPoly := X 2
    let pq := IntegralExtension.outputs n x y z
    jacobian pq.1 pq.2 (x*(1+(n+1)*x*(x*z-(n+3)*y))) = 1 := by
  let x : ZPoly := X 0
  let y : ZPoly := X 1
  let z : ZPoly := X 2
  let b : ZPoly := n+2
  let c : ZPoly := n+1
  let d : ZPoly := n+3
  let B := b*c^2
  let C := c^2
  let A := 1+c*x*(x*z-d*y)
  let t := 1+b*c*x*y
  let P := (IntegralExtension.outputs n x y z).1
  let Q := (IntegralExtension.outputs n x y z).2
  let R := x*A
  let Pt := b*d*A^(n+1)*t^(n+2)-c-2*t
  let Pa := b*c*A^n*t^(n+3)
  let Qt := d*b*A^(n+1)*t^(n+1)-2
  let Qa := d*c*A^n*t^(n+2)
  obtain ⟨hp,hq⟩ := IntegralExtension.numerators n x y z
  change b*A^(n+1)*t^(n+3)-c*t-t^2 = B*x^2*P at hp
  change d*A^(n+1)*t^(n+2)-2*t-c = C*x*Q at hq
  have two (i : Fin 3) : pderiv i (2 : ZPoly) = 0 := (pderiv i).map_natCast 2
  have three (i : Fin 3) : pderiv i (3 : ZPoly) = 0 := (pderiv i).map_natCast 3
  have consts (i : Fin 3) : pderiv i b = 0 ∧ pderiv i c = 0 ∧ pderiv i d = 0 ∧
      pderiv i B = 0 ∧ pderiv i C = 0 := by simp [b,c,d,B,C,pderiv_mul,pderiv_pow,two,three]
  let S : Matrix (Fin 3) (Fin 3) ZPoly := ![gradient x,gradient t,gradient A]
  let T : Matrix (Fin 3) (Fin 3) ZPoly := !![-2*B*x*P,Pt,Pa; -C*Q,Qt,Qa; A,0,x]
  let J : Matrix (Fin 3) (Fin 3) ZPoly := ![gradient P,gradient Q,gradient R]
  let L : Matrix (Fin 3) (Fin 3) ZPoly := diagonal ![B*x^2,C*x,1]
  have hmat : L*J = T*S := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    obtain ⟨hb,hc,hd,hB,hC⟩ := consts j
    fin_cases i
    · simp [L,J,T,S,Matrix.mul_apply,Fin.sum_univ_three,gradient]
      have h := congrArg (pderiv j) hp
      simp only [map_sub,pderiv_mul,pderiv_pow,hb,hc,hB,zero_mul,zero_add] at h
      dsimp only [Pt,Pa]
      push_cast at h
      simp only [d,c,b,B,C] at *
      linear_combination (norm := ring) -h
    · simp [L,J,T,S,Matrix.mul_apply,Fin.sum_univ_three,gradient]
      have h := congrArg (pderiv j) hq
      simp only [map_sub,pderiv_mul,pderiv_pow,hd,hc,hC,two,zero_mul,zero_add] at h
      dsimp only [Qt,Qa]
      push_cast at h
      simp only [d,c,b,B,C] at *
      linear_combination (norm := ring) -h
    · simp [L,J,T,S,Matrix.mul_apply,Fin.sum_univ_three,gradient,R,pderiv_mul,mul_comm,add_comm]
  have hT : T.det = C := by
    simp [T,Matrix.det_fin_three]
    have hs := scaledDet n x t A P Q hp hq
    change -2*B*x^2*P*Qt+C*x*Q*Pt+A*(Pt*Qa-Pa*Qt) = C at hs
    linear_combination hs
  have hS : S.det = B*x^3 := by
    rw [Matrix.det_fin_three]
    simp [S,gradient,x,y,z,t,A,b,c,d,B,pderiv_mul,pderiv_pow,pderiv_X,two,three]
    ring
  have hL : L.det = B*x^2*(C*x) := by simp [L,Fin.prod_univ_three]
  have h := congrArg Matrix.det hmat
  rw [Matrix.det_mul,Matrix.det_mul,hS,hT,hL] at h
  have hb : b ≠ 0 := by
    intro h
    have hh := congrArg (MvPolynomial.eval (fun _ : Fin 3 => (0:ℤ))) h
    simp only [b,map_add,map_natCast,map_ofNat,map_zero] at hh
    omega
  have hc : c ≠ 0 := by
    intro h
    have hh := congrArg (MvPolynomial.eval (fun _ : Fin 3 => (0:ℤ))) h
    simp [c] at hh
    omega
  have hx : x ≠ 0 := X_ne_zero _
  have hf : B*x^2*(C*x) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hb (pow_ne_zero _ hc)) (pow_ne_zero _ hx))
      (mul_ne_zero (pow_ne_zero _ hc) hx)
  change J.det=1
  apply mul_left_cancel₀ hf
  rw [h,mul_one]; ring

end IntegralJacobian
