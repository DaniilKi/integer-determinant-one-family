import IntegralExtension
import FibreThreshold

namespace IntegerFibre

open IntegralExtension

variable {K : Type*} [Field K] [CharZero K]

private abbrev scale (n : ℕ) : K := n+1
private abbrev base (n : ℕ) : K := n+2

def thirdOutput (n : ℕ) (x y z : K) :=
  x*(1+scale n*x*(x*z-((n:K)+3)*y))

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
/-- Identifies the integral polynomial map with the rational chart formulas
at every source point off x=0. -/
theorem outputs_on_chart (n : ℕ) (x y z : K) (hx : x ≠ 0) :
    let c := scale (K:=K) n
    let b := base (K:=K) n
    let u := 1/(b*c*x)
    let v := 1/x+b*c*y
    let a := (thirdOutput n x y z)^(n+1)
    outputs n x y z = (first n a (1/c^2) u v, second n a (1/c^2) u v) := by
  let c := scale (K:=K) n
  let b := base (K:=K) n
  let d := (n:K)+3
  let t := 1+b*c*x*y
  let A := 1+c*x*(x*z-d*y)
  have hc : c ≠ 0 := by change (n:K)+1 ≠ 0; exact_mod_cast Nat.succ_ne_zero n
  have hb : b ≠ 0 := by change (n:K)+2 ≠ 0; exact_mod_cast (show n+2 ≠ 0 by omega)
  have hr : thirdOutput n x y z = x*A := rfl
  have hv : 1/x + b*c*y = t/x := by dsimp [t]; field_simp
  obtain ⟨hp,hq⟩ := numerators n x y z
  change b*A^(n+1)*t^(n+3)-c*t-t^2 = b*c^2*x^2*(outputs n x y z).1 at hp
  change d*A^(n+1)*t^(n+2)-2*t-c = c^2*x*(outputs n x y z).2 at hq
  dsimp only
  change outputs n x y z = (first n _ (1/c^2) (1/(b*c*x)) (1/x+b*c*y),
      second n _ (1/c^2) (1/(b*c*x)) (1/x+b*c*y))
  rw [hr,hv]
  have h := cleared n b c d A t x _ _ hb hc hx hp hq
  apply Prod.ext
  · simpa only [first, mul_assoc] using h.1
  · simpa only [second, mul_assoc] using h.2

/-- Surjectivity of the integral normalization in every degree d=n+3≥5.
The proof includes the source plane x=0 and the entire discriminant. -/
theorem surjective_from_five [IsAlgClosed K] (n : ℕ) (hn : 2 ≤ n) (p q r : K) :
    ∃ x y z : K, outputs n x y z = (p,q) ∧ thirdOutput n x y z = r := by
  by_cases hr : r=0
  · subst r
    refine ⟨0,-q,p-(outputs n 0 (1:K) 0).1*(-q)^2, ?_, by simp [thirdOutput]⟩
    rw [outputs_zero]; simp
  let c := scale (K:=K) n
  let b := base (K:=K) n
  let d := (n:K)+3
  have hc : c ≠ 0 := by change (n:K)+1 ≠ 0; exact_mod_cast Nat.succ_ne_zero n
  have hb : b ≠ 0 := by change (n:K)+2 ≠ 0; exact_mod_cast (show n+2 ≠ 0 by omega)
  obtain ⟨u,v,hu,hp,hq⟩ := nonempty_chart_fibre n hn (r^(n+1)) (1/c^2) p q
    (pow_ne_zero _ hr) (one_div_ne_zero (pow_ne_zero _ hc))
  let e := sourceChart (b*c) c d (mul_ne_zero hb hc) hc
  let pt := e.symm (⟨u,hu⟩,v,r)
  let x := pt.1.val
  let y := pt.2.1
  let z := pt.2.2
  have he : e pt = (⟨u,hu⟩,v,r) := e.apply_symm_apply _
  have hU : 1/(b*c*x) = u := congrArg (fun t => t.1.val) he
  have hV : 1/x+b*c*y = v := congrArg (fun t => t.2.1) he
  have hR : thirdOutput n x y z = r := by
    have hh : x+c*x^2*(x*z-d*y) = r := congrArg (fun t => t.2.2) he
    rw [← hh]
    change x*(1+c*x*(x*z-d*y)) = _
    ring
  refine ⟨x,y,z,?_,hR⟩
  have hh := outputs_on_chart n x y z pt.1.property
  change outputs n x y z = (first n _ (1/c^2) (1/(b*c*x)) (1/x+b*c*y),
    second n _ (1/c^2) (1/(b*c*x)) (1/x+b*c*y)) at hh
  simpa only [hU,hV,hR,hp,hq] using hh

private theorem simple_at_one (n : ℕ) (x y z p q : K)
    (h : outputs n x y z = (p,q)) (hr : thirdOutput n x y z = 1) :
    let γ := 1/(scale (K:=K) n)^2
    ∃ v : K, (inversePolynomial n 1 (q/γ) (base n*p/γ)).eval v = 0 ∧
      (inversePolynomial n 1 (q/γ) (base n*p/γ)).derivative.eval v ≠ 0 := by
  have hx : x ≠ 0 := by rintro rfl; simp [thirdOutput] at hr
  let c := scale (K:=K) n
  let b := base (K:=K) n
  have hc : c ≠ 0 := by change (n:K)+1 ≠ 0; exact_mod_cast Nat.succ_ne_zero n
  have hb : b ≠ 0 := by change (n:K)+2 ≠ 0; exact_mod_cast (show n+2 ≠ 0 by omega)
  have H := (outputs_on_chart n x y z hx).symm.trans h
  rw [hr,one_pow] at H
  let e := chartFibreEquiv n (1:K) (1/c^2) p q (one_div_ne_zero (pow_ne_zero _ hc)) hb
  have hu : 1/(b*c*x) ≠ 0 := one_div_ne_zero (mul_ne_zero (mul_ne_zero hb hc) hx)
  let v := e ⟨(_, _),hu,congrArg Prod.fst H,congrArg Prod.snd H⟩
  exact ⟨v.val,v.property⟩

/-- The specific omitted target (-1/54,-1/3,1) in degree three. -/
theorem cubic_hole (x y z : K) (hr : thirdOutput 0 x y z = 1) :
    outputs 0 x y z ≠ (-1/54,-1/3) := by
  intro h
  obtain ⟨v,hv,hd⟩ := simple_at_one 0 x y z _ _ h hr
  norm_num [inversePolynomial,scale,base] at hv hd
  have hz : (v-1/3)^3 = 0 := by linear_combination hv
  have hv' := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)
  subst v
  norm_num at hd

/-- The specific omitted target (1/48,0,1) in degree four. -/
theorem quartic_hole (x y z : K) (hr : thirdOutput 1 x y z = 1) :
    outputs 1 x y z ≠ (1/48,0) := by
  intro h
  obtain ⟨v,hv,hd⟩ := simple_at_one 1 x y z _ _ h hr
  norm_num [inversePolynomial,scale,base] at hv hd
  have hz : (v^2-1/2)^2=0 := by linear_combination hv
  have hv' := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)
  apply hd
  linear_combination 4*v*hv'

end IntegerFibre
