import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Tactic.Ring

namespace IntegralExtension

variable {R : Type*} [CommRing R]

/-- The quotient after removing the constant and linear terms of (1+t*z)^n. -/
def tail (t z : R) : ℕ → R
  | 0 => 0
  | n+1 => tail t z n * (1+t*z) + n*z^2

theorem expand_tail (t z : R) (n : ℕ) :
    (1+t*z)^n = 1+n*t*z+t^2*tail t z n := by
  induction n with
  | zero => simp [tail]
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, tail]; ring

private theorem tail_zero_mul (a z : R) (n : ℕ) :
    tail 0 (a*z) n = tail 0 a n * z^2 := by
  induction n with
  | zero => simp [tail]
  | succ n ih => simp [tail,ih]; ring

def mixedTail (s l w : R) (i j : ℕ) : R :=
  tail s l i * (1+s*w)^j + tail s w j * (1+i*s*l) + i*l*j*w

theorem mixed_expand (s l w : R) (i j : ℕ) :
    (1+s*l)^i*(1+s*w)^j =
      1+s*(i*l+j*w)+s^2*mixedTail s l w i j := by
  unfold mixedTail
  rw [expand_tail s l i,expand_tail s w j]
  ring

/-- The first two outputs as expressions using only integer ring operations. -/
def outputs (n : ℕ) (x y z : R) : R × R :=
  let c : R := n+1
  let b : R := n+2
  let d : R := n+3
  let l := x*z-d*y
  let s := c*x
  let w := b*y
  (z + mixedTail s l w (n+1) (n+3) - b*y^2,
    d*l+(d+1)*b*y+d*x*mixedTail s l w (n+1) (n+2))

/-- On the missing source plane the map is triangular with diagonal 1,-1.
This recovers exactly one extra source point over each target with R=0. -/
theorem outputs_zero (n : ℕ) (y z : R) :
    outputs n 0 y z = (z+(outputs n 0 (1:R) 0).1*y^2,-y) := by
  apply Prod.ext
  · simp [outputs,mixedTail,← neg_mul,tail_zero_mul]
    ring
  · simp [outputs]; ring

/-- Integral extension of both quotient formulas with k=c=d-2. Instantiate
R with the integer polynomial ring to obtain the actual numerator divisibilities. -/
theorem numerators (n : ℕ) (x y z : R) :
    let c : R := n+1
    let b : R := n+2
    let d : R := n+3
    let t := 1+b*c*x*y
    let A := 1+c*x*(x*z-d*y)
    b*A^(n+1)*t^(n+3)-c*t-t^2 = b*c^2*x^2*(outputs n x y z).1 ∧
    d*A^(n+1)*t^(n+2)-2*t-c = c^2*x*(outputs n x y z).2 := by
  dsimp only
  let c : R := n+1
  let b : R := n+2
  let d : R := n+3
  let s := c*x
  let l := x*z-d*y
  let w := b*y
  have hex (j : ℕ) : (1+s*l)^(n+1)*(1+s*w)^j =
      1+s*(c*l+j*w)+s^2*mixedTail s l w (n+1) j := by
    simpa [c] using mixed_expand s l w (n+1) j
  have he := hex (n+3)
  have hf := hex (n+2)
  have ht : (1 + b*c*x*y) = (1+s*w) := by dsimp [s,w]; ring
  change b*(1+s*l)^(n+1)*(1+b*c*x*y)^(n+3)-c*(1+b*c*x*y)-(1+b*c*x*y)^2 =
      b*c^2*x^2*(outputs n x y z).1 ∧ d*(1+s*l)^(n+1)*(1+b*c*x*y)^(n+2)-2*(1+b*c*x*y)-c = c^2*x*(outputs n x y z).2
  rw [ht]
  constructor
  · rw [mul_assoc, he]
    dsimp [outputs,s,l,w,c,b,d]
    push_cast
    ring
  · rw [mul_assoc, hf]
    dsimp [outputs,s,l,w,c,b,d]
    push_cast
    ring

end IntegralExtension
