import GenericFibre
import IntegralJacobian

namespace IntegerFamily

open IntegerFibre IntegralExtension MvPolynomial

abbrev ZPoly := IntegralJacobian.ZPoly

/-- The three polynomials with integer coefficients, with d=n+3. -/
noncomputable def polynomials (n : ℕ) : ZPoly × ZPoly × ZPoly :=
  let x : ZPoly := X 0
  let y : ZPoly := X 1
  let z : ZPoly := X 2
  let pq := outputs n x y z
  (pq.1,pq.2,x*(1+(n+1)*x*(x*z-(n+3)*y)))

theorem determinant_one (n : ℕ) :
    IntegralJacobian.jacobian (polynomials n).1 (polynomials n).2.1 (polynomials n).2.2 = 1 :=
  IntegralJacobian.determinant_one n

private theorem map_tail {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (t z : R) (n : ℕ) : f (tail t z n) = tail (f t) (f z) n := by
  induction n with
  | zero => simp [tail]
  | succ n ih => simp [tail,ih]

variable {K : Type*} [Field K] [CharZero K]

noncomputable def value (n : ℕ) (s : K × K × K) : K × K × K :=
  let e := MvPolynomial.eval₂Hom (Int.castRingHom K) ![s.1,s.2.1,s.2.2]
  ((polynomials n).1 |> e,(polynomials n).2.1 |> e,(polynomials n).2.2 |> e)

theorem evaluation (n : ℕ) (x y z : K) :
    value n (x,y,z) = ((outputs n x y z).1,(outputs n x y z).2,thirdOutput n x y z) := by
  unfold value polynomials
  simp only [outputs,mixedTail,map_tail,thirdOutput,map_add,map_sub,map_mul,map_pow,
    map_natCast,map_ofNat,map_one,MvPolynomial.eval₂Hom_X']
  <;> rfl

/-- Exact classification for the fibres of the evaluated integer polynomials. -/
noncomputable def fibreEquiv (n : ℕ) (p q r : K) :
    {s : K × K × K // value n s = (p,q,r)} ≃
    {v : K // (targetPolynomial n p q r).IsRoot v ∧ ¬ (targetPolynomial n p q r).derivative.IsRoot v}
      ⊕ PLift (r=0) := by
  refine (Equiv.subtypeEquivRight ?_).trans (fullFibreEquiv n p q r)
  rintro ⟨x,y,z⟩
  change value n (x,y,z) = (p,q,r) ↔ outputs n x y z = (p,q) ∧ thirdOutput n x y z = r
  simp [evaluation,Prod.ext_iff,and_assoc]

/-- Surjectivity has the sharp threshold d=5. -/
theorem surjective_iff [IsAlgClosed K] (n : ℕ) :
    Function.Surjective (value (K:=K) n) ↔ 2 ≤ n := by
  constructor
  · intro h
    by_contra! hn
    rcases (show n=0 ∨ n=1 by omega) with rfl | rfl
    · obtain ⟨⟨x,y,z⟩,he⟩ := h (-1/54,-1/3,1)
      rw [evaluation] at he
      simp only [Prod.mk.injEq] at he
      exact cubic_hole x y z he.2.2 (Prod.ext he.1 he.2.1)
    · obtain ⟨⟨x,y,z⟩,he⟩ := h (1/48,0,1)
      rw [evaluation] at he
      simp only [Prod.mk.injEq] at he
      exact quartic_hole x y z he.2.2 (Prod.ext he.1 he.2.1)
  · rintro hn ⟨p,q,r⟩
    obtain ⟨x,y,z,h,hr⟩ := surjective_from_five n hn p q r
    exact ⟨(x,y,z),by rw [evaluation,h,hr]⟩

theorem generic_degree [IsAlgClosed K] (n : ℕ) :
    (∃ v : Fin 3 → K, MvPolynomial.eval v (openPolynomial n) ≠ 0) ∧
    ∀ v : Fin 3 → K, MvPolynomial.eval v (openPolynomial n) ≠ 0 →
      Nat.card {s : K × K × K // value n s = (v 0,v 1,v 2)} = n+3 := by
  refine ⟨degree_open_nonempty n,?_⟩
  intro v hv
  obtain ⟨hr,hs⟩ := (mem_degree_open n v).mp hv
  letI : IsEmpty (PLift (v 2=0)) := ⟨fun h => hr h.down⟩
  have e := (fibreEquiv n (v 0) (v 1) (v 2)).trans
    ((Equiv.sumEmpty _ _).trans (sourceFibreEquiv n (v 0) (v 1) (v 2)).symm)
  exact (Nat.card_congr e).trans (count_smooth _ _ _ _ hr hs)

end IntegerFamily
