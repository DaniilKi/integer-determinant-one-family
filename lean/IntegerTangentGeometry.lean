import Mathlib.Tactic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Basic

namespace IntegerTangent

variable {K : Type*} [Field K] [CharZero K]

/-- Elimination of the two tangency conditions. Here v=s^(d-1)
    and a=w^(d-2), where w and sw are the distinct contacts. -/
theorem ratio_iff (d s v a : K) (hs : s ≠ 1) (hd : d ≠ 0) (hv : v ≠ 1) :
    (d*a*(v-1) = 2*(s-1) ∧ (d-1)*a*(s*v-1) = s^2-1) ↔
    ((d-2)*s*v - d*v + d*s - (d-2) = 0 ∧ a = 2*(s-1)/(d*(v-1))) := by
  have hu : d*(v-1) ≠ 0 := mul_ne_zero hd (sub_ne_zero.mpr hv)
  constructor
  · rintro ⟨h,k⟩
    refine ⟨?_, (eq_div_iff hu).mpr (by linear_combination h)⟩
    apply (mul_eq_zero.mp (show (s-1)*((d-2)*s*v-d*v+d*s-(d-2)) = 0 by
      linear_combination d*(v-1)*k - (d-1)*(s*v-1)*h)).resolve_left (sub_ne_zero.mpr hs)
  · rintro ⟨h,rfl⟩
    constructor
    · field_simp

    · apply (mul_right_cancel₀ hu)
      field_simp
      linear_combination (s-1)*h

omit [CharZero K] in
/-- Pulling the two tangent-line coefficients back to the ordered contacts
    gives the normalized slope and intercept equations used in ratio_iff. -/
theorem contacts_iff (n : ℕ) (s w : K) (hw : w ≠ 0) :
    (((n:K)+3)*(s*w)^(n+2) - 2*(s*w) = ((n:K)+3)*w^(n+2)-2*w ∧
      ((n:K)+2)*(s*w)^(n+3) - (s*w)^2 = ((n:K)+2)*w^(n+3)-w^2) ↔
    (((n:K)+3)*w^(n+1)*(s^(n+2)-1) = 2*(s-1) ∧
      ((n:K)+2)*w^(n+1)*(s*s^(n+2)-1) = s^2-1) := by
  simp only [mul_pow, pow_succ] 
  constructor
  · rintro ⟨h,k⟩
    constructor
    · apply mul_right_cancel₀ hw
      linear_combination h
    · apply mul_right_cancel₀ (pow_ne_zero 2 hw)
      linear_combination k
  · rintro ⟨h,k⟩
    exact ⟨by linear_combination w*h, by linear_combination w^2*k⟩

open Polynomial

/-- The contact-ratio equation for degree n+3. -/
noncomputable def ratioPolynomial (n : ℕ) : K[X] :=
  C ((n:K)+1)*X^(n+3) - C ((n:K)+3)*X^(n+2) + C ((n:K)+3)*X - C ((n:K)+1)

omit [CharZero K] in
private theorem first (n : ℕ) :
    (ratioPolynomial (K := K) n).derivative =
      C ((n:K)+3)*(C ((n:K)+1)*X^(n+2)-C ((n:K)+2)*X^(n+1)+1) := by
  simp [ratioPolynomial,derivative_sub,derivative_add,derivative_pow,derivative_mul,
    Nat.cast_add]
  ring

omit [CharZero K] in
private theorem second (n : ℕ) :
    (ratioPolynomial (K := K) n).derivative.derivative =
      C (((n:K)+3)*((n:K)+2)*((n:K)+1))*X^n*(X-1) := by
  rw [first]
  simp [derivative_sub,derivative_add,derivative_pow,derivative_mul,Nat.cast_add]
  rw [pow_succ X n]
  ring

theorem diagonal_multiplicity (n : ℕ) : (ratioPolynomial (K := K) n).rootMultiplicity 1 = 3 := by
  let P := ratioPolynomial (K := K) n
  have h₀ : P.IsRoot 1 := by simp [P,IsRoot,ratioPolynomial]; ring
  have h₁ : P.derivative.IsRoot 1 := by
    simp only [P,IsRoot,first,eval_mul,eval_C,eval_add,eval_sub,eval_pow,eval_X,eval_one,one_pow]
    ring
  let A : K[X] := C (((n:K)+3)*((n:K)+2)*((n:K)+1))*X^n
  have ha : ¬ A.IsRoot 1 := by
    simp only [A,IsRoot,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one]
    exact_mod_cast (by simp : (n+3)*(n+2)*(n+1) ≠ 0)
  have hm : (A*(X-C 1)).rootMultiplicity 1 = 1 := by
    rw [rootMultiplicity_mul (mul_ne_zero (fun h => ha (by simp [h])) (X_sub_C_ne_zero _)),
      rootMultiplicity_eq_zero ha,rootMultiplicity_X_sub_C_self,zero_add]
  have h₂ : P.derivative.derivative.rootMultiplicity 1 = 1 := by simpa [P,second,A] using hm
  have d₀ := derivative_rootMultiplicity_of_root h₀
  have d₁ := derivative_rootMultiplicity_of_root h₁
  change P.rootMultiplicity 1 = 3
  omega

theorem off_diagonal_simple (n : ℕ) (s : K) (hs : s ≠ 1)
    (h : (ratioPolynomial n).IsRoot s) : ¬ (ratioPolynomial n).derivative.IsRoot s := by
  intro h'
  simp only [IsRoot,ratioPolynomial,eval_sub,eval_add,eval_mul,eval_C,eval_pow,eval_X] at h
  rw [IsRoot,first] at h'
  simp only [eval_mul,eval_C,eval_add,eval_sub,eval_pow,eval_X,eval_one] at h'
  have e := (mul_eq_zero.mp h').resolve_left (by exact_mod_cast (by omega : n+3 ≠ 0))
  let v := s^(n+1)
  have h₂ : s^(n+2) = v*s := pow_succ ..
  have h₃ : s^(n+3) = v*s*s := by rw [pow_succ _ (n+2),h₂]
  rw [h₃,h₂] at h
  rw [h₂] at e
  change ((n:K)+1)*(v*s) - ((n:K)+2)*v + 1 = 0 at e
  have bad : ((n:K)+2)*((n:K)+1)*(s-1)^2 = 0 := by
    linear_combination (((n:K)+1)*s-((n:K)+2))*h -
      (((n:K)+1)*s*s-((n:K)+3)*s)*e
  have hc : ((n:K)+2)*((n:K)+1) ≠ 0 := by exact_mod_cast (by simp : (n+2)*(n+1) ≠ 0)
  exact (mul_ne_zero hc (pow_ne_zero 2 (sub_ne_zero.mpr hs))) bad

theorem ratio_degree (n : ℕ) : (ratioPolynomial (K := K) n).natDegree = n+3 := by
  have ha : (n:K)+1 ≠ 0 := by exact_mod_cast (by omega : n+1 ≠ 0)
  have hb : (n:K)+3 ≠ 0 := by exact_mod_cast (by omega : n+3 ≠ 0)
  have da := natDegree_C_mul_X_pow (n+3) _ ha
  have db := natDegree_C_mul_X_pow (n+2) _ hb
  have dc := natDegree_C_mul_X _ hb
  have dab := natDegree_sub_eq_left_of_natDegree_lt (show
    (C ((n:K)+3)*X^(n+2)).natDegree < (C ((n:K)+1)*X^(n+3)).natDegree by omega)
  have dabc := natDegree_add_eq_left_of_natDegree_lt (show
    (C ((n:K)+3)*X).natDegree <
    (C ((n:K)+1)*X^(n+3)-C ((n:K)+3)*X^(n+2)).natDegree by omega)
  unfold ratioPolynomial
  rw [natDegree_sub_eq_left_of_natDegree_lt, dabc,dab,da]
  rw [natDegree_C,dabc,dab,da]
  omega

/-- There are exactly d-3 different ratios for distinct contacts. -/
theorem ratio_count [IsAlgClosed K] [DecidableEq K] (n : ℕ) :
    (((ratioPolynomial (K := K) n).roots.toFinset).erase 1).card = n := by
  let P := ratioPolynomial (K := K) n
  have hp : P ≠ 0 := by
    intro h
    have := ratio_degree (K := K) n
    change P.natDegree = _ at this
    simp [h] at this
  have hcount : P.roots.count 1 = 3 := by rw [count_roots]; exact diagonal_multiplicity n
  have hmem : 1 ∈ P.roots.toFinset := Multiset.mem_toFinset.mpr
    (Multiset.count_pos.mp (by omega))
  have hsum : ∑ s ∈ P.roots.toFinset.erase 1, P.roots.count s = (P.roots.toFinset.erase 1).card := by
    simpa using (Finset.sum_eq_card_nsmul (b := 1) (s := P.roots.toFinset.erase 1)
      (f := fun s => P.roots.count s) (by
        intro s hs
        obtain ⟨hneq,hm⟩ := Finset.mem_erase.mp hs
        have hroot := (mem_roots hp).mp (Multiset.mem_toFinset.mp hm)
        have hdiff := derivative_rootMultiplicity_of_root hroot
        rw [rootMultiplicity_eq_zero (off_diagonal_simple n s hneq hroot)] at hdiff
        have hpos := (rootMultiplicity_pos hp).mpr hroot
        rw [count_roots]
        omega))
  have htotal := Finset.sum_erase_add _ (fun s => P.roots.count s) hmem
  rw [Multiset.toFinset_sum_count_eq, IsAlgClosed.card_roots_eq_natDegree, hsum,hcount] at htotal
  have hd : P.natDegree = n+3 := ratio_degree n
  change (P.roots.toFinset.erase 1).card = n
  omega

noncomputable def radiusValue (n : ℕ) (s : K) : K :=
  2*(s-1)/(((n:K)+3)*(s^(n+2)-1))

private theorem ratio_regular (n : ℕ) (s : K) (hs : s ≠ 1) (hr : (ratioPolynomial n).IsRoot s) :
    s^(n+2) ≠ 1 ∧ radiusValue n s ≠ 0 := by
  have hd : (n:K)+3 ≠ 0 := by exact_mod_cast (by omega : n+3 ≠ 0)
  have hv : s^(n+2) ≠ 1 := by
    intro h
    simp only [IsRoot,ratioPolynomial,eval_sub,eval_add,eval_mul,eval_C,eval_pow,eval_X] at hr
    rw [pow_succ _ (n+2),h] at hr
    apply hs
    have bad : (2*((n:K)+2))*(s-1) = 0 := by linear_combination hr
    exact sub_eq_zero.mp ((mul_eq_zero.mp bad).resolve_left (by exact_mod_cast (by simp : 2*(n+2) ≠ 0)))
  exact ⟨hv,div_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hs))
    (mul_ne_zero hd (sub_ne_zero.mpr hv))⟩

noncomputable def contact (n : ℕ) (w : K) : K × K :=
  (((n:K)+3)*w^(n+2)-2*w, ((n:K)+2)*w^(n+3)-w^2)

private theorem contact_zero_only (n : ℕ) (w : K) (h : contact n w = contact n 0) : w = 0 := by
  by_contra hw
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp [contact,pow_succ] at h₁ h₂
  have bad : ((n:K)+1)*w^2 = 0 := by linear_combination ((n:K)+3)*h₂ - ((n:K)+2)*w*h₁
  exact (mul_ne_zero (by exact_mod_cast (by omega : n+1 ≠ 0)) (pow_ne_zero 2 hw)) bad

theorem distinct_contacts_iff (n : ℕ) (s w : K) (hs : s ≠ 1) (hw : w ≠ 0) :
    contact n (s*w) = contact n w ↔ (ratioPolynomial n).IsRoot s ∧ w^(n+1) = radiusValue n s := by
  simp only [Prod.ext_iff,contact]
  rw [contacts_iff n s w hw]
  have hd : (n:K)+3 ≠ 0 := by exact_mod_cast (by omega : n+3 ≠ 0)
  have hrat : (ratioPolynomial n).IsRoot s ↔
      (((n:K)+3)-2)*s*s^(n+2)-((n:K)+3)*s^(n+2)+((n:K)+3)*s-(((n:K)+3)-2) = 0 := by
    simp only [IsRoot,ratioPolynomial,eval_sub,eval_add,eval_mul,eval_C,eval_pow,eval_X]
    rw [pow_succ s (n+2)]
    constructor <;> intro h <;> linear_combination h
  have hn : (n:K)+2 = ((n:K)+3)-1 := by ring
  rw [hn,hrat]
  by_cases hv : s^(n+2) = 1
  · constructor
    · rintro ⟨h,_⟩
      simp [hv] at h
      exact (hs (sub_eq_zero.mp h)).elim
    · rintro ⟨h,_⟩
      exact (ratio_regular n s hs (hrat.mpr h)).1 hv |>.elim
  · exact ratio_iff _ _ _ _ hs hd hv

/-- Finite enumeration of actual ordered pairs (w,sw), indexed by their ratio. -/
noncomputable def orderedContacts [DecidableEq K] (n : ℕ) : Finset (K × K) :=
  ((ratioPolynomial n).roots.toFinset.erase (1 : K)).biUnion fun s =>
    ((nthRoots (n+1) (radiusValue n s)).toFinset).image fun w => (w,s*w)

theorem mem_orderedContacts [DecidableEq K] (n : ℕ) (x y : K) :
    (x,y) ∈ orderedContacts n ↔ x ≠ y ∧ contact n x = contact n y := by
  have hp : ratioPolynomial (K := K) n ≠ 0 := by
    intro h
    simpa [h] using ratio_degree (K := K) n
  simp only [orderedContacts,Finset.mem_biUnion,Finset.mem_erase,Multiset.mem_toFinset,
    mem_roots hp,Finset.mem_image,mem_nthRoots (Nat.succ_pos n),Prod.mk.injEq]
  constructor
  · rintro ⟨s,⟨hs,hr⟩,w,hw,rfl,rfl⟩
    have hn : w ≠ 0 := by rintro rfl; simpa using hw.trans_ne (ratio_regular n s hs hr).2
    refine ⟨fun h => hs (mul_right_cancel₀ hn (by simpa using h.symm : s*w = 1*w)),
      ((distinct_contacts_iff n s w hs hn).mpr ⟨hr,hw⟩).symm⟩
  · rintro ⟨hxy,h⟩
    have hx : x ≠ 0 := by rintro rfl; exact hxy (contact_zero_only n y h.symm).symm
    let s := y/x
    have hy : s*x = y := div_mul_cancel₀ y hx
    have hs : s ≠ 1 := fun he => hxy (by simpa [he] using hy)
    obtain ⟨hr,hw⟩ := (distinct_contacts_iff n s x hs hx).mp (by rw [hy,h])
    exact ⟨s,⟨hs,hr⟩,x,hw,rfl,hy⟩

theorem ordered_count [IsAlgClosed K] [DecidableEq K] (n : ℕ) :
    (orderedContacts (K := K) n).card = n*(n+1) := by
  let ratios := (ratioPolynomial (K := K) n).roots.toFinset.erase 1
  have reg {s : K} (h : s ∈ ratios) : radiusValue n s ≠ 0 := by
    obtain ⟨hs,hr⟩ := Finset.mem_erase.mp h
    exact (ratio_regular n s hs (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hr))).2
  unfold orderedContacts
  rw [Finset.card_biUnion]
  · calc
      _ = ∑ _s ∈ ratios, (n+1) := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)]
        have sep := separable_X_pow_sub_C (n := n+1) (radiusValue n s) (by exact_mod_cast (by omega : n+1 ≠ 0)) (reg hs)
        rw [nthRoots,Multiset.toFinset_card_of_nodup (nodup_roots sep),
          IsAlgClosed.card_roots_eq_natDegree,natDegree_X_pow_sub_C]
      _ = _ := by simp [ratios,ratio_count]
  · intro s hs t _ hst
    apply Finset.disjoint_left.mpr
    rintro _ h₁ h₂
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp h₂
    obtain ⟨rfl,ht⟩ := Prod.mk.inj he
    have powval := (mem_nthRoots (Nat.succ_pos n)).mp (Multiset.mem_toFinset.mp hw)
    have hn : v ≠ 0 := by rintro rfl; simpa using powval.trans_ne (reg hs)
    exact hst (mul_right_cancel₀ hn ht.symm)

omit [CharZero K] in
private theorem contact_quadratic (n : ℕ) (x : K) :
    ((n:K)+1)*x^2 + ((n:K)+2)*(contact n x).1*x - ((n:K)+3)*(contact n x).2 = 0 := by
  simp only [contact,pow_succ]
  ring

theorem no_third_contact (n : ℕ) {x y z : K} (hxy : x ≠ y)
    (hy : contact n y = contact n x) (hz : contact n z = contact n x) : z = x ∨ z = y := by
  have qx := contact_quadratic n x
  have qy := contact_quadratic n y
  have qz := contact_quadratic n z
  rw [hy] at qy
  rw [hz] at qz
  have diff : (x-y)*(((n:K)+1)*(x+y)+((n:K)+2)*(contact n x).1) = 0 := by
    linear_combination qx-qy
  have sum := (mul_eq_zero.mp diff).resolve_left (sub_ne_zero.mpr hxy)
  have prod : ((n:K)+1)*((z-x)*(z-y)) = 0 := by linear_combination qz-qx-(z-x)*sum
  have hn : (n:K)+1 ≠ 0 := by exact_mod_cast (by omega : n+1 ≠ 0)
  simpa only [mul_eq_zero,sub_eq_zero] using (mul_eq_zero.mp prod).resolve_left hn

/-- Targets of actual lines having at least two distinct contacts. -/
noncomputable def bitangentTargets [DecidableEq K] (n : ℕ) : Finset (K × K) :=
  (orderedContacts n).image fun p => contact n p.1

theorem mem_bitangentTargets [DecidableEq K] (n : ℕ) (b : K × K) :
    b ∈ bitangentTargets n ↔ ∃ x y : K, x ≠ y ∧ contact n x = b ∧ contact n y = b := by
  constructor
  · rintro h
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hne,he⟩ := (mem_orderedContacts n x y).mp hp
    exact ⟨x,y,hne,rfl,he.symm⟩
  · rintro ⟨x,y,hne,hx,hy⟩
    exact Finset.mem_image.mpr ⟨(x,y),(mem_orderedContacts n x y).mpr ⟨hne,hx.trans hy.symm⟩,hx⟩

theorem bitangent_count [IsAlgClosed K] [DecidableEq K] (n : ℕ) :
    (bitangentTargets (K := K) n).card = n*(n+1)/2 := by
  let B := bitangentTargets (K := K) n
  have fibre (b : K × K) (hb : b ∈ B) :
      ((orderedContacts n).filter fun p => contact n p.1 = b).card = 2 := by
    obtain ⟨x,y,hxy,hx,hy⟩ := (mem_bitangentTargets n b).mp hb
    have eq : ((orderedContacts n).filter fun p => contact n p.1 = b) = {(x,y),(y,x)} := by
      ext ⟨a,c⟩
      simp only [Finset.mem_filter,mem_orderedContacts,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hac,he⟩,ha⟩
        have ha' := no_third_contact n hxy (hy.trans hx.symm) (ha.trans hx.symm)
        have hc' := no_third_contact n hxy (hy.trans hx.symm) (he.symm.trans (ha.trans hx.symm))
        rcases ha' with rfl|rfl <;> rcases hc' with rfl|rfl <;> simp_all
      · rintro (h|h) <;> cases h <;> simp_all [Ne.symm hxy]
    rw [eq, Finset.card_pair (by intro h; exact hxy (congrArg Prod.fst h))]
  have hcount := Finset.card_eq_sum_card_image (fun p : K × K => contact n p.1) (orderedContacts n)
  change _ = ∑ b ∈ B, _ at hcount
  rw [Finset.sum_congr rfl fibre,Finset.sum_const,ordered_count] at hcount
  change B.card = _
  rw [hcount]
  simp

/-- Intersect y=X^(n+3)-X² with the line y=L X-M. -/
noncomputable def linePolynomial (n : ℕ) (b : K × K) : K[X] :=
  X^(n+3)-X^2-C b.1*X+C b.2

omit [CharZero K] in
theorem tangent_iff (n : ℕ) (b : K × K) (w : K) :
    (linePolynomial n b).IsRoot w ∧ (linePolynomial n b).derivative.IsRoot w ↔ contact n w = b := by
  obtain ⟨L,M⟩ := b
  simp only [linePolynomial,IsRoot,derivative_add,derivative_sub,derivative_pow,
    derivative_C_mul_X,derivative_C,eval_add,eval_sub,eval_mul,eval_C,eval_pow,eval_X,
    Nat.cast_add,contact,Prod.mk.injEq]
  simp
  constructor
  · rintro ⟨h,k⟩
    constructor
    · linear_combination k
    · rw [pow_succ w (n+2)] at h ⊢
      linear_combination w*k-h
  · rintro ⟨rfl,rfl⟩
    rw [pow_succ w (n+2)]
    constructor <;> ring

theorem bitangent_graph_iff [DecidableEq K] (n : ℕ) (b : K × K) :
    b ∈ bitangentTargets n ↔ ∃ x y : K, x ≠ y ∧
      ((linePolynomial n b).IsRoot x ∧ (linePolynomial n b).derivative.IsRoot x) ∧
      ((linePolynomial n b).IsRoot y ∧ (linePolynomial n b).derivative.IsRoot y) := by
  simp only [tangent_iff,mem_bitangentTargets]

omit [CharZero K] in
private theorem line_second (n : ℕ) (b : K × K) :
    (linePolynomial n b).derivative.derivative = C (((n:K)+3)*((n:K)+2))*X^(n+1)-2 := by
  simp [linePolynomial,derivative_add,derivative_sub,derivative_mul,derivative_pow,Nat.cast_add]
  norm_num [map_ofNat]
  ring

noncomputable def flexValue (n : ℕ) : K := 2/(((n:K)+3)*((n:K)+2))

private theorem flex_den (n : ℕ) : ((n:K)+3)*((n:K)+2) ≠ 0 := by
  exact_mod_cast (by simp : (n+3)*(n+2) ≠ 0)

theorem triple_iff (n : ℕ) (b : K × K) (w : K) :
    3 ≤ (linePolynomial n b).rootMultiplicity w ↔ contact n w = b ∧ w^(n+1) = flexValue n := by
  let P := linePolynomial n b
  have h₂ : P.derivative.derivative ≠ 0 := by
    intro h
    have he := congrArg (eval 0) h
    norm_num [P,line_second] at he
  have h₁ : P.derivative ≠ 0 := fun he => h₂ (by simp [he])
  have h₀ : P ≠ 0 := fun he => h₁ (by simp [he])
  have eq : P.derivative.derivative.IsRoot w ↔ w^(n+1) = flexValue n := by
    simp only [P,line_second,IsRoot,eval_sub,eval_mul,eval_C,eval_pow,eval_X,eval_ofNat,
      sub_eq_zero,flexValue,eq_div_iff (flex_den (K := K) n)]
    rw [mul_comm (w^(n+1))]
  change 3 ≤ P.rootMultiplicity w ↔ _
  rw [← tangent_iff,← eq]
  change _ ↔ (P.IsRoot w ∧ P.derivative.IsRoot w) ∧ P.derivative.derivative.IsRoot w
  constructor
  · intro h
    have a := (rootMultiplicity_pos h₀).mp (by omega : 0 < P.rootMultiplicity w)
    have d := derivative_rootMultiplicity_of_root a
    have c := (rootMultiplicity_pos h₁).mp (by omega : 0 < P.derivative.rootMultiplicity w)
    have e := derivative_rootMultiplicity_of_root c
    exact ⟨⟨a,c⟩,(rootMultiplicity_pos h₂).mp (by omega)⟩
  · rintro ⟨⟨a,c⟩,e⟩
    have := derivative_rootMultiplicity_of_root a
    have := derivative_rootMultiplicity_of_root c
    have := (rootMultiplicity_pos h₂).mpr e
    omega

noncomputable def tripleTargets [DecidableEq K] (n : ℕ) : Finset (K × K) :=
  ((nthRoots (n+1) (flexValue n)).toFinset).image (contact n)

theorem mem_tripleTargets [DecidableEq K] (n : ℕ) (b : K × K) :
    b ∈ tripleTargets n ↔ ∃ w, 3 ≤ (linePolynomial n b).rootMultiplicity w := by
  simp only [tripleTargets,Finset.mem_image,Multiset.mem_toFinset,mem_nthRoots (Nat.succ_pos n),triple_iff]
  exact exists_congr fun _ => and_comm

theorem triple_count [IsAlgClosed K] [DecidableEq K] (n : ℕ) :
    (tripleTargets (K := K) n).card = n+1 := by
  have hn : ((n+1:ℕ):K) ≠ 0 := by exact_mod_cast (by omega : n+1 ≠ 0)
  have sep := separable_X_pow_sub_C (flexValue (K := K) n) hn (div_ne_zero (by norm_num) (flex_den n))
  unfold tripleTargets
  rw [Finset.card_image_of_injOn, nthRoots,Multiset.toFinset_card_of_nodup (nodup_roots sep),
    IsAlgClosed.card_roots_eq_natDegree,natDegree_X_pow_sub_C]
  intro x hx y hy he
  have a := (mem_nthRoots (Nat.succ_pos n)).mp (Multiset.mem_toFinset.mp hx)
  have b := (mem_nthRoots (Nat.succ_pos n)).mp (Multiset.mem_toFinset.mp hy)
  have slope := congrArg Prod.fst he
  change ((n:K)+3)*x^(n+2)-2*x = ((n:K)+3)*y^(n+2)-2*y at slope
  rw [pow_succ x (n+1),pow_succ y (n+1),a,b] at slope
  have hr : flexValue (K := K) n * (((n:K)+3)*((n:K)+2)) = 2 :=
    (div_mul_cancel₀ _ (flex_den n))
  have hc : ((n:K)+3)*flexValue n-2 ≠ 0 := by
    intro h
    have bad : (2:K)*((n:K)+1) = 0 := by linear_combination hr-((n:K)+2)*h
    exact (by exact_mod_cast (by simp : 2*(n+1) ≠ 0) : (2:K)*((n:K)+1) ≠ 0) bad
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (((n:K)+3)*flexValue n-2)*(x-y) = 0 by
    linear_combination slope)).resolve_left hc)

private theorem strict_geometric_sum (a : ℝ) (ha : a ≠ 1) (n : ℕ) :
    (∑ j ∈ Finset.range (n+2), a^j)^2 <
      (n+2:ℕ) * ∑ j ∈ Finset.range (n+2), (a^j)^2 := by
  induction n with
  | zero =>
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add,Nat.cast_ofNat]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ha)]
  | succ n ih =>
    let A := ∑ j ∈ Finset.range (n+2), a^j
    let B := ∑ j ∈ Finset.range (n+2), (a^j)^2
    let k : ℝ := n+2
    let t := a^(n+2)
    have h : A^2 < k*B := by simpa [A,B,k] using ih
    have hk : 0 < k := by dsimp [k]; positivity
    have hmul := mul_pos (show 0 < k+1 by linarith) (sub_pos.mpr h)
    simp only [Finset.sum_range_succ _ (n+2),Nat.cast_succ]
    rw [show (n:ℝ)+1+1+1 = k+1 by dsimp [k]; ring]
    change (A+t)^2 < (k+1)*(B+t^2)
    by_contra! hf
    nlinarith [mul_nonneg hk.le (sub_nonneg.mpr hf),sq_nonneg (A-k*t)]

private theorem mobius_difference (m : ℝ) (s : ℂ) :
    Complex.normSq (((m:ℂ)+1)-((m:ℂ)-1)*s) -
      Complex.normSq (((m:ℂ)+1)*s-((m:ℂ)-1)) = 4*m*(1-Complex.normSq s) := by
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

/-- Every off-diagonal bitangent ratio is on the complex unit circle. -/
theorem ratio_norm_one (n : ℕ) (s : ℂ) (hs : s ≠ 1) (hr : (ratioPolynomial n).IsRoot s) :
    ‖s‖ = 1 := by
  by_contra hn
  let m : ℝ := n+2
  let D : ℂ := ((m:ℂ)+1)-((m:ℂ)-1)*s
  let N : ℂ := ((m:ℂ)+1)*s-((m:ℂ)-1)
  let G := ∑ j ∈ Finset.range (n+2), s^j
  let H := ∑ j ∈ Finset.range (n+2), (Complex.normSq s)^j
  have eq : D*s^(n+2) = N := by
    simp only [IsRoot,ratioPolynomial,eval_sub,eval_add,eval_mul,eval_C,eval_pow,eval_X] at hr
    rw [pow_succ s (n+2)] at hr
    dsimp [D,N,m]
    push_cast
    linear_combination -hr
  have hG : G*(s-1) = s^(n+2)-1 := geom_sum_mul s _
  have hprod : D*G = 2*(m:ℂ) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hs)
    dsimp [D,N] at eq ⊢
    linear_combination (((m:ℂ)+1)-((m:ℂ)-1)*s)*hG + eq
  have hH : H*(Complex.normSq s-1) = (Complex.normSq s)^(n+2)-1 := geom_sum_mul _ _
  have hnorm := congrArg Complex.normSq eq
  simp only [map_mul,map_pow] at hnorm
  have hdiff : Complex.normSq D - Complex.normSq N = 4*m*(1-Complex.normSq s) :=
    mobius_difference m s
  have hne : Complex.normSq s - 1 ≠ 0 := by
    rw [Complex.normSq_eq_norm_sq]
    intro h
    apply hn
    nlinarith [norm_nonneg s]
  have hDH : Complex.normSq D * H = 4*m := by
    apply mul_right_cancel₀ hne
    linear_combination (Complex.normSq D)*hH + hnorm - hdiff
  have hD : Complex.normSq D ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hDH
    dsimp [m] at hDH
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hGH : ‖G‖^2 = m*H := by
    rw [← Complex.normSq_eq_norm_sq]
    apply mul_left_cancel₀ hD
    have p : Complex.normSq D * Complex.normSq G = (2*m)^2 := by
      rw [← map_mul,hprod]
      simp [Complex.normSq_apply]
      ring
    linear_combination p - m*hDH
  have hlt := strict_geometric_sum ‖s‖ hn n
  have hle : ‖G‖ ≤ ∑ j ∈ Finset.range (n+2), ‖s‖^j := by
    simpa [G] using norm_sum_le (Finset.range (n+2)) (fun j => s^j)
  have hsq := pow_le_pow_left₀ (norm_nonneg G) hle 2
  have heq : H = ∑ j ∈ Finset.range (n+2), (‖s‖^j)^2 := by
    simp only [H,Complex.normSq_eq_norm_sq,← pow_mul,Nat.mul_comm 2]
  rw [heq] at hGH
  simp only [Nat.cast_add,Nat.cast_ofNat] at hlt
  exact (not_lt_of_ge hsq) (hGH ▸ hlt)

theorem equal_contact_radii (n : ℕ) (x y : ℂ) (h : contact n x = contact n y) : ‖x‖ = ‖y‖ := by
  by_cases he : x = y
  · rw [he]
  have hx : x ≠ 0 := by rintro rfl; exact he (contact_zero_only n y h.symm).symm
  have hy : y/x*x = y := div_mul_cancel₀ y hx
  have hs : y/x ≠ 1 := fun e => he (by simpa [e] using hy)
  have hr := ((distinct_contacts_iff n (y/x) x hs hx).mp (by rw [hy,h])).1
  calc
    ‖x‖ = ‖y/x*x‖ := by rw [norm_mul,ratio_norm_one n _ hs hr,one_mul]
    _ = ‖y‖ := by rw [hy]

/-- Two distinct real contacts occur exactly at opposite points in even
degree, on the horizontal bitangent. -/
theorem real_bitangent_iff (n : ℕ) (x y : ℝ) (hxy : x ≠ y) :
    contact n x = contact n y ↔ y = -x ∧ Even (n+3) ∧ ((n:ℝ)+3)*x^(n+1) = 2 := by
  have hcomplex (a : ℝ) : contact n (a:ℂ) =
      (((contact n a).1 : ℂ), ((contact n a).2 : ℂ)) := by
    simp [contact]
  constructor
  · intro h
    have he := equal_contact_radii n (x:ℂ) (y:ℂ) (by rw [hcomplex,hcomplex,h])
    simp only [Complex.norm_real,Real.norm_eq_abs] at he
    have hy := (abs_eq_abs.mp he).resolve_left hxy
    have hy' : y = -x := by linarith
    subst y
    have hx : x ≠ 0 := by rintro rfl; simp at hxy
    have eq := congrArg Prod.fst h
    change ((n:ℝ)+3)*x^(n+2)-2*x = ((n:ℝ)+3)*(-x)^(n+2)-2*(-x) at eq
    rcases Nat.even_or_odd (n+2) with hEven|hOdd
    · rw [hEven.neg_pow] at eq
      exact (hx (by linarith)).elim
    · rw [hOdd.neg_pow,pow_succ x (n+1)] at eq
      refine ⟨rfl, hOdd.add_odd (by decide : Odd 1), ?_⟩
      apply mul_right_cancel₀ hx
      linear_combination eq/2
  · rintro ⟨rfl,hEven,h⟩
    have hOdd : Odd (n+2) := by exact Nat.odd_iff.mpr (by have := Nat.even_iff.mp hEven; omega)
    apply Prod.ext
    · simp only [contact,hOdd.neg_pow,pow_succ x (n+1)]
      linear_combination 2*x*h
    · simp [contact,hEven.neg_pow]

omit [CharZero K] in
private theorem line_degree (n : ℕ) (b : K × K) :
    (linePolynomial n b).natDegree = n+3 := by
  have d₁ : ((X : K[X])^(n+3)-X^2).natDegree = n+3 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    simp only [natDegree_X_pow]; omega
  have dl : (C b.1*X).natDegree ≤ 1 := by simpa using (natDegree_C_mul_X_pow_le b.1 1)
  have d₂ : ((X : K[X])^(n+3)-X^2-C b.1*X).natDegree = n+3 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by omega),d₁]
  rw [linePolynomial,natDegree_add_eq_left_of_natDegree_lt, d₂]
  rw [natDegree_C,d₂]; omega

theorem repeated_iff (n : ℕ) (b : K × K) (x : K) :
    2 ≤ (linePolynomial n b).rootMultiplicity x ↔ contact n x = b := by
  let P := linePolynomial n b
  have hp : P ≠ 0 := fun h => by have hd := line_degree n b; change P.natDegree = _ at hd; simp [h] at hd
  have hd : P.derivative ≠ 0 := by
    intro h
    have he := congrArg (fun q : K[X] => eval 0 q.derivative) h
    simp [P,line_second] at he
  rw [← tangent_iff]
  change 2 ≤ P.rootMultiplicity x ↔ P.IsRoot x ∧ P.derivative.IsRoot x
  constructor
  · intro hm
    have hr := (rootMultiplicity_pos hp).mp (by omega : 0 < P.rootMultiplicity x)
    have := derivative_rootMultiplicity_of_root hr
    exact ⟨hr,(rootMultiplicity_pos hd).mp (by omega)⟩
  · rintro ⟨hr,hd'⟩
    have := (rootMultiplicity_pos hd).mpr hd'
    have := derivative_rootMultiplicity_of_root hr
    omega

theorem contact_order_le_three (n : ℕ) (b : K × K) (x : K) :
    (linePolynomial n b).rootMultiplicity x ≤ 3 := by
  by_contra! h
  have hx := ((triple_iff n b x).mp (by omega)).2
  have hx₀ : x ≠ 0 := by
    rintro rfl
    have hn : flexValue (K := K) n ≠ 0 := div_ne_zero (by norm_num) (flex_den n)
    exact hn (by simpa only [zero_pow (Nat.succ_ne_zero n)] using hx.symm)
  have hr := isRoot_iterate_derivative_of_lt_rootMultiplicity (n := 3) h
  change ((linePolynomial n b).derivative.derivative.derivative).IsRoot x at hr
  rw [line_second] at hr
  have hn : (n:K)+1 ≠ 0 := by exact_mod_cast (by omega : n+1 ≠ 0)
  simp [IsRoot,derivative_sub,derivative_pow,hn,hx₀] at hr
  exact flex_den (K := K) n (mul_eq_zero.mpr hr)

theorem triple_has_unique_contact (n : ℕ) (b : K × K) {x y : K}
    (hx : 3 ≤ (linePolynomial n b).rootMultiplicity x) (hy : contact n y = b) : y = x := by
  obtain ⟨hcx,hv⟩ := (triple_iff n b x).mp hx
  have qx := contact_quadratic n x
  have qy := contact_quadratic n y
  rw [hy,← hcx] at qy
  have hs : ((n:K)+2)*(contact n x).1 = -2*((n:K)+1)*x := by
    have hval := (eq_div_iff (flex_den (K := K) n)).mp hv
    simp only [contact,pow_succ x (n+1)]
    linear_combination x*hval
  have prod : ((n:K)+1)*(y-x)^2 = 0 := by linear_combination qy-qx-(y-x)*hs
  have hn : (n:K)+1 ≠ 0 := by exact_mod_cast (by omega : n+1 ≠ 0)
  exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp ((mul_eq_zero.mp prod).resolve_left hn))

noncomputable def transverseRoots [DecidableEq K] (n : ℕ) (b : K × K) : Finset K :=
  (linePolynomial n b).roots.toFinset.filter (fun x => contact n x ≠ b)

noncomputable def tangentRoots [DecidableEq K] (n : ℕ) (b : K × K) : Finset K :=
  (linePolynomial n b).roots.toFinset.filter (fun x => contact n x = b)

theorem mem_tangentRoots [DecidableEq K] (n : ℕ) (b : K × K) (x : K) :
    x ∈ tangentRoots n b ↔ contact n x = b := by
  simp only [tangentRoots,Finset.mem_filter,Multiset.mem_toFinset]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  apply Multiset.count_pos.mp
  rw [count_roots]
  have := (repeated_iff n b x).mpr h
  omega

theorem transverse_budget [IsAlgClosed K] [DecidableEq K] (n : ℕ) (b : K × K) :
    (transverseRoots n b).card + ∑ x ∈ tangentRoots n b, (linePolynomial n b).rootMultiplicity x = n+3 := by
  let P := linePolynomial n b
  have hs : ∑ x ∈ transverseRoots n b, P.roots.count x = (transverseRoots n b).card := by
    simpa using (Finset.sum_eq_card_nsmul (b := 1) (s := transverseRoots n b) (f := P.roots.count)
      (by
        intro x hx
        obtain ⟨hr,ht⟩ := Finset.mem_filter.mp hx
        have pos := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hr)
        have small := mt (repeated_iff n b x).mp ht
        rw [count_roots] at pos ⊢
        change ¬ 2 ≤ P.rootMultiplicity x at small
        change 0 < P.rootMultiplicity x at pos
        change P.rootMultiplicity x = 1
        omega))
  rw [← hs,add_comm]
  simp only [← count_roots]
  unfold transverseRoots tangentRoots
  change (∑ x ∈ P.roots.toFinset.filter (fun x => contact n x = b), P.roots.count x) +
    (∑ x ∈ P.roots.toFinset.filter (fun x => contact n x ≠ b), P.roots.count x) = n+3
  rw [Finset.sum_filter_add_sum_filter_not,Multiset.toFinset_sum_count_eq,IsAlgClosed.card_roots_eq_natDegree]
  exact line_degree n b

/-- A triple-contact line has exactly d-3 transverse intersections. -/
theorem transverse_at_triple [IsAlgClosed K] [DecidableEq K] (n : ℕ) (b : K × K)
    (hb : b ∈ tripleTargets n) : (transverseRoots n b).card = n := by
  obtain ⟨x,hx⟩ := (mem_tripleTargets n b).mp hb
  have seteq : tangentRoots n b = {x} := by
    ext y
    rw [mem_tangentRoots,Finset.mem_singleton]
    exact ⟨triple_has_unique_contact n b hx, fun h => h ▸ ((triple_iff n b x).mp hx).1⟩
  have h := transverse_budget n b
  rw [seteq,Finset.sum_singleton] at h
  have := contact_order_le_three n b x
  omega

/-- A bitangent has exactly d-4 transverse intersections. -/
theorem transverse_at_bitangent [IsAlgClosed K] [DecidableEq K] (n : ℕ) (b : K × K)
    (hb : b ∈ bitangentTargets n) : (transverseRoots n b).card + 4 = n+3 := by
  obtain ⟨x,y,hxy,hx,hy⟩ := (mem_bitangentTargets n b).mp hb
  have seteq : tangentRoots n b = {x,y} := by
    ext z
    simp only [mem_tangentRoots,Finset.mem_insert,Finset.mem_singleton]
    exact ⟨fun hz => no_third_contact n hxy (hy.trans hx.symm) (hz.trans hx.symm),
      fun h => h.elim (fun e => e ▸ hx) (fun e => e ▸ hy)⟩
  have double (a c : K) (hac : a ≠ c) (ha : contact n a = b) (hc : contact n c = b) :
      (linePolynomial n b).rootMultiplicity a = 2 := by
    have := (repeated_iff n b a).mpr ha
    have lt : ¬ 3 ≤ (linePolynomial n b).rootMultiplicity a :=
      fun h => hac (triple_has_unique_contact n b h hc).symm
    omega
  have h := transverse_budget n b
  simpa [seteq,hxy,double x y hxy hx hy,double y x hxy.symm hy hx,← Nat.add_assoc] using h

theorem transverse_at_other [IsAlgClosed K] [DecidableEq K] (n : ℕ) (b : K × K)
    (ht : b ∉ tripleTargets n) (hb : b ∉ bitangentTargets n) :
    (transverseRoots n b).card + (if (tangentRoots n b).Nonempty then 2 else 0) = n+3 := by
  classical
  have h := transverse_budget n b
  by_cases ex : ∃ x, contact n x = b
  · obtain ⟨x,hx⟩ := ex
    have seteq : tangentRoots n b = {x} := by
      ext y
      rw [mem_tangentRoots,Finset.mem_singleton]
      exact ⟨fun hy => by
        by_contra hne
        exact hb ((mem_bitangentTargets n b).mpr ⟨y,x,hne,hy,hx⟩),fun e => e ▸ hx⟩
    have h₂ := (repeated_iff n b x).mpr hx
    have lt : ¬ 3 ≤ (linePolynomial n b).rootMultiplicity x := fun h₃ =>
      ht ((mem_tripleTargets n b).mpr ⟨x,h₃⟩)
    rw [seteq,Finset.sum_singleton] at h
    rw [if_pos (show (tangentRoots n b).Nonempty from ⟨x,(mem_tangentRoots n b x).mpr hx⟩)]
    omega
  · have seteq : tangentRoots n b = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun x hx => ex ⟨x,(mem_tangentRoots n b x).mp hx⟩)
    simpa [seteq] using h

end IntegerTangent

