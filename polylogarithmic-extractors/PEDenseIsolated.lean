module

public import PEDensePowerBudget

public section
noncomputable section

open PolylogExtractors.Mosaic.Joint renaming tensor → copies

/-! # Resampling one member of an independent tuple -/

section

namespace PolylogExtractors.Dense.Moment
open Finset Classical

variable {I X : Type} [Fintype I] [Fintype X] {μ : X → ℝ} {h : ℕ}

theorem copies_nonneg (hμ : Source μ h) (x : I → X) : 0 ≤ copies μ x :=
  prod_nonneg fun i _ => hμ.1 (x i)

theorem copies_sum [DecidableEq I] (hμ : Source μ h) : ∑ x : I → X, copies μ x = 1 := by
  unfold copies
  rw [← Fintype.prod_sum (fun _ : I => μ)]
  simp [hμ.2.1]

variable [DecidableEq I]

theorem resample (hμ : Source μ h) (i : I) (f : (I → X) → ℝ) :
    ∑ x, copies μ x * f x = ∑ x, copies μ x * ∑ y, μ y * f (Function.update x i y) :=
  Mosaic.Joint.resample (History.source_zero hμ.1 hμ.2.1) i f

end PolylogExtractors.Dense.Moment

end

/-! ## Extending a dense input to a complete sum -/

section

namespace PolylogExtractors.Dense.Moment
open Finset Classical

variable {X Y F : Type} [Fintype X] [Fintype Y] [Fintype F] {μ : X → ℝ} {ν : Y → ℝ}
  {k p : ℕ} {ι : Y → F} {b : Y → ℝ}

theorem jensen (he : Even p) (hν : Source ν k) (hi : Function.Injective ι)
    (hb : Weight b) (f : F → ℝ) :
    |∑ y, ν y * (b y * f (ι y))| ^ p ≤ (1/(2:ℝ)^k) * ∑ z, f z ^ p := by
  rw [he.pow_abs]
  have hc : ConvexOn ℝ Set.univ (fun t : ℝ => t ^ p) := he.convexOn_pow
  refine le_trans (b := ∑ y, ν y * (b y * f (ι y)) ^ p) ?_ ?_
  · simpa only [smul_eq_mul] using hc.map_sum_le (p := fun y => b y * f (ι y))
      (fun y _ => hν.1 y) hν.2.1 (fun _ _ => Set.mem_univ _)
  have hsub := sum_le_univ_sum_of_nonneg (s := univ.image ι)
    (f := fun z => f z ^ p) fun z => he.pow_nonneg (f z)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsub (by positivity))
  rw [sum_image hi.injOn, mul_sum]
  refine sum_le_sum fun y _ => mul_le_mul (hν.2.2 y) ?_ (he.pow_nonneg _) (by positivity)
  rw [← he.pow_abs, ← he.pow_abs (f (ι y)),abs_mul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (abs_nonneg _) (hb y)) _

theorem expand (p : ℕ) (μ : X → ℝ) (M : X → F → ℝ) :
    ∑ y, (∑ x, μ x * M x y)^p =
      ∑ x : Fin p → X, copies μ x * ∑ y, ∏ i, M (x i) y := by
  simp only [Fintype.sum_pow,prod_mul_distrib,copies,mul_sum]
  rw [sum_comm]

theorem complete (he : Even p) (hν : Source ν k) (hi : Function.Injective ι)
    (hb : Weight b) (μ : X → ℝ) (M : X → F → ℝ) :
    |∑ x, ∑ y, μ x * ν y * (M x (ι y) * b y)|^p ≤
      (1/(2:ℝ)^k) * ∑ x : Fin p → X, copies μ x * ∑ y, ∏ i, M (x i) y := by
  rw [← expand]
  refine le_trans ?_ (jensen he hν hi hb (fun z => ∑ x, μ x * M x z))
  rw [sum_comm]
  simp only [mul_sum]
  refine le_of_eq (congrArg (fun u : ℝ => |u|^p) ?_)
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring

end PolylogExtractors.Dense.Moment

end

/-! ## Ordered incidences in a product law -/

section

namespace PolylogExtractors.Dense.Moment
open Finset Classical

variable {I X : Type} [LinearOrder I] [Fintype I] [Fintype X] {μ : X → ℝ} {h L : ℕ}
  {N : X → Finset X}

@[expose] def Earlier (N : X → Finset X) (A : Finset I) (x : I → X) :=
  ∀ i ∈ A, ∃ j, j < i ∧ x i ∈ N (x j)

omit [Fintype I] [Fintype X] in
private theorem earlier_insert {i : I} {A : Finset I} {x : I → X} {z : X}
    (hi : ∀ j ∈ A, j < i) (hE : Earlier N (insert i A) (Function.update x i z)) :
    Earlier N A x ∧ ∃ j, z ∈ N (x j) := by
  constructor
  · intro j hj
    obtain ⟨k,hk,he⟩ := hE j (mem_insert_of_mem hj)
    rw [Function.update_of_ne (hi j hj).ne, Function.update_of_ne (hk.trans (hi j hj)).ne]
      at he
    exact ⟨k,hk,he⟩
  · obtain ⟨j,hj,he⟩ := hE i (mem_insert_self ..)
    rw [Function.update_self, Function.update_of_ne hj.ne] at he
    exact ⟨j,he⟩

omit [LinearOrder I] in
theorem hits (hμ : Source μ h) (hN : ∀ x, (N x).card ≤ L) (x : I → X) :
    ∑ z, μ z * (if ∃ j, z ∈ N (x j) then (1 : ℝ) else 0) ≤
      Fintype.card I * (L:ℝ) / 2 ^ h := by
  let A := univ.filter fun z => ∃ j, z ∈ N (x j)
  have hc : A.card ≤ Fintype.card I * L := by
    have sub : A ⊆ univ.biUnion (fun j => N (x j)) := by
      intro z hz
      obtain ⟨j,hj⟩ := (mem_filter.mp hz).2
      exact mem_biUnion.mpr ⟨j,mem_univ _,hj⟩
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    exact (sum_le_sum fun j (_ : j ∈ (univ : Finset I)) => hN (x j)).trans (by simp)
  simp only [mul_ite, mul_one,mul_zero, ← sum_filter]
  refine (sum_le_sum fun z _ => hμ.2.2 z).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem earlier_mass (hμ : Source μ h) (hN : ∀ x, (N x).card ≤ L) (A : Finset I) :
    ∑ x, copies μ x * (if Earlier N A x then (1 : ℝ) else 0) ≤
      (Fintype.card I * (L:ℝ) / 2 ^ h) ^ A.card := by
  induction A using Finset.induction_on_max with
  | empty => simp [Earlier]
             exact (copies_sum (I := I) hμ).le
  | insert i A hi ih =>
    have hn : i ∉ A := fun ha => (hi i ha).false
    rw [card_insert_of_notMem hn, pow_succ, resample hμ i]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by positivity))
    rw [sum_mul]
    refine sum_le_sum fun x _ => ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (copies_nonneg hμ x)
    by_cases he : Earlier N A x
    · rw [ite_eq_left he, one_mul]
      refine le_trans ?_ (hits hμ hN x)
      refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hμ.1 z)
      split
      · rename_i ha
        rw [ite_eq_left (earlier_insert hi ha).2]
      · split <;> simp
    · rw [ite_eq_right he, zero_mul]
      refine le_of_eq (sum_eq_zero fun z _ => ?_)
      rw [ite_eq_right (fun ha => he (earlier_insert hi ha).1), mul_zero]

end PolylogExtractors.Dense.Moment

end

/-! ## Two orders suffice to expose all repeated poles -/

section

namespace PolylogExtractors.Dense.Moment
open Finset Classical

variable {I X : Type} [Fintype I] [LinearOrder I] [Fintype X] {μ : X → ℝ} {h L t : ℕ}
  {N : X → Finset X}

@[expose] def earlierSet (N : X → Finset X) (x : I → X) :=
  univ.filter fun i => ∃ j, j < i ∧ x i ∈ N (x j)

omit [Fintype X] in
private theorem cover (x : I → X) :
    (if t ≤ (earlierSet N x).card then (1 : ℝ) else 0) ≤
      ∑ A : Finset I, if t ≤ A.card then (if Earlier N A x then (1 : ℝ) else 0) else 0 := by
  have ha : Earlier N (earlierSet N x) x := fun _ hi => (mem_filter.mp hi).2
  refine le_trans ?_ (single_le_sum (f := fun A : Finset I =>
    if t ≤ A.card then (if Earlier N A x then (1 : ℝ) else 0) else 0)
    (fun i _ => by split <;> first | exact le_rfl | split <;> simp) (mem_univ (earlierSet N x)))
  rw [ite_eq_left ha]

theorem many_earlier (hμ : Source μ h) (hN : ∀ x, (N x).card ≤ L)
    (hc : Fintype.card I * (L:ℝ) / 2 ^ h ≤ 1) :
    ∑ x : I → X, copies μ x * (if t ≤ (earlierSet N x).card then (1 : ℝ) else 0) ≤
      2 ^ Fintype.card I * (Fintype.card I * (L:ℝ) / 2 ^ h) ^ t := by
  refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (cover (N:=N) (t:=t) x)
    (copies_nonneg hμ x)).trans ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine le_trans (b := ∑ _ : Finset I, (Fintype.card I * (L:ℝ) / 2 ^ h) ^ t) ?_ ?_
  · refine sum_le_sum fun A _ => ?_
    by_cases hA : t ≤ A.card
    · simp only [ite_eq_left hA]
      exact (earlier_mass hμ hN A).trans (pow_le_pow_of_le_one (by positivity) hc hA)
    · simp only [ite_eq_right hA, mul_zero,sum_const_zero]
      positivity
  · simp

@[expose] def Bad (N : X → Finset X) (x : I → X) :=
  ∀ i, ∃ j, j ≠ i ∧ x i ∈ N (x j)

omit [Fintype X] in
theorem two_orders {x : I → X} (hbad : Bad N x) :
    Fintype.card I ≤ (earlierSet N x).card + (earlierSet (I := Iᵒᵈ) N x).card := by
  have hu : (univ : Finset I) ⊆ earlierSet N x ∪ earlierSet (I := Iᵒᵈ) N x := by
    intro i _
    obtain ⟨j,hj,he⟩ := hbad i
    refine mem_union.mpr ?_
    rcases hj.lt_or_gt with h|h
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,j,h,he⟩)
    · have e : (show Iᵒᵈ from i) ∈ earlierSet (I := Iᵒᵈ) N x := by
        unfold earlierSet
        rw [mem_filter]
        exact ⟨mem_univ _,j,h,he⟩
      exact Or.inr e
  rw [← card_univ]
  exact (card_le_card hu).trans (card_union_le _ _)

end PolylogExtractors.Dense.Moment

end

/-! ## Probability of lacking an isolated pole -/

section

namespace PolylogExtractors.Dense.Moment
open Finset Classical

variable {X : Type} [Fintype X] {μ : X → ℝ} {h L p t : ℕ} {N : X → Finset X}

theorem bad_bound (hμ : Source μ h) (hN : ∀ x, (N x).card ≤ L) (hp : p = t+t)
    (hc : p * (L:ℝ) / 2 ^ h ≤ 1) :
    ∑ x : Fin p → X, copies μ x * (if Bad N x then (1 : ℝ) else 0) ≤
      2^(p+1) * (p*(L:ℝ)/2^h)^t := by
  let a (x : Fin p → X) := (earlierSet N x).card
  let b (x : Fin p → X) := (earlierSet (I := (Fin p)ᵒᵈ) N x).card
  have q (x : Fin p → X) :
      (if Bad N x then (1 : ℝ) else 0) ≤ (if t ≤ a x then 1 else 0) +
        (if t ≤ b x then 1 else 0) := by
    by_cases hb : Bad N x
    · have hi : p ≤ a x + b x := by simpa only [Fintype.card_fin] using two_orders hb
      rw [ite_eq_left hb]
      split <;> split <;> norm_num
      omega
    rw [ite_eq_right hb]
    split <;> split <;> norm_num
  refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (q x) (copies_nonneg hμ x)).trans ?_
  simp only [mul_add, sum_add_distrib]
  have e : Fintype.card ((Fin p)ᵒᵈ) = p := Fintype.card_fin _
  have hf := many_earlier (t:=t) (I:=Fin p) hμ hN (by rwa [Fintype.card_fin])
  have hr := many_earlier (t:=t) (I:=(Fin p)ᵒᵈ) hμ hN (by rwa [e])
  rw [Fintype.card_fin] at hf
  rw [e] at hr
  refine (add_le_add hf hr).trans ?_
  rw [pow_succ, mul_comm _ (2:ℝ),mul_assoc,two_mul]

end PolylogExtractors.Dense.Moment

end

/-! ## A complete moment bound from an isolated pole -/

section

namespace PolylogExtractors.Dense.Moment
open Finset Classical

variable {X Y F : Type} [Fintype X] [Fintype Y] [Fintype F] {μ : X → ℝ} {ν : Y → ℝ}
  {h k p t L : ℕ} {ι : Y → F} {b : Y → ℝ} {B : ℝ}
  {N : X → Finset X} {M : X → F → ℝ}

omit [Fintype X] in
theorem trivial (hm : ∀ x, Weight (M x)) (x : Fin p → X) :
    ∑ y, ∏ i, M (x i) y ≤ (Fintype.card F : ℝ) := by
  refine le_trans (b := ∑ _ : F, (1 : ℝ)) (sum_le_sum fun y _ => ?_) (by simp)
  refine (le_abs_self _).trans ?_
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => hm (x i) y

theorem comparison (hμ : Source μ h) (hν : Source ν k) (hi : Function.Injective ι)
    (hb : Weight b) (hm : ∀ x, Weight (M x)) (hp : p = t + t)
    (hN : ∀ x, (N x).card ≤ L) (hc : p*(L:ℝ)/2^h ≤ 1)
    (hB : 0 ≤ B) (hgood : ∀ x : Fin p → X, ¬ Bad N x → ∑ y, ∏ i, M (x i) y ≤ B) :
    |∑ x, ∑ y, μ x * ν y * (M x (ι y) * b y)|^p ≤
      (1/(2:ℝ)^k)*(B + Fintype.card F * (2^(p+1)*(p*(L:ℝ)/2^h)^t)) := by
  refine (complete (p:=p) ⟨t,hp⟩ hν hi hb μ M).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hpoint (x : Fin p → X) : ∑ y, ∏ i, M (x i) y ≤
      B + Fintype.card F * (if Bad N x then (1:ℝ) else 0) := by
    split
    · rw [mul_one]
      exact (trivial hm x).trans (le_add_of_nonneg_left hB)
    · rename_i ha
      simpa using hgood x ha
  refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpoint x)
      (copies_nonneg hμ x)).trans ?_
  simp only [mul_add, sum_add_distrib, ← sum_mul, copies_sum (I := Fin p) hμ,one_mul]
  refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_of_nonneg_left
    (bad_bound hμ hN hp hc) (by positivity)))
  rw [mul_sum]
  exact sum_le_sum fun _ _ => by rw [mul_left_comm]

end PolylogExtractors.Dense.Moment

end

/-! ## Complete test on a tuple with a private pole -/

section

namespace PolylogExtractors.Dense.RatTest
open Polynomial Finset Classical

variable {F X : Type} [Field F] [Fintype F] [CharP F 2] {ν d p : ℕ}
  {a : X → ℝ} {u : X → F → ℝ} {K : X → Term F} {pole : X → F} {N : X → Finset X}

/-- A reciprocal test is prescribed only where its coefficient is nonzero and where
its denominator is nonzero. -/
structure Model (ν d : ℕ) (a : X → ℝ) (u : X → F → ℝ)
    (K : X → Term F) (pole : X → F) : Prop where
  degree : ∀ x, (K x).Deg d
  simple : ∀ x, a x ≠ 0 → (K x).Simple (pole x)
  law : ∀ x, a x ≠ 0 → ∀ z, (K x).Regular z → u x z = χ ν ((K x).val z)

theorem isolated (hQ : Fintype.card F = 2^ν) (hd : 1 ≤ p*d)
    (hu : ∀ x, Weight (u x)) (hm : Model ν d a u K pole)
    (hn : ∀ x y, a x ≠ 0 → x ∉ N y → (K y).Regular (pole x))
    (x : Fin p → X) (hx : ∀ i, a (x i) ≠ 0) (hg : ¬ Moment.Bad N x) :
    |∑ z, ∏ i, u (x i) z| ≤ 86*(Weil.root ν:ℝ)*(p*d) := by
  unfold Moment.Bad at hg
  push Not at hg
  obtain ⟨i,hi⟩ := hg
  let f := fun j => K (x j)
  have hs : (Term.bulk f).Simple (pole (x i)) := Term.simple
    (hm.simple (x i) (hx i)) (fun j hj => hn _ _ (hx i) (hi j hj))
  have he : (Term.bulk f).Deg (p*d) := by
    simpa only [Fintype.card_fin] using Term.bulk_deg (f := f) (fun j => hm.degree (x j))
  rw [← Nat.cast_mul]
  refine Weil.character_sum hQ hd he.1 he.2 hs.1 hs.2 _ ?_ ?_
  · intro z
    rw [abs_prod]
    exact prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => hu (x i) z
  · intro z hz
    change _ = χ ν ((Term.bulk f).val z)
    rw [Term.value hz, chi_sum hQ]
    exact prod_congr rfl fun j _ => hm.law (x j) (hx j) z (Term.regular.mp hz j)

theorem good (hQ : Fintype.card F = 2^ν) (hd : 1 ≤ p*d)
    (ha : Weight a) (hu : ∀ x, Weight (u x)) (hm : Model ν d a u K pole)
    (hn : ∀ x y, a x ≠ 0 → x ∉ N y → (K y).Regular (pole x))
    (x : Fin p → X) (hg : ¬ Moment.Bad N x) :
    ∑ z, ∏ i, (a (x i) * u (x i) z) ≤ 86*(Weil.root ν:ℝ)*(p*d) := by
  simp only [prod_mul_distrib, ← mul_sum]
  by_cases hx : ∀ i, a (x i) ≠ 0
  · refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (isolated hQ hd hu hm hn x hx hg)
    rw [abs_prod]
    exact prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => ha (x i)
  push Not at hx
  obtain ⟨i,hi⟩ := hx
  rw [prod_eq_zero (mem_univ i) hi, zero_mul]
  positivity

end PolylogExtractors.Dense.RatTest

end
