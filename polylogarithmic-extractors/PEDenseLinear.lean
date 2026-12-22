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

/-- At each index in `A`, the entry lies in an earlier entry's neighborhood. -/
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

/-- Indices whose entries belong to the neighborhood of some earlier entry. -/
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

/-- Every entry lies in the neighborhood of an entry at another index. -/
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

/-! # The moment estimate for weighted rational tests -/

section

namespace PolylogExtractors.Dense.RatTest
open Polynomial Finset Classical

variable {F X Y : Type} [Field F] [Fintype F] [CharP F 2] [Fintype X] [Fintype Y]
  {ν d p t h k s : ℕ} {μ : X → ℝ} {η : Y → ℝ} {ι : Y → F}
  {a : X → ℝ} {b : Y → ℝ} {u : X → F → ℝ} {K : X → Term F} {pole : X → F}

/-- Indices of nonzero weight whose designated poles annul the denominator of `K y`. -/
def candidates (a : X → ℝ) (K : X → Term F) (pole : X → F) (y : X) : Finset X :=
  univ.filter fun x => a x ≠ 0 ∧ ¬ (K y).Regular (pole x)

omit [CharP F 2] in
theorem candidates_card (hm : Model ν d a u K pole)
    (hp : ∀ z, (univ.filter fun x => a x ≠ 0 ∧ pole x = z).card ≤ s) (y : X) :
    (candidates a K pole y).card ≤ d*s := by
  let R := univ.filter fun z => ¬ (K y).Regular z
  have hr : R.card ≤ d := by
    refine le_trans (card_le_degree_of_subset_roots (p := (K y).den) ?_) (hm.degree y).2
    exact fun z hz => (mem_roots (K y).nz).mpr (not_not.mp (mem_filter.mp hz).2)
  let C := fun z => univ.filter fun x => a x ≠ 0 ∧ pole x = z
  have sub : candidates a K pole y ⊆ R.biUnion C := by
    intro x hx
    obtain ⟨ha,hz⟩ := (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨pole x, mem_filter.mpr ⟨mem_univ _,hz⟩,
      mem_filter.mpr ⟨mem_univ _,ha,rfl⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum fun z (_ : z ∈ R) => hp z).trans ?_
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ hr

theorem tests (hQ : Fintype.card F = 2^ν) (hi : Function.Injective ι)
    (hμ : Source μ h) (hη : Source η k) (ha : Weight a) (hb : Weight b)
    (hu : ∀ x, Weight (u x)) (hm : Model ν d a u K pole)
    (hS : ∀ z, (univ.filter fun x => a x ≠ 0 ∧ pole x = z).card ≤ s)
    (hp : p = t + t) (hd : 1 ≤ p*d) (hc : p*((d*s:ℕ):ℝ)/2^h ≤ 1) :
    |∑ x, ∑ y, μ x * η y * (a x * u x (ι y) * b y)|^p ≤
      (1/(2:ℝ)^k)*(86*(Weil.root ν:ℝ)*(p*d) +
        2^ν * (2^(p+1)*(p*((d*s:ℕ):ℝ)/2^h)^t)) := by
  have e : (Fintype.card F : ℝ) = 2^ν := by exact_mod_cast hQ
  rw [← e]
  refine Moment.comparison hμ hη hi hb (M := fun x y => a x * u x y) ?_ hp
    (candidates_card hm hS) hc (by positivity) (good hQ hd ha hu hm ?_)
  · intro x y
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ha x)).trans (hu x y)
  · intro x y hax hn
    by_contra he
    exact hn (mem_filter.mpr ⟨mem_univ _,hax,he⟩)

end PolylogExtractors.Dense.RatTest

end

/-! ## Taking the absolute moment root -/

section

namespace PolylogExtractors.Dense.RatTest
open Finset

namespace Budget
variable {n ν h k a G p d s t : ℕ}

theorem poly (hp : p ≤ 34*n) (hd : d ≤ n^8) : 86*(p:(ℝ))*d ≤ 2^(10*scale n) := by
  have hs : 86*34 ≤ 2^scale n :=
    le_trans (by decide : 86*34 ≤ 2^20) (Nat.pow_le_pow_right (by decide) (by unfold scale;omega))
  have hn : n ≤ 2^scale n := (show n ≤ 2*n by omega).trans
    ((Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right
      (by decide) (by unfold scale;omega)))
  have hx : 86*p*d ≤ 2^(10*scale n) := by
    calc
      _ ≤ 86*(34*n)*n^8 := by gcongr
      _ = 86*34*n^9 := by ring
      _ ≤ 2^scale n*(2^scale n)^9 := by gcongr
      _ = 2^(10*scale n) := by rw [← pow_mul, ← pow_add];congr 1;omega
  exact_mod_cast hx

theorem poly' (hp : p ≤ 34*n) (hd : d*s ≤ n^8) :
    p*((d*s:ℕ):ℝ) ≤ 2^(10*scale n) :=
  le_trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 86))
    (by positivity)) (poly hp hd)

theorem small (b : Budget n ν h k a G) (hp : p ≤ 34*n) (hd : d*s ≤ n^8) :
    p*((d*s:ℕ):ℝ)/2^h ≤ 1 := by
  rw [div_le_iff₀ (by positivity),one_mul]
  exact (poly' hp hd).trans (pow_le_pow_right₀ (by norm_num) (by have := b.large; omega))

theorem take_root {r A B : ℝ} (hp : 1 ≤ p)
    (ha : A * 2^(a*p+1) ≤ 2^k) (hb : B * 2^(a*p+1) ≤ 2^k)
    (hm : r^p ≤ (1/(2:ℝ)^k)*(A+B)) : r ≤ 1/(2:ℝ)^a := by
  apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt hp) (by positivity)
  rw [div_pow,one_pow,← pow_mul]
  refine hm.trans ?_
  rw [one_div, inv_mul_le_iff₀ (by positivity),mul_one_div,le_div_iff₀ (by positivity)]
  rw [pow_succ] at ha hb
  linarith

theorem second_term (b : Budget n ν h k a G) (hp : p ≤ 34*n) (hd : d*s ≤ n^8)
    (he : p=t+t) (ht : 16*n ≤ h*t) :
    (2:ℝ)^ν * (2^(p+1)*(p*((d*s:ℕ):ℝ)/2^h)^t) * 2^(a*p+1) ≤ 2^k := by
  have hm : (p*((d*s:ℕ):ℝ))^t ≤ 2^(10*scale n*t) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (poly' hp hd) _
  rw [div_pow, ← mul_div_assoc,← mul_div_assoc,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity)) (by positivity)) ?_
  rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by have := b.second he ht; omega)

end Budget

end PolylogExtractors.Dense.RatTest

end

/-! ## One dense input, polynomially many poles -/

section

namespace PolylogExtractors.Dense.RatTest
open Polynomial Finset Classical

variable {F X Y : Type} [Field F] [Fintype F] [CharP F 2] [Fintype X] [Fintype Y]
  {n ν d h k s A G : ℕ} {μ : X → ℝ} {η : Y → ℝ} {ι : Y → F}
  {a : X → ℝ} {b : Y → ℝ} {u : X → F → ℝ} {K : X → Term F} {pole : X → F}

theorem weighted (hQ : Fintype.card F = 2^ν) (hi : Function.Injective ι)
    (hμ : Source μ h) (hη : Source η k) (ha : Weight a) (hb : Weight b)
    (hu : ∀ x, Weight (u x)) (hm : Model ν d a u K pole)
    (hS : ∀ z, (univ.filter fun x => a x ≠ 0 ∧ pole x = z).card ≤ s)
    (hB : Budget n ν h k A G) (hd : 1 ≤ d) (hs : 1 ≤ s) (hsd : d*s ≤ n^8) :
    |∑ x, ∑ y, μ x * η y * (a x * u x (ι y) * b y)| ≤ 1/(2:ℝ)^A := by
  obtain ⟨t,p,ht,he,hp,hp',ht'⟩ := hB.choose
  have hpp : 1 ≤ p := by omega
  refine Budget.take_root hpp ?_ (hB.second_term hp hsd he ht')
    (tests hQ hi hμ hη ha hb hu hm hS he (Nat.mul_pos hpp hd) (hB.small hp hsd))
  have hm' := Budget.poly hp ((Nat.le_mul_of_pos_right _ hs).trans hsd)
  rw [Weil.root,Nat.cast_pow,Nat.cast_ofNat, mul_comm 86, mul_assoc (2^_), ← mul_assoc 86]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm' (by positivity))
    (by positivity)).trans ?_
  rw [← pow_add, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (hB.first hp')

end PolylogExtractors.Dense.RatTest

end

/-! ## A product of projected signs as a single trace -/

section

namespace PolylogExtractors.Dense.Seed
open Binary RatTest Polynomial Finset Classical

variable {v : View} {J : Type} [Fintype J] [DecidableEq J] {d m D : ℕ}

/-- All the reciprocal denominators, evaluated at a single common field argument. -/
abbrev Tests (v : View) (J : Type) (m : ℕ) := J → Fin m → Term v.F

/-- Binary prefix of the reciprocal sum for test `j` at field argument `z`. -/
@[expose] def values (d : ℕ) (T : Tests v J m) (z : v.F) (j : J) :=
  raw v d (fun i => (T j i).val z)

/-- Single rational term summing all reciprocals with coefficient `c j` for test `j`. -/
@[expose] def combine (c : J → v.F) (T : Tests v J m) : Term v.F :=
  Term.bulk (fun k : J × Fin m => Term.reciprocal (c k.1) (T k.1 k.2))

theorem combine_deg {T : Tests v J m} (c : J → v.F) (h : ∀ j i, (T j i).Deg D) :
    (combine c T).Deg (Fintype.card J*m*D) := by
  simpa only [combine,Fintype.card_prod, Fintype.card_fin] using
    Term.bulk_deg (f:=fun k : J × Fin m => Term.reciprocal (c k.1) (T k.1 k.2))
      (fun k => Term.reciprocal_deg _ (h _ _))

theorem combine_phase {c : J → v.F} {ξ : J → Word d} {T : Tests v J m}
    (hc : ∀ j z, phase (ξ j) (window d 0 (v.coord z)) = χ v.len (c j*z))
    {z : v.F} (hz : (combine c T).Regular z) :
    ∏ j, phase (ξ j) (values d T z j) = χ v.len ((combine c T).val z) := by
  unfold combine at hz ⊢
  rw [Term.value hz,Fintype.sum_prod_type,chi_sum v.card]
  refine prod_congr rfl fun j _ => ?_
  unfold values raw
  rw [hc,mul_sum]
  simp only [Term.reciprocal_val]

omit [DecidableEq J] in
theorem joint_weight (ξ : J → Word d) (T : Tests v J m) :
    Weight (fun z => ∏ j, phase (ξ j) (values d T z j)) := by
  intro z
  rw [abs_prod]
  simp [Fourier.abs_phase]

end PolylogExtractors.Dense.Seed

end

/-! ## Keeping one pole after all competing evaluations -/

section

namespace PolylogExtractors.Dense.Seed
open Binary RatTest Polynomial Finset Classical

variable {v : View} {U J : Type} [Fintype J] [DecidableEq J] {m D : ℕ}
  {j₀ : J} {T : U → Tests v J m} {p : U → Fin m → v.F} {a : U → ℝ}

/-- A surviving primary pole and an injective decoding at each fixed index. -/
structure Survival (T : U → Tests v J m) (p : U → Fin m → v.F)
    (D : ℕ) (j₀ : J) (a : U → ℝ) : Prop where
  pos : 1 ≤ D
  size : 1 ≤ m
  degree : ∀ x j i, (T x j i).Deg D
  own : ∀ x i, T x j₀ i = Term.linear (p x i)
  decode : ∀ i, Function.Injective (fun x => p x i)
  distinct : ∀ x, Function.Injective (p x)
  survives : ∀ x, a x ≠ 0 → ∃ i, ∀ j, j ≠ j₀ → ∀ k,
    (T x j k).num = 0 ∨ eval (p x i) (T x j k).num ≠ 0

theorem Survival.exists_simple (H : Survival T p D j₀ a)
    {c : J → v.F} (hc : c j₀ ≠ 0) (x : U) :
    ∃ i, a x ≠ 0 → (combine c (T x)).Simple (p x i) := by
  by_cases ha : a x = 0
  · exact ⟨⟨0,H.size⟩,fun hn => absurd ha hn⟩
  obtain ⟨i,hi⟩ := H.survives x ha
  refine ⟨i,fun _ => ?_⟩
  unfold combine
  refine Term.simple (i:=(j₀,i)) ?_ ?_
  · rw [H.own]
    exact Term.linear_simple _ hc
  rintro ⟨j,k⟩ hj
  change (Term.reciprocal (c j) (T x j k)).Regular (p x i)
  by_cases e : j = j₀
  · subst j
    rw [H.own]
    exact Term.linear_regular _ ((H.distinct x).ne (fun h => hj (by rw [h])))
  exact (hi j e k).elim (fun h => Term.reciprocal_zero _ h _) (Term.reciprocal_regular _)

variable [Fintype U]

omit [Fintype J] [DecidableEq J] in
theorem Survival.fiber_size (H : Survival T p D j₀ a) (i : U → Fin m) (z : v.F) :
    (univ.filter fun x => a x ≠ 0 ∧ p x (i x) = z).card ≤ m := by
  rw [← Fintype.card_fin m, ← card_univ]
  refine card_le_card_of_injOn i (fun _ _ => mem_univ _) ?_
  intro x hx y hy e
  apply H.decode (i x)
  exact (mem_filter.mp hx).2.2.trans (by rw [e];exact (mem_filter.mp hy).2.2.symm)

end PolylogExtractors.Dense.Seed

end

/-! ## Exponential decay for the full product of parity tests -/

section

namespace PolylogExtractors.Dense.Seed
open Binary RatTest Polynomial Finset Classical

variable {v : View} {U Y J : Type} [Fintype J] [DecidableEq J] [Fintype U] [Fintype Y]
  {m D d n h k A G : ℕ} {j₀ : J} {T : U → Tests v J m} {p : U → Fin m → v.F}
  {μ : U → ℝ} {η : Y → ℝ} {ι : Y → v.F} {a : U → ℝ} {b : Y → ℝ}

omit [Fintype U] [Fintype Y] [Fintype J] [DecidableEq J] in
theorem coeff (v : View) (hd : d ≤ v.len) (ξ : J → Word d) (hξ : ξ j₀ ≠ 0) :
    ∃ c : J → v.F, c j₀ ≠ 0 ∧ ∀ j z, phase (ξ j) (window d 0 (v.coord z)) = χ v.len (c j*z) := by
  choose c hc law using fun j => multiplier (F:=v.F) v.card v.coord hd (ξ j)
  exact ⟨c,hc j₀ hξ,law⟩

theorem Survival.weighted (H : Survival T p D j₀ a) (hi : Function.Injective ι)
    (hμ : Source μ h) (hη : Source η k) (ha : Weight a) (hb : Weight b)
    (hB : Budget n v.len h k A G) (hd : d ≤ v.len) (hs : Fintype.card J*m*D*m ≤ n^8)
    (ξ : J → Word d) (hξ : ξ j₀ ≠ 0) :
    |∑ x, ∑ y, μ x * η y * (a x * (∏ j, phase (ξ j) (values d (T x) (ι y) j)) * b y)| ≤
      1/(2:ℝ)^A := by
  obtain ⟨c,hc,law⟩ := coeff v hd ξ hξ
  choose i hsimp using H.exists_simple (c:=c) hc
  let u (x : U) (z : v.F) := ∏ j, phase (ξ j) (values d (T x) z j)
  have hm : Model v.len (Fintype.card J*m*D) a u (fun x => combine c (T x))
      (fun x => p x (i x)) :=
    ⟨fun x => combine_deg c (H.degree x),hsimp,
      fun x _ _ hz => combine_phase (T:=T x) (c:=c) (ξ:=ξ) law hz⟩
  have hJ : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨j₀⟩
  exact RatTest.weighted (F:=v.F) (s:=m) (d:=Fintype.card J*m*D) (u:=u)
    (K:=fun x => combine c (T x)) (pole:=fun x => p x (i x)) v.card hi hμ hη ha hb
      (fun x => joint_weight ξ (T x))
    hm (H.fiber_size i) hB (Nat.mul_pos (Nat.mul_pos hJ H.size) H.pos) H.size hs

end PolylogExtractors.Dense.Seed

end

/-! ## Arbitrary separate weights and retained inputs -/

section

namespace PolylogExtractors.Dense.Seed
open Binary RatTest Spectrum Polynomial Finset Classical Tables

variable {v : View} {U Y J : Type} [Fintype J] [DecidableEq J] [Fintype U] [Fintype Y]
  {m D d n h k A G : ℕ} {j₀ : J} {T : U → Tests v J m} {p : U → Fin m → v.F}
  {μ : U → ℝ} {η : Y → ℝ} {ι : Y → v.F} {a : U → ℝ}

omit [Fintype U] [Fintype J] [DecidableEq J] in
theorem Survival.restrict (H : Survival T p D j₀ a)
    {b : U → ℝ} (hb : ∀ x, b x ≠ 0 → a x ≠ 0) : Survival T p D j₀ b :=
  ⟨H.pos,H.size,H.degree,H.own,H.decode,H.distinct,fun x hx => H.survives x (hb x hx)⟩

theorem Survival.bias (H : Survival T p D j₀ a) (hi : Function.Injective ι)
    (hμ : Source μ h) (hη : Source η k) (ha : Weight a)
    (hB : Budget n v.len h k A G) (hd : d ≤ v.len) (hs : Fintype.card J*m*D*m ≤ n^8) :
    Bias (fun x y => μ x*η y*a x) (fun x y => values d (T x) (ι y)) j₀ (1/(2:ℝ)^A) := by
  intro ξ hn u b hu hb
  have h' := H.restrict (b:=fun x => a x * u x) (fun _ h' => left_ne_zero_of_mul h')
  have e := h'.weighted hi hμ hη (Amplify.weight_mul ha hu) hb hB hd hs ξ hn
  refine le_trans (le_of_eq ?_) e
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  unfold ψ
  ring

omit [DecidableEq J] in
theorem transfer {Z Z' : U → Y → Vec J d} {W : U → Y → ℝ} {ε : ℝ}
    (H : Bias W Z j₀ ε) (h : ∀ x y, W x y ≠ 0 → Z x y = Z' x y) :
    Bias W Z' j₀ ε := by
  intro ξ hn
  have e : (fun x y => W x y * ψ ξ (Z' x y)) = (fun x y => W x y * ψ ξ (Z x y)) := by
    funext x y
    by_cases hw : W x y = 0
    · simp [hw]
    rw [h x y hw]
  rw [e]
  exact H ξ hn

end PolylogExtractors.Dense.Seed

end

/-! ## Removing spurious poles from constant maps -/

section

namespace PolylogExtractors.Dense.RatTest
open Polynomial Finset Classical

namespace Term
variable {F : Type} [Field F] {k : Term F} {D : ℕ}

/-- A constant rational term must have denominator one. -/
@[expose] def Clean (k : Term F) := ∀ z, k.num = C z * k.den → k.den = 1
/-- Rewrite constant quotients over denominator one, leaving other terms unchanged. -/
@[expose] def clean (k : Term F) : Term F :=
  if e : ∃ z, k.num = C z*k.den then ⟨C e.choose,1,one_ne_zero⟩ else k

theorem cleaned (k : Term F) : k.clean.Clean := by
  simp only [clean]
  split
  · exact fun _ _ => rfl
  · rename_i he
    exact fun z h => (he ⟨z,h⟩).elim

theorem clean_deg (hd : k.Deg D) : k.clean.Deg D := by
  rw [clean]
  split
  · simp [Deg]
  · exact hd

theorem clean_regular {z : F} (hz : k.Regular z) : k.clean.Regular z := by
  rw [clean]
  split
  · simp [Regular]
  · exact hz

theorem clean_val {z : F} (hz : k.Regular z) : k.clean.val z = k.val z := by
  rw [clean]
  split
  · rename_i he
    let y := he.choose
    have ey : k.num = C y*k.den := he.choose_spec
    change eval z (C y)/eval z 1 = eval z k.num/eval z k.den
    rw [ey,eval_mul,eval_one,div_one,mul_div_cancel_right₀ _ hz]
  rfl

theorem Clean.plus (h : k.Clean) (c : F) : (k.plus c).Clean := by
  intro z hz
  refine h (z-c) ?_
  change k.num+C c*k.den=C z*k.den at hz
  rw [map_sub,sub_mul,eq_sub_iff_add_eq]
  exact hz

/-- The rational term is formally distinct from the translate X + x. -/
@[expose] def Differs (k : Term F) (x : F) := k.num ≠ (X+C x)*k.den

/-- Indices i where x+Pᵢ is a root of some nonzero numerator of k+Pⱼ. -/
@[expose] def hits {m : ℕ} (k : Term F) (x : F) (P : Fin m → F) : Finset (Fin m) :=
  univ.filter fun i => ∃ j,
    (k.plus (P j)).num ≠ 0 ∧ eval (x+P i) (k.plus (P j)).num = 0

theorem constant_hits {m : ℕ} {z : F} (P : Fin m → F) (x : F)
    (h : k.Clean) (hc : k.num = C z*k.den) : k.hits x P = ∅ := by
  refine eq_empty_of_forall_notMem fun i hi => ?_
  obtain ⟨j,hj,he⟩ := (mem_filter.mp hi).2
  have e : (k.plus (P j)).num = C (z+P j) := by
    simp only [Term.plus,hc,h z hc,mul_one,map_add]
  rw [e,eval_C] at he
  exact hj (by rw [e,he,map_zero])

end Term

end PolylogExtractors.Dense.RatTest

end

/-! # Moving the rational collision equation to a pole index -/

section

namespace PolylogExtractors.Dense.RatTest
open Polynomial Finset Classical

namespace Term

variable {F : Type} [Field F] [CharP F 2] {k : Term F} {D m L : ℕ} {x : F}

private theorem twice (p : F[X]) (x : F) : (p.comp (X+C x)).comp (X+C x) = p := by
  rw [comp_assoc, add_comp,X_comp,C_comp,add_assoc,← map_add,CharTwo.add_self_eq_zero,
    map_zero,add_zero,comp_X]

omit [CharP F 2] in
private theorem size (p : F[X]) (x : F) :
    (p.comp (X+C x)).natDegree ≤ p.natDegree := by
  rw [natDegree_comp,natDegree_X_add_C,mul_one]

theorem hits_bound {P : Fin m → F} (hs : Poles.Sparse D L P)
    (hd : k.Deg D) (hc : k.Clean) (hx : k.Differs x) : (k.hits x P).card ≤ L := by
  by_cases h : ∃ z, k.num = C z * k.den
  · obtain ⟨z,hz⟩ := h
    rw [constant_hits P x hc hz,card_empty]
    exact Nat.zero_le _
  let U := k.num.comp (X+C x)
  let W := k.den.comp (X+C x)
  have hw : W ≠ 0 := fun e => k.nz (by rw [← twice k.den x,show k.den.comp
    (X+C x) = 0 from e,zero_comp])
  have hu : ∀ z, U ≠ C z*W := by
    intro z hz
    apply h
    refine ⟨z,?_⟩
    have e := congrArg (fun p : F[X] => p.comp (X+C x)) hz
    simpa only [U,W,twice,C_mul_comp] using e
  have he : U ≠ X*W := by
    intro e
    apply hx
    have he' := congrArg (fun p : F[X] => p.comp (X+C x)) e
    simpa only [U,W,twice,mul_comp,X_comp] using he'
  refine le_trans (card_le_card ?_) (hs U W ((size ..).trans hd.1)
    ((size ..).trans hd.2) hw hu he)
  intro i hi
  obtain ⟨j,_,e⟩ := (mem_filter.mp hi).2
  refine mem_filter.mpr ⟨mem_univ _,j,?_⟩
  simp only [plus,eval_add,eval_mul,eval_C] at e
  simp only [U,W,eval_comp,eval_add,eval_X,eval_C,add_comm (P i) x]
  exact add_right_cancel (e.trans (CharTwo.add_self_eq_zero _).symm)

omit [CharP F 2] in
theorem Differs.few {Y : Type} {ι : Y → F} (hι : Function.Injective ι)
    (hd : k.Deg D) (hx : k.Differs x) {S : Finset Y}
    (he : ∀ y ∈ S, k.Regular (ι y) ∧ k.val (ι y) = x+ι y) : S.card ≤ D+1 := by
  rw [← card_image_of_injective _ hι]
  refine le_trans (card_le_degree_of_subset_roots (p:=k.num-(X+C x)*k.den) ?_)
    (natDegree_sub_le .. |>.trans (max_le (hd.1.trans (Nat.le_succ _))
      (natDegree_mul_le.trans ?_)))
  · intro u hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (show u ∈ S.image ι from hu)
    obtain ⟨h₁,h₂⟩ := he y hy
    rw [mem_roots (sub_ne_zero.mpr hx),IsRoot.def,eval_sub,eval_mul,eval_add,eval_X,eval_C,
      sub_eq_zero,add_comm]
    exact (div_eq_iff h₁).mp h₂
  rw [natDegree_X_add_C,add_comm]
  exact Nat.add_le_add_right hd.2 _

end Term

end PolylogExtractors.Dense.RatTest

end

/-! ## Selecting a pole outside every rival list -/

section

namespace PolylogExtractors.Dense.Seed
open Binary RatTest Spectrum Polynomial Finset Classical Tables

variable {v : View} {U I : Type} [Fintype I] {m D L : ℕ}
  {p : U → Fin m → v.F} {r : U → Tests v I m} {a : U → ℝ}

/-- Add the distinguished linear denominators at `none` to the rival tests. -/
@[expose] def trial (p : U → Fin m → v.F) (r : U → Tests v I m)
    (x : U) : Tests v (Option I) m
  | none, k => Term.linear (p x k)
  | some j, k => r x j k

theorem avoid (hD : 1 ≤ D) (hm : Fintype.card I * L < m)
    (hr : ∀ x j i, (r x j i).Deg D) (hx : ∀ i, Function.Injective (fun x => p x i))
    (hp : ∀ x, Function.Injective (p x))
    (hh : ∀ x, a x ≠ 0 → ∀ j, (univ.filter fun i => ∃ k, (r x j k).num ≠ 0 ∧
      eval (p x i) (r x j k).num = 0).card ≤ L) :
    Survival (trial p r) p D none a := by
  refine ⟨hD,by omega,?_,fun _ _ => rfl,hx,hp,?_⟩
  · rintro x (_|j) i
    · exact Term.linear_deg hD _
    · exact hr _ _ _
  intro x ha
  let S (j : I) := univ.filter fun i => ∃ k, (r x j k).num ≠ 0 ∧
    eval (p x i) (r x j k).num = 0
  have small : (univ.biUnion S).card < (univ : Finset (Fin m)).card := by
    refine lt_of_le_of_lt (card_biUnion_le.trans (sum_le_sum fun j _ => hh x ha j)) ?_
    simpa using hm
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨i,?_⟩
  rintro (_|j) hj k
  · exact (hj rfl).elim
  change (r x j k).num = 0 ∨ _
  exact or_iff_not_imp_left.mpr fun h₁ h₂ =>
    hi (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,k,h₁,h₂⟩⟩)

theorem sparse {P : Fin m → v.F} (hD : 1 ≤ D) (hm : Fintype.card I * L < m)
    (hP : Function.Injective P) (hs : Poles.Sparse D L P)
    {e : U → v.F} (he : Function.Injective e) {k : U → I → Term v.F}
    (hk : ∀ x j, (k x j).Deg D) (hc : ∀ x j, (k x j).Clean)
    (hd : ∀ x, a x ≠ 0 → ∀ j, (k x j).Differs (e x)) :
    Survival (trial (fun x i => e x+P i) (fun x j i => (k x j).plus (P i)))
      (fun x i => e x+P i) D none a := by
  refine avoid hD hm (fun x j i => Term.plus_deg (hk x j) _)
    (fun i _ _ h => he (add_right_cancel h)) (fun x _ _ h => hP (add_left_cancel h)) ?_
  exact fun x hx j => Term.hits_bound hs (hk x j) (hc x j) (hd x hx j)

end PolylogExtractors.Dense.Seed

end

/-! ## Localizing separate products to an observation class -/

section

namespace PolylogExtractors.Dense.Spectrum
open Finset Classical Tables

variable {X Y I J : Type} [Fintype X] [Fintype Y]
  {d w : ℕ} {P : I → X → Y → Prop} {S : Set Y}
  {W : X → Y → ℝ} {ε : ℝ}

theorem filter_set (h : ∀ i, Level (P i) S w) (s : Finset I)
    (hs : ∀ x y, y ∉ S → W x y = 0) (H : Rect W ε) (he : 0 ≤ ε) :
    Rect (fun x y => if ∀ i ∈ s, P i x y then W x y else 0) (2^(s.card*w)*ε) := by
  induction s using Finset.induction_on with
  | empty => simpa using H
  | insert i s hi ih =>
    have g := (h i).rect (W:=fun x y => if ∀ k ∈ s, P k x y then W x y else 0)
      (fun x y hy => by simp [hs x y hy]) ih (by positivity)
    have e : (fun x y => if ∀ k ∈ insert i s, P k x y then W x y else (0:ℝ)) =
        (fun x y => if P i x y then (if ∀ k ∈ s, P k x y then W x y else 0) else 0) := by
      funext x y
      by_cases hp : P i x y <;> simp [hp]
    rw [e,card_insert_of_notMem hi,add_mul,one_mul,pow_add,mul_comm _ (2^w),mul_assoc]
    exact g

variable [Fintype I] [Fintype J] {j : J} {Z : X → Y → Vec J d} {ε' : ℝ}

omit [Fintype I] in
theorem Bias.mono (H : Bias W Z j ε) (he : ε ≤ ε') : Bias W Z j ε' :=
  fun ξ hξ u v hu hv => (H ξ hξ u v hu hv).trans he

theorem Bias.factors (H : Bias W Z j ε) (he : 0 ≤ ε)
    (h : ∀ i, Level (P i) S w) (hs : ∀ x y, y ∉ S → W x y = 0) :
    Bias (fun x y => if ∀ i, P i x y then W x y else 0) Z j (2^(Fintype.card I*w)*ε) := by
  intro ξ hξ
  have g := filter_set h univ (W:=fun x y => W x y * ψ ξ (Z x y))
    (fun x y hy => by simp [hs x y hy]) (H ξ hξ) he
  simpa [ite_mul] using g

omit [Fintype I] in
theorem Bias.near (H : Bias W Z j ε) {W' : X → Y → ℝ}
    (h : ∑ x, ∑ y, |W' x y - W x y| ≤ ε') : Bias W' Z j (ε+ε') := by
  intro ξ hξ u v hu hv
  let E (x : X) (y : Y) := u x*v y*ψ ξ (Z x y)*(W' x y-W x y)
  have e (x y) : u x*v y*(W' x y*ψ ξ (Z x y)) =
      u x*v y*(W x y*ψ ξ (Z x y)) + E x y := by unfold E;ring
  simp only [e,sum_add_distrib]
  refine (abs_add_le _ _).trans (add_le_add (H ξ hξ u v hu hv) ?_)
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ h)
  refine sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  unfold E
  rw [abs_mul,abs_mul,abs_phase,mul_one,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_of_le_one_left (abs_nonneg _) (hu x)).trans (hv y))

end PolylogExtractors.Dense.Spectrum

end

/-! ## The distinctness gate costs only the roots of nonidentities -/

section

namespace PolylogExtractors.Dense.Seed
open Binary RatTest Spectrum Polynomial Finset Classical Tables

variable {v : View} {U Y I : Type} [Fintype I] [Fintype U] [Fintype Y]
  {D h k : ℕ} {e : U → v.F} {ι : Y → v.F} {f : U → Y → I → v.F}
  {K : U → I → Term v.F} {μ : U → ℝ} {η : Y → ℝ}

/-- Indicator that every rival term differs formally from X + e(x). -/
@[expose] def active (e : U → v.F) (K : U → I → Term v.F) (x : U) : ℝ :=
  if ∀ j, (K x j).Differs (e x) then 1 else 0

/-- Every rival value differs from the distinguished sum at this input pair. -/
@[expose] def gate (e : U → v.F) (ι : Y → v.F) (f : U → Y → I → v.F) (x : U) (y : Y) :=
  ∀ j, f x y j ≠ e x + ι y

/-- Clean rational terms of degree ≤D representing rival values without poles on η's support. -/
structure Chart (D : ℕ) (K : U → I → Term v.F) (f : U → Y → I → v.F)
    (ι : Y → v.F) (η : Y → ℝ) : Prop where
  degree : ∀ x j, (K x j).Deg D
  clean : ∀ x j, (K x j).Clean
  law : ∀ x j y, η y ≠ 0 → (K x j).Regular (ι y) ∧ (K x j).val (ι y) = f x y j

omit [Fintype U] [Fintype Y] [Fintype I] in
theorem Chart.live (H : Chart D K f ι η) {x : U} {y : Y} (hy : η y ≠ 0)
    (hg : gate e ι f x y) : ∀ j, (K x j).Differs (e x) := by
  intro j h
  apply hg j
  obtain ⟨hz,hv⟩ := H.law x j y hy
  rw [← hv,Term.val,h,eval_mul,eval_add,eval_X,eval_C,mul_div_cancel_right₀ _ hz,add_comm]

omit [Fintype U] in
theorem Chart.failures (H : Chart D K f ι η) (hi : Function.Injective ι)
    {x : U} (ha : ∀ j, (K x j).Differs (e x)) :
    (univ.filter fun y => η y ≠ 0 ∧ ¬gate e ι f x y).card ≤ Fintype.card I*(D+1) := by
  let A (i : I) := univ.filter fun y => η y ≠ 0 ∧ f x y i = e x + ι y
  have hA (i) : (A i).card ≤ D+1 := by
    refine (ha i).few hi (H.degree x i) ?_
    intro y hy
    obtain ⟨h,h'⟩ := (mem_filter.mp hy).2
    obtain ⟨a,b⟩ := H.law x i y h
    exact ⟨a,b.trans h'⟩
  refine le_trans (card_le_card (t:=univ.biUnion A) ?_) (card_biUnion_le.trans ?_)
  · intro y hy
    obtain ⟨h,h'⟩ := (mem_filter.mp hy).2
    unfold gate at h'
    push Not at h'
    obtain ⟨i,e'⟩ := h'
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,h,e'⟩⟩
  exact (sum_le_sum fun i (_ : i ∈ (univ:Finset I)) => hA i).trans (by simp)

end PolylogExtractors.Dense.Seed

end

/-! ## The cost of dropping the coincidence tests -/

section

namespace PolylogExtractors.Dense.Seed
open Binary RatTest Spectrum Polynomial Finset Classical Tables

variable {v : View} {U Y I : Type} [Fintype I] [Fintype U] [Fintype Y]
  {D h k : ℕ} {e : U → v.F} {ι : Y → v.F} {f : U → Y → I → v.F}
  {K : U → I → Term v.F} {μ : U → ℝ} {η : Y → ℝ}

theorem Chart.cost (H : Chart D K f ι η) (hi : Function.Injective ι)
    (hμ : Source μ h) (hη : Source η k) :
    ∑ x, ∑ y, |(if gate e ι f x y then μ x * η y else 0) - μ x * η y * active e K x| ≤
      (Fintype.card I:ℝ) * ((D:ℝ)+1) / 2^k := by
  let r := (Fintype.card I:ℝ)*((D:ℝ)+1) / 2^k
  have he : (∑ x, μ x*r) = r := by rw [← sum_mul,hμ.2.1,one_mul]
  refine le_trans ?_ he.le
  refine sum_le_sum fun x _ => ?_
  by_cases hx : ∀ j, (K x j).Differs (e x)
  · let S := univ.filter fun y => η y ≠ 0 ∧ ¬ gate e ι f x y
    refine le_trans (b:=∑ _ ∈ S, μ x * (1/2^k)) ?_ ?_
    · unfold S
      rw [sum_filter]
      refine sum_le_sum fun y _ => ?_
      rw [active,ite_eq_left hx,mul_one]
      by_cases hg : gate e ι f x y
      · simp [hg]
      by_cases hy : η y = 0
      · simp [hy]
      rw [ite_eq_right hg,ite_eq_left (show η y ≠ 0 ∧ ¬gate e ι f x y from ⟨hy,
        hg⟩),zero_sub,abs_neg,
        abs_of_nonneg (mul_nonneg (hμ.1 x) (hη.1 y))]
      exact mul_le_mul_of_nonneg_left (hη.2.2 y) (hμ.1 x)
    rw [sum_const,nsmul_eq_mul,mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hμ.1 x)
    unfold r
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (by exact_mod_cast H.failures hi hx) (by positivity)
  have hr : 0 ≤ r := by unfold r; positivity
  refine le_trans (le_of_eq (sum_eq_zero fun y _ => ?_)) (mul_nonneg (hμ.1 x) hr)
  rw [active,ite_eq_right hx,mul_zero,sub_zero]
  by_cases hy : η y = 0
  · simp [hy]
  simp [show ¬gate e ι f x y from fun hg => hx (H.live hy hg)]

end PolylogExtractors.Dense.Seed

end

/-! ## The high moment bound on a rational part -/

section

namespace PolylogExtractors.Dense.Seed
open Binary RatTest Spectrum Polynomial Finset Classical Tables

variable {v : View} {U Y I : Type} [Fintype I] [Fintype U] [Fintype Y]
  {D h k : ℕ} {e : U → v.F} {ι : Y → v.F} {f : U → Y → I → v.F}
  {K : U → I → Term v.F} {μ : U → ℝ} {η : Y → ℝ}
variable {d n G A m L : ℕ}

/-- Place the distinguished word at `none` and rival words at `some` indices. -/
@[expose] def pack {I : Type} (u : Word d) (w : I → Word d) : Vec (Option I) d
  | none => u
  | some j => w j

/-- Binary prefix of the sum of reciprocals of z + Pᵢ. -/
@[expose] def readout (d : ℕ) (P : Fin m → v.F) (z : v.F) :=
  raw v d (fun i => z+P i)

/-- Collect the reciprocal outputs for the distinguished sum and all rival arguments. -/
@[expose] def record (d : ℕ) (P : Fin m → v.F) (e : U → v.F) (ι : Y → v.F)
    (f : U → Y → I → v.F) (x : U) (y : Y) :=
  pack (readout d P (e x+ι y)) (fun j => readout d P (f x y j))

omit [Fintype U] [Fintype I] [Fintype Y] in
theorem Chart.agree (H : Chart D K f ι η) (P : Fin m → v.F) (x : U) (y : Y) (hy : η y ≠ 0) :
    values d (trial (fun x i => e x+P i) (fun x j i => (K x j).plus (P i)) x) (ι y) =
      record d P e ι f x y := by
  funext j
  cases j with
  | none =>
    simp only [record,pack,readout,values,trial,Term.linear_val,add_left_comm,add_assoc]
  | some j =>
    obtain ⟨hr,he⟩ := H.law x j y hy
    simp only [record,pack,readout,values,trial,Term.plus_val hr,he]

theorem Chart.rational [DecidableEq I] (H : Chart D K f ι η) (hi : Function.Injective ι)
    (hx : Function.Injective e) (hμ : Source μ h) (hη : Source η k)
    {P : Fin m → v.F} (hP : Function.Injective P) (hS : Poles.Sparse D L P)
    (hD : 1 ≤ D) (hm : Fintype.card I * L < m)
    (hB : Budget n v.len h k A G) (hd : d ≤ v.len)
    (hs : (Fintype.card I+1)*m*D*m ≤ n^8) :
    Bias (fun x y => if gate e ι f x y then μ x*η y else 0)
      (record d P e ι f) none (1/(2:ℝ)^A + Fintype.card I*((D:ℝ)+1)/2^k) := by
  have ha : Weight (active e K) := fun _ => by unfold active;split <;> simp
  have h0 : ∀ x, active e K x ≠ 0 → ∀ j, (K x j).Differs (e x) := by
    intro x hx'
    by_contra hn
    exact hx' (by rw [active,ite_eq_right hn])
  have q := sparse hD hm hP hS hx H.degree H.clean h0
  refine Bias.near ?_ (H.cost hi hμ hη)
  refine transfer (q.bias hi hμ hη ha hB hd (by rwa [Fintype.card_option])) ?_
  intro x y hxy
  exact H.agree P x y (fun hz => hxy (by rw [hz,mul_zero,zero_mul]))

end PolylogExtractors.Dense.Seed

end

/-! ## Complete tests whose input lines have distinct intercepts -/

section

namespace PolylogExtractors.Dense.Seed
open Binary RatTest Spectrum Polynomial Finset Classical Tables

variable {v : View} {U Y I : Type} [Fintype I] [Fintype U] [Fintype Y] [DecidableEq I]
  {h₀ k n G A m d : ℕ} {ι : Y → v.F} {p : U → Fin m → v.F} {q : U → I → Fin m → v.F}
  {μ : U → ℝ} {η : Y → ℝ} {ok : U → Prop} [DecidablePred ok]

/-- Use linear denominators for both the distinguished poles and the rival lists. -/
@[expose] def straight (p : U → Fin m → v.F) (q : U → I → Fin m → v.F)
    (x : U) : Tests v (Option I) m :=
  trial p (fun u j i => Term.linear (q u j i)) x

omit [Fintype U] [Fintype I] [DecidableEq I] in
private theorem straight_survival (hm : 1 ≤ m)
    (hx : ∀ i, Function.Injective (fun x => p x i)) (hp : ∀ x, Function.Injective (p x))
    (h : ∀ x, ok x → ∃ i, ∀ j l, p x i ≠ q x j l) :
    Survival (straight p q) p 1 none (fun x => if ok x then 1 else 0) := by
  refine ⟨le_rfl, hm,?_,fun _ _ => rfl,hx,hp,?_⟩
  · rintro x (_|j) i <;> exact Term.linear_deg le_rfl _
  intro x h'
  obtain ⟨i,hi⟩ := h x (by_contra fun he => h' (ite_eq_right he))
  refine ⟨i,?_⟩
  rintro (_|j) hj l
  · exact (hj rfl).elim
  right
  change eval (p x i) (X-C (q x j l)) ≠ 0
  rw [eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr (hi j l)

theorem straight_bias (hm : 1 ≤ m)
    (hx : ∀ i, Function.Injective (fun x => p x i)) (hp : ∀ x, Function.Injective (p x))
    (h : ∀ x, ok x → ∃ i, ∀ j l, p x i ≠ q x j l) (hi : Function.Injective ι)
    (hμ : Source μ h₀) (hη : Source η k)
    (hB : Budget n v.len h₀ k A G) (hd : d ≤ v.len) (hs : (Fintype.card I+1)*m*m ≤ n^8) :
    Bias (fun x y => if ok x then μ x * η y else 0)
      (fun x y => pack (raw v d (fun i => ι y+p x i))
        (fun j => raw v d (fun i => ι y+q x j i))) none (1/(2:ℝ)^A) := by
  have hs' : Fintype.card (Option I)*m*1*m ≤ n^8 := by rwa [Fintype.card_option,mul_one]
  have hl := (straight_survival hm hx hp h).bias hi hμ hη (fun x => by dsimp only; split <;> simp)
    hB hd hs'
  have hw : (fun x y => if ok x then μ x * η y else (0:ℝ)) =
      (fun x y => μ x * η y * if ok x then (1:ℝ) else 0) := by
    funext x y; split <;> simp
  rw [hw]
  refine transfer hl ?_
  intro x y _
  funext j
  cases j <;> simp only [values,straight,trial,pack,Term.linear_val]

end PolylogExtractors.Dense.Seed

end
