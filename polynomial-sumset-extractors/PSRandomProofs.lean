module

public import PSRandom
import PSPrefixIndependent
import PSRare
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.FieldTheory.Finiteness

/-! Simultaneous bounds for collisions on coordinate suffixes of a random polynomial. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n d h t b : ℕ}

private theorem rare_of_three {α : Type} [Fintype α] {P Q R E : α → Prop}
    (hp : Rare P (b + 2)) (hq : Rare Q (b + 2)) (hr : Rare R (b + 2))
    (cover : ∀ x, E x → P x ∨ Q x ∨ R x) : Rare E b := by
  let test (i : Option Bool) := match i with
    | none => P
    | some false => Q
    | some true => R
  apply rare_cover test (k := b + 2)
  · intro x hx
    rcases cover x hx with h | h | h
    · exact ⟨none, h⟩
    · exact ⟨some false, h⟩
    · exact ⟨some true, h⟩
  · rintro (_ | (_ | _))
    · exact hp
    · exact hq
    · exact hr
  · rw [pow_add, Nat.mul_comm (2 ^ b)]
    exact Nat.mul_le_mul_right _ (by decide)

/-- A common affine equation for each row places the successful inputs in a translate
of the matrix kernel on the free coordinates. -/
private theorem collision_card_le (hc : SuffixCoefficientTests) (hd : 2 ≤ d)
    (f : Coeff n (d + 1)) (S T : Finset (Fin n)) (hT : T.card = 8 * t)
    (z : Fin 6 → V n) (W : Finset (Finset (Fin n))) (hW : W ⊆ S.powersetCard (d - 1))
    (rank : 5 * t ≤ (suffixPolarMatrix f S z W T).rank) (a : V n) :
    ((inputCube T a).filter fun x =>
      ∀ j, z j ∈ collisionShifts (eval f) S x).card ≤ 2 ^ (3 * t) := by
  let X := (inputCube T a).filter fun x => ∀ j, z j ∈ collisionShifts (eval f) S x
  change X.card ≤ _
  rcases X.eq_empty_or_nonempty with empty | ⟨y, hy⟩
  · simp [empty]
  have outside (x : V n) (hx : x ∈ X) (i : Fin n) (hi : i ∉ T) : x i = a i :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2 i hi
  let M := suffixPolarMatrix f S z W T
  have diff (x : V n) (hx : x ∈ X) :
      (fun i : ↥T => x i.val - y i.val) ∈ M.mulVecLin.ker := by
    rw [LinearMap.mem_ker]
    funext r
    let L := suffixPolar f S r.2.val (z r.1)
    obtain ⟨c, eqn⟩ := ((hc n d hd f).2 S).2 (z r.1) r.2.val (hW r.2.property)
    have row (v : V n) (hv : v ∈ X) : ∑ i, L i * v i = c :=
      eqn v ((Finset.mem_filter.mp hv).2 r.1)
    change ∑ i : ↥T, L i.val * (x i.val - y i.val) = 0
    calc
      _ = ∑ i ∈ T, L i * (x i - y i) :=
        Finset.sum_coe_sort T (fun i => L i * (x i - y i))
      _ = ∑ i, L i * (x i - y i) := by
        apply Finset.sum_subset (Finset.subset_univ T)
        intro i _ hi
        rw [outside x hx i hi, outside y hy i hi, sub_self, mul_zero]
      _ = 0 := by simp only [mul_sub, Finset.sum_sub_distrib, row x hx, row y hy, sub_self]
  let encode (x : ↥X) : M.mulVecLin.ker := ⟨_, diff x.val x.property⟩
  have inj : Function.Injective encode := by
    intro x v e
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ T
    · have eq := congrArg (fun u : M.mulVecLin.ker => u.val ⟨i, hi⟩) e
      exact sub_left_inj.mp eq
    · rw [outside _ x.property i hi, outside _ v.property i hi]
  have dim := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
    hT] at dim
  change 5 * t ≤ M.rank at rank
  have card := Nat.card_le_card_of_injective encode inj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Module.natCard_eq_pow_finrank (K := F),
    Nat.card_eq_fintype_card, ZMod.card] at card
  exact card.trans (Nat.pow_le_pow_right (by decide) (by omega))

private abbrev PrefixFamily (S : Finset (Fin n)) (h : ℕ) :=
  {z : Fin h → V n // (∀ j, ∀ i ∈ S, z j i = 0) ∧ LinearIndependent F z}

private theorem prefix_family_card (S : Finset (Fin n)) (h : ℕ) :
    Fintype.card (PrefixFamily S h) ≤ 2 ^ ((n - S.card) * h) := by
  let restrict (z : PrefixFamily S h) (j : Fin h) (i : ↥(Sᶜ)) := z.val j i.val
  have inj : Function.Injective restrict := by
    intro z w e
    apply Subtype.ext
    funext j i
    by_cases hi : i ∈ S
    · rw [z.property.1 j i hi, w.property.1 j i hi]
    · exact congrFun (congrFun e j) ⟨i, Finset.mem_compl.mpr hi⟩
  refine (Fintype.card_le_of_injective restrict inj).trans_eq ?_
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Finset.card_compl,
    Fintype.card_fin, Fintype.card_fin, ZMod.card, pow_mul]

private theorem kernel_zero (S : Finset (Fin n)) (f : Coeff n (d + 1))
    (z : Fin h → V n) (hz : ∀ j, z j ∈ suffixKernel f S) :
    ∀ j, ∀ i ∈ S, z j i = 0 := fun j => (Finset.mem_filter.mp (hz j)).2.1

private theorem rare_kernel_test (hs : ShiftCoefficientCount) (hd : 2 ≤ d)
    (S : Finset (Fin n)) (z : PrefixFamily S h) :
    Rare (fun f : Coeff n (d + 1) => ∀ j, z.val j ∈ suffixKernel f S)
      (h * S.card.choose d) := by
  obtain ⟨_, _, _, count⟩ := hs n d h hd S z.val z.property.1 z.property.2
  have eq := count ∅ (Finset.empty_subset _) ∅ (Finset.empty_subset _) (by simp) 0
  simp only [Finset.card_empty, Nat.mul_zero, Nat.add_zero] at eq
  apply rare_of_imp (le := le_rfl) eq.le
  intro f hf
  refine ⟨hf, ?_⟩
  ext r
  exact Finset.notMem_empty r.2.val r.2.property |>.elim

private abbrev CoordinateSets (n t : ℕ) :=
  ↥(Finset.powersetCard t (Finset.univ : Finset (Fin n)))

private theorem coordinate_sets_card (n t : ℕ) : Fintype.card (CoordinateSets n t) ≤ n ^ t := by
  unfold CoordinateSets
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]
  exact Nat.choose_le_pow n t

/-- Absence of a top monomial through `i` puts the unit shift at `i` in the kernel
for the suffix with `i` removed. -/
private theorem rare_missing_variable (hs : ShiftCoefficientCount) (hd : 2 ≤ d)
    (S : Finset (Fin n)) (i : Fin n) :
    Rare (fun f : Coeff n (d + 1) =>
      ∀ J ∈ (S.erase i).powersetCard d, suffixTopCoeff f (insert i J) = 0)
      ((S.card - 1).choose d) := by
  let z : Fin 1 → V n := fun _ => Pi.single i 1
  have zero : ∀ j, ∀ k ∈ S.erase i, z j k = 0 :=
    fun _ _ hk => Pi.single_eq_of_ne (Finset.mem_erase.mp hk).1 1
  have lin : LinearIndependent F z := by
    rw [linearIndependent_unique_iff]
    intro e
    have eq := congrFun e i
    simp [z] at eq
  apply rare_of_imp (rare_kernel_test hs hd (S.erase i) ⟨z, zero, lin⟩)
  · intro f hf j
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, zero j, ?_⟩
    intro J hJ
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = i
    · rw [hk, hf J hJ, zero_mul]
    · exact mul_eq_zero_of_right _ (show z j k = 0 from Pi.single_eq_of_ne hk 1)
  · rw [one_mul]
    exact Nat.choose_le_choose d Finset.pred_card_le_card_erase

private theorem rare_suffix_failure (hc : SuffixCoefficientTests) (hs : ShiftCoefficientCount)
    (hd : 2 ≤ d) (ht : 100 ≤ t) (hn : 8 * t ≤ n)
    (terms : t * (t / 100) ≤ (t - 1).choose d)
    (cost : n ^ (9 * t) * 2 ^ b ≤ 2 ^ (t * (t / 100))) :
    Rare (fun f : Coeff n (d + 1) => ¬ SuffixDependence t (eval f)) b := by
  apply rare_cover (k := (t - 1).choose d)
    (fun p : CoordinateSets n t × Fin n => fun f : Coeff n (d + 1) =>
      ∀ J ∈ (p.1.val.erase p.2).powersetCard d, suffixTopCoeff f (insert p.2 J) = 0)
  · intro f fail
    by_contra no_missing
    apply fail
    apply (hc n d hd f).1 t
    intro S hS i _
    by_contra! missing
    let s : CoordinateSets n t := ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩⟩
    exact no_missing ⟨(s, i), missing⟩
  · rintro ⟨S, i⟩
    have bound := rare_missing_variable hs hd S.val i
    rw [(Finset.mem_powersetCard.mp S.property).2] at bound
    exact bound
  · rw [Fintype.card_prod, Fintype.card_fin]
    have size : Fintype.card (CoordinateSets n t) * n ≤ n ^ (9 * t) := by
      refine (Nat.mul_le_mul_right n (coordinate_sets_card n t)).trans ?_
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    exact (Nat.mul_le_mul_right _ size).trans (cost.trans (Nat.pow_le_pow_right (by decide) terms))

private theorem rare_large_kernel (hs : ShiftCoefficientCount) (hd : 2 ≤ d)
    (S : Finset (Fin n)) (q : n ≤ S.card.choose d) (h : ℕ) :
    Rare (fun f : Coeff n (d + 1) => 2 ^ h < (suffixKernel f S).card) (S.card * h) := by
  apply rare_cover (k := h * S.card.choose d)
    (fun z : PrefixFamily S h => fun f : Coeff n (d + 1) => ∀ j, z.val j ∈ suffixKernel f S)
  · intro f hf
    obtain ⟨z, hz, lin⟩ := exists_independent_of_card_gt_pow (h := h) _
      (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.sub_le h 1)) hf)
    exact ⟨⟨z, kernel_zero S f z hz, lin⟩, hz⟩
  · exact rare_kernel_test hs hd S
  · refine (Nat.mul_le_mul_right _ (prefix_family_card S h)).trans ?_
    have le : S.card ≤ n := by simpa using S.card_le_univ
    rw [← pow_add, ← Nat.add_mul, Nat.sub_add_cancel le, Nat.mul_comm h]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right h q)

private def LargeCollisionFiber (t : ℕ) (S T : Finset (Fin n)) (z : Fin 6 → V n)
    (f : Coeff n (d + 1)) : Prop :=
  ∃ a : V n, 2 ^ (3 * t) < ((inputCube T a).filter fun x =>
    ∀ j, z j ∈ collisionShifts (eval f) S x).card

private theorem small_rank_count (hr : PolarRankTail) (ht : 6 ≤ t)
    (α β : Type) [Fintype α] [Fintype β] (hw : Fintype.card α = 6 * t)
    (hu : 7 * t ≤ Fintype.card β + 6) :
    Nat.card {M : Matrix α β F // M.rank < 5 * t} * 2 ^ (t * (t - 6)) ≤
      2 ^ (Fintype.card α * Fintype.card β) := by
  have tail := hr t ht α β hw hu
  unfold Rare at tail
  refine tail.trans_eq ?_
  rw [Fintype.card_congr Matrix.of.symm, Fintype.card_fun, Fintype.card_fun,
    ZMod.card, ← pow_mul, Nat.mul_comm (Fintype.card β)]

/-- For six fixed shifts, the polar matrix needs high rank on just the columns
outside their pivots. This one condition controls all exterior assignments. -/
private theorem rare_fixed_shifts (hc : SuffixCoefficientTests) (hs : ShiftCoefficientCount)
    (hr : PolarRankTail) (hd : 2 ≤ d) (ht : 6 ≤ t)
    (S T : Finset (Fin n)) (hS : S.card = t) (hT : T.card = 8 * t)
    (terms : t ≤ t.choose (d - 1)) (z : PrefixFamily S 6) :
    Rare (fun f : Coeff n (d + 1) =>
      (∀ j, z.val j ∈ suffixKernel f S) ∧ LargeCollisionFiber t S T z.val f)
      (6 * S.card.choose d + t * (t - 6)) := by
  have enough : t ≤ (S.powersetCard (d - 1)).card := by
    rw [Finset.card_powersetCard, hS]
    exact terms
  obtain ⟨W, hW, hw⟩ := Finset.exists_subset_card_eq enough
  obtain ⟨P, _, hp, count⟩ := hs n d 6 hd S z.val z.property.1 z.property.2
  let U := (T \ S) \ P
  have hu : 7 * t ≤ U.card + 6 := by
    have h₁ : T.card ≤ (T \ S).card + S.card := Finset.card_le_card_sdiff_add_card
    have h₂ : (T \ S).card ≤ U.card + P.card := Finset.card_le_card_sdiff_add_card
    omega
  have hUT : U ⊆ T := Finset.sdiff_subset.trans Finset.sdiff_subset
  have hUS : U ⊆ Sᶜ := fun _ hi =>
    Finset.mem_compl.mpr (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2
  have hUP : Disjoint U P :=
    Finset.disjoint_left.mpr fun _ hi => (Finset.mem_sdiff.mp hi).2
  apply rare_cover (k := 6 * S.card.choose d + 6 * W.card * U.card)
    (fun M : {M : Matrix (Fin 6 × ↥W) ↥U F // M.rank < 5 * t} =>
      fun f : Coeff n (d + 1) =>
        (∀ j, z.val j ∈ suffixKernel f S) ∧ suffixPolarMatrix f S z.val W U = M.val)
  · rintro f ⟨kernel, a, large⟩
    refine ⟨⟨suffixPolarMatrix f S z.val W U, ?_⟩, kernel, rfl⟩
    apply lt_of_not_ge
    intro rank
    have sub := (suffixPolarMatrix f S z.val W T).rank_submatrix_le id
      (fun i : ↥U => (⟨i.val, hUT i.property⟩ : ↥T))
    exact large.not_ge (collision_card_le hc hd f S T hT z.val W hW (rank.trans sub) a)
  · intro M
    exact (count W hW U hUS hUP M.val).le
  · rw [pow_add, pow_add 2 _ (6 * W.card * U.card), Nat.mul_left_comm]
    have bound := small_rank_count hr ht (Fin 6 × ↥W) ↥U (by simp [hw]) (by simpa using hu)
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_coe, Fintype.card_coe] at bound
    exact Nat.mul_le_mul_left _ bound

private theorem rare_collision_fibers (hc : SuffixCoefficientTests) (hs : ShiftCoefficientCount)
    (hr : PolarRankTail) (hd : 2 ≤ d) (ht : 100 ≤ t)
    (S T : Finset (Fin n)) (hS : S.card = t) (hT : T.card = 8 * t)
    (q : n ≤ t.choose d) (terms : t ≤ t.choose (d - 1)) :
    Rare (fun f : Coeff n (d + 1) => ∃ z : PrefixFamily S 6,
      (∀ j, z.val j ∈ suffixKernel f S) ∧ LargeCollisionFiber t S T z.val f)
      (t * (t / 100)) := by
  refine rare_exists (rare_fixed_shifts hc hs hr hd (by omega) S T hS hT terms) ?_
  refine (Nat.mul_le_mul_right _ (prefix_family_card S 6)).trans ?_
  rw [← pow_add, hS]
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left t (by omega))

private theorem rare_some_kernel (hs : ShiftCoefficientCount) (hd : 2 ≤ d) (hn : 0 < n)
    (q : n ≤ t.choose d) (cost : n ^ (9 * t) * 2 ^ b ≤ 2 ^ (t * (t / 100))) :
    Rare (fun f : Coeff n (d + 1) => ∃ S : CoordinateSets n t,
      2 ^ (t / 100) < (suffixKernel f S.val).card) b := by
  apply rare_exists (k := t * (t / 100))
  · intro S
    have hS := (Finset.mem_powersetCard.mp S.property).2
    have bound := rare_large_kernel hs hd S.val (by rwa [hS]) (t / 100)
    rw [hS] at bound
    exact bound
  · refine (Nat.mul_le_mul_right _ ((coordinate_sets_card n t).trans ?_)).trans cost
    exact Nat.pow_le_pow_right hn (by omega)

private theorem rare_some_fiber (hc : SuffixCoefficientTests) (hs : ShiftCoefficientCount)
    (hr : PolarRankTail) (hd : 2 ≤ d) (ht : 100 ≤ t)
    (q : n ≤ t.choose d) (terms : t ≤ t.choose (d - 1))
    (cost : n ^ (9 * t) * 2 ^ b ≤ 2 ^ (t * (t / 100))) :
    Rare (fun f : Coeff n (d + 1) => ∃ p : CoordinateSets n t × CoordinateSets n (8 * t),
      ∃ z : PrefixFamily p.1.val 6, (∀ j, z.val j ∈ suffixKernel f p.1.val) ∧
        LargeCollisionFiber t p.1.val p.2.val z.val f) b := by
  apply rare_exists (k := t * (t / 100))
  · rintro ⟨S, T⟩
    exact rare_collision_fibers hc hs hr hd ht S.val T.val
      (Finset.mem_powersetCard.mp S.property).2 (Finset.mem_powersetCard.mp T.property).2 q terms
  · rw [Fintype.card_prod]
    have size := Nat.mul_le_mul (coordinate_sets_card n t) (coordinate_sets_card n (8 * t))
    rw [← pow_add, show t + 8 * t = 9 * t by omega] at size
    exact (Nat.mul_le_mul_right _ size).trans cost

/-- At the rounded cut, dependence and the six-shift bound hold simultaneously
with failure probability at most `2^(-⌊G²/400⌋)` for large enough `n`. -/
theorem typical_adaptive_restrictions (hc : SuffixCoefficientTests) (hs : ShiftCoefficientCount)
    (hr : PolarRankTail) (ha : AdaptiveRestrictionScale) : TypicalAdaptiveRestrictions := by
  intro d hd
  obtain ⟨N, scale⟩ := ha d hd
  refine ⟨N, ?_⟩
  intro n hn G lower upper
  let t := G + d
  obtain ⟨ht, size, q, terms, top, cost⟩ := scale n hn G lower upper
  refine ⟨size, ?_⟩
  apply rare_of_three (rare_suffix_failure hc hs hd ht size top cost)
    (rare_some_kernel hs hd (by omega) q cost) (rare_some_fiber hc hs hr hd ht q terms cost)
  intro f fail
  by_contra! good
  apply fail
  refine ⟨good.1, ?_⟩
  intro S hS
  let s : CoordinateSets n t := ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩⟩
  refine ⟨suffixKernel f S, good.2.1 s, ((hc n d hd f).2 S).1, ?_⟩
  intro T _ hT z hz lin a
  let u : CoordinateSets n (8 * t) :=
    ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT⟩⟩
  let w : PrefixFamily S 6 := ⟨z, kernel_zero S f z hz, lin⟩
  exact le_of_not_gt fun large => good.2.2 (s, u) w hz ⟨a, large⟩

end PolynomialSums
