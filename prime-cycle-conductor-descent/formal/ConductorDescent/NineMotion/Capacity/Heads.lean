module

public import ConductorDescent.NineMotion.Capacity.Read
public import ConductorDescent.Applications.TripleCoverage

/-!
# Every nine-hole seed starts a chain

The original hole set is recorded at each address of a chain.
Read the starts by strict increases in its binary word. Their
masks are distinct and reduced. Counting them gives precisely
the nine-site portion of the previously checked affine list.
-/

public section

namespace ConductorDescent.NineMotion.Capacity

open OddCatalog Triples

variable {i j : ℕ}

private def previous (j : ℕ) := holes j <<< 1

private def heads : ℕ := gt holes previous 29 &&& page

private def starts := (Finset.range width).filter fun i => heads.testBit i

private theorem increasing : gt previous holes 29 &&& page = 0 ∧ pop heads = 12371 := by
  decide +kernel

private theorem masks : walk 30 holes (fun _ => 1) 29 9 &&& heads = heads ∧
    walk 29 holes id 29 0 &&& heads = heads ∧ smaller holes = 0 ∧
    Plane.anyBit (fun j => other (holes j ||| support j)) 29 &&& heads = 0 ∧
    heads &&& (2 ^ 860 - 1) = 0 := by decide +kernel

private theorem block : walk 30 seedColumn (fun _ => 1) 29 9 &&& (2 ^ 12554 - 1) =
    2 ^ 12554 - 2 ^ 183 := by decide +kernel

theorem nine (hi : i < 12554) : (seed i).card = 9 ↔ 183 ≤ i := by
  have he := interval_bit (i := i) (by decide : 183 ≤ 12554)
  rw [← block, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true,
    bit_size (seed_width hi) (by decide), and_iff_left hi] at he
  exact he

private theorem bound (hi : i ∈ starts) : 860 ≤ i ∧ i < 28981 := by
  have he := (Finset.mem_filter.mp hi).2
  have hl : 860 ≤ i := by
    by_contra! h
    have hx : (heads &&& (2 ^ 860 - 1)).testBit i = true := by
      rw [Nat.testBit_and, he, Nat.testBit_two_pow_sub_one, decide_eq_true h, Bool.true_and]
    rw [masks.2.2.2.2, Nat.zero_testBit] at hx
    exact Bool.false_ne_true hx
  rw [heads, Nat.testBit_and, Bool.and_eq_true, page, Nat.testBit_two_pow_sub_one,
    decide_eq_true_eq] at he
  exact ⟨hl, he.2⟩

private theorem nine_reduced (hi : i ∈ starts) :
    Reduced (read holes i) ∧ (read holes i).card = 9 := by
  have hw := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have ht := (Finset.mem_filter.mp hi).2
  have hc := ht
  rw [← masks.1, Nat.testBit_and, Bool.and_eq_true, bit_size hw (by decide)] at hc
  refine ⟨⟨.inr (.inr hc.1), bit_center hw ?_, bit_least hw ?_⟩, hc.1⟩
  · rw [← masks.2.1, Nat.testBit_and, Bool.and_eq_true] at ht
    exact ht.1
  rw [masks.2.2.1, Nat.zero_testBit]

private theorem shift_rank (i : ℕ) :
    rank (fun j => (previous j).testBit (i+1)) 29 = index (read holes i) := by
  simp only [previous, Nat.testBit_shiftLeft, show 1 ≤ i+1 by omega, decide_true,
    Bool.true_and, Nat.add_sub_cancel]
  exact index_read holes i

private theorem step (h : i+1 < 28981) :
    index (read holes i) ≤ index (read holes (i+1)) := by
  have hw : i+1 < width := by unfold width; omega
  by_contra! he
  have hx : (gt previous holes 29 &&& page).testBit (i+1) = true := by
    rw [Nat.testBit_and, page, Nat.testBit_two_pow_sub_one, decide_eq_true h, Bool.and_true,
      gt_bit hw, shift_rank, index_read]
    exact he
  rw [increasing.1, Nat.zero_testBit] at hx
  exact Bool.false_ne_true hx

private theorem ordered (hi : i ≤ j) (hj : j < 28981) :
    index (read holes i) ≤ index (read holes j) := by
  induction j, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (step hj)

private theorem strict (hi : i < j) (hj : j ∈ starts) :
    index (read holes i) < index (read holes j) := by
  have hb := bound hj
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have hw := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have hs := (Finset.mem_filter.mp hj).2
  rw [heads, Nat.testBit_and, Bool.and_eq_true, gt_bit hw, shift_rank, index_read] at hs
  exact (ordered (show i ≤ j by omega) (by omega)).trans_lt hs.1

private theorem distinct : Set.InjOn (read holes) ↑starts := by
  intro i hi j hj he
  rcases lt_trichotomy i j with hl | hl | hl
  · exact ((strict hl hj).ne (congrArg index he)).elim
  · exact hl
  exact ((strict hl hi).ne (congrArg index he.symm)).elim

private theorem covers : starts.image (read holes) = (Finset.Ico 183 12554).image seed := by
  apply Finset.eq_of_subset_of_card_le
  · intro S hS
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨hr, hc⟩ := nine_reduced hi
    obtain ⟨j, hj, he⟩ := hr.cover
    exact Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr
      ⟨(nine hj).mp (by rwa [he]), hj⟩, he⟩
  rw [Finset.card_image_of_injOn distinct, starts, ← pop_count, increasing.2]
  apply Finset.card_image_le.trans
  rw [Nat.card_Ico]

theorem start {j : ℕ} (hj : j < 12554) (hc : (seed j).card = 9) :
    ∃ i, 860 ≤ i ∧ i < 28981 ∧ (seed j)ᶜ ⊆ read support i := by
  have hm : seed j ∈ (Finset.Ico 183 12554).image seed :=
    Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨(nine hj).mp hc, hj⟩)
  rw [← covers] at hm
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hm
  obtain ⟨hl, hu⟩ := bound hi
  refine ⟨i, hl, hu, ?_⟩
  intro x hx
  rw [← he, Finset.mem_compl, mem_read] at hx
  rw [mem_read]
  by_contra ht
  have hb : (Plane.anyBit (fun j => other (holes j ||| support j)) 29 &&& heads).testBit i =
      true := by
    rw [Nat.testBit_and, (Finset.mem_filter.mp hi).2, Bool.and_true, Plane.anyBit_iff]
    refine ⟨_, x.val_lt, ?_⟩
    rw [other_bit hu, Nat.testBit_or, Bool.or_eq_true]
    exact not_or.mpr ⟨hx, ht⟩
  rw [masks.2.2.2.1, Nat.zero_testBit] at hb
  exact Bool.false_ne_true hb

end ConductorDescent.NineMotion.Capacity
