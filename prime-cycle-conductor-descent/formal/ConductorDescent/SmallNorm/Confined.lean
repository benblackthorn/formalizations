module

public import ConductorDescent.SmallNorm.BlockFamilies
public import ConductorDescent.SmallNorm.Rectangles
public import ConductorDescent.SmallNorm.CycleLengths

/-!
# Confining the mixed row at fifteen and seventeen

For the row containing both a pentagon and a seven-block, all
thirty-fifth powers coincide. At fifteen this includes the
three-set of seventh roots in the companion.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

universe u

variable {k m n : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
  {p : Fin n → ℕ} {a : Fin n → ℂ} {S : Finset (Fin 7)} {Y : Multiset ℂ}

/-- All entries of the row have the same mth power. -/
@[expose]
def Confined {I : Type*} (m : ℕ) (W : I → ℂ) : Prop :=
  ∀ x y, W x ^ m = W y ^ m

omit [Group G] [Fintype G] in
theorem IndexedBlocks.confined (L : IndexedBlocks m A p a)
    {c : ℂ} (all : ∀ i, a i ^ m = c) : Confined m A := by
  intro x y
  rw [L.powered, L.powered, all, all]

private theorem at_seventeen (hk : 0 < k) (least : 5 = k.minFac)
    (hA : IsRow k A) (hB : IsRow k B) (l : Three k 5 5 7 (rowBag A))
    (R : IndexedBlocks 35 B p a)
    (count : ∀ h, NontrivialRatio h → (directions 35 a h).card ≤ 3 ∧
      allowance 35 p a 5 h ≤ 2)
    (lags : ∀ t, t ≠ 1 →
      LengthCycles k (fun i => i = 5 ∨ i = 7) (rowBag (correctedList A B t))) :
    Confined 35 A := by
  obtain ⟨_, x, hx, _, ⟨_, _, y, hy, z, hz, rfl⟩, eq⟩ := l
  have fp : Nat.Prime 5 := by decide
  have sp : Nat.Prime 7 := by decide
  have nx := letter_ne_zero hk.ne' hx
  have ny := letter_ne_zero hk.ne' hy
  have nz := letter_ne_zero hk.ne' hz
  obtain ⟨L⟩ := triangle_blocks fp fp sp (by decide : 5 ∣ 35) (by decide) (by decide)
    nx ny nz (full_block fp nx) eq
  have same (u : ℂ) (hu : u ∈ roots k) (sub : cycleBag 5 u ≤ rowBag A) :
      u ^ 35 = z ^ 35 := by
    have sub' : cycleBag 7 z ≤ rowBag A := by rw [eq]; exact le_add_self.trans le_add_self
    refine rectangle hk least hA hB L R lags hu hz (full_block fp (letter_ne_zero hk.ne' hu))
      (full_block sp nz) (.inl ⟨sub, sub'⟩) ?_
    intro h good
    have left := triangle_directions (m := 35) _ L.nz good
    obtain ⟨right, cap⟩ := count h good
    refine ⟨(Nat.add_le_add (allowance_le.trans left) cap).trans_lt (by decide),
      (Nat.add_le_add (allowance_le.trans left) (allowance_le.trans right)).trans_lt
        (by decide), ?_, ?_⟩
    · rw [card_cycleBag]
      exact (card_union_le _ _).trans_lt ((Nat.add_le_add
        (lines_bound.trans left) (lines_bound.trans right)).trans_lt (by decide))
    rw [card_cycleBag, lines_empty L.nz good.ne (by decide), empty_union]
    exact (lines_bound.trans right).trans_lt (by decide)
  apply L.confined (c := z ^ 35)
  intro i
  fin_cases i
  · exact same _ hx (by rw [eq]; exact le_self_add)
  · exact same _ hy (by rw [eq]; exact le_self_add.trans le_add_self)
  rfl

theorem literal_seventeen (hk : 0 < k) (least : 5 = k.minFac)
    (hA : IsRow k A) (hB : IsRow k B) (l : Three k 5 5 7 (rowBag A))
    (r : Two k 7 7 Y) (eq : rowBag B = seventhBag S + Y)
    (lags : ∀ t, t ≠ 1 →
      LengthCycles k (fun i => i = 5 ∨ i = 7) (rowBag (correctedList A B t))) :
    Confined 35 A := by
  obtain ⟨_, _, b, hb, c, hc, rfl⟩ := r
  obtain ⟨R⟩ := triangle_blocks (by decide) (by decide) (by decide)
    (by decide : 7 ∣ 35) (by decide) (by decide) one_ne_zero
    (letter_ne_zero hk.ne' hb) (letter_ne_zero hk.ne' hc) (seventh_block _) eq
  refine at_seventeen hk least hA hB l R ?_ lags
  intro h good
  have few := triangle_directions (m := 35) _ R.nz good
  exact ⟨few.trans (by decide), allowance_le.trans few⟩

theorem punctured_seventeen (hk : 0 < k) (least : 5 = k.minFac)
    (hA : IsRow k A) (hB : IsRow k B) (l : Three k 5 5 7 (rowBag A))
    {b : ℂ} (hb : b ∈ roots k) (three : S.card = 3)
    (eq : rowBag B = punctures 5 (seventhBag S) + cycleBag 5 b)
    (lags : ∀ t, t ≠ 1 →
      LengthCycles k (fun i => i = 5 ∨ i = 7) (rowBag (correctedList A B t))) :
    Confined 35 A := by
  obtain ⟨_, ⟨R⟩, few, _, _⟩ := punctured_blocks (by decide) (by decide)
    (letter_ne_zero hk.ne' hb) three eq
  refine at_seventeen hk least hA hB l R ?_ lags
  intro h good
  exact ⟨few h good, by rw [allowance, ite_eq_left (by decide)]; decide⟩

theorem literal_fifteen (hk : 0 < k) (least : 5 = k.minFac)
    (hA : IsRow k A) (hB : IsRow k B) (l : Three k 5 5 5 (rowBag A))
    (three : S.card = 3) (r : Two k 5 7 Y) (eq : rowBag B = seventhBag S + Y)
    (lags : ∀ t, t ≠ 1 →
      LengthCycles k (fun i => i = 5 ∨ i = 7) (rowBag (correctedList A B t))) :
    Confined 35 B := by
  obtain ⟨_, x, hx, _, ⟨_, _, y, hy, z, hz, rfl⟩, first⟩ := l
  obtain ⟨_, _, u, hu, v, hv, rfl⟩ := r
  have fp : Nat.Prime 5 := by decide
  have sp : Nat.Prime 7 := by decide
  have nx := letter_ne_zero hk.ne' hx
  have nu := letter_ne_zero hk.ne' hu
  have nv := letter_ne_zero hk.ne' hv
  obtain ⟨L⟩ := triangle_blocks fp fp fp (by decide : 5 ∣ 35) (by decide) (by decide)
    nx (letter_ne_zero hk.ne' hy) (letter_ne_zero hk.ne' hz) (full_block fp nx) first
  obtain ⟨R⟩ := triangle_blocks sp fp sp (by decide : 7 ∣ 35) (by decide) (by decide)
    one_ne_zero nu nv (seventh_block _) eq
  have same (w : ℂ) (hw : w ∈ roots k) (Z : Multiset ℂ) (part : PartialBlock 7 w Z)
      (sub : Z ≤ rowBag B) (width : 3 ≤ Z.card) : u ^ 35 = w ^ 35 := by
    have sub' : cycleBag 5 u ≤ rowBag B := by rw [eq]; exact le_self_add.trans le_add_self
    refine rectangle hk least hA hB L R lags hu hw (full_block fp nu) part
      (.inr ⟨sub', sub⟩) ?_
    intro h good
    have left := triangle_directions (m := 35) _ L.nz good
    have right := triangle_directions (m := 35) _ R.nz good
    refine ⟨(Nat.add_le_add (allowance_le.trans left) (allowance_le.trans right)).trans_lt
      (by decide), (Nat.add_le_add (allowance_le.trans left)
      (allowance_le.trans right)).trans_lt (by decide), ?_, ?_⟩
    · rw [lines_empty R.nz good.ne (by decide), union_empty]
      exact (lines_bound.trans left).trans_lt (by omega)
    rw [card_cycleBag]
    exact (card_union_le _ _).trans_lt ((Nat.add_le_add
      (lines_bound.trans left) (lines_bound.trans right)).trans_lt (by decide))
  apply R.confined (c := u ^ 35)
  intro i
  fin_cases i
  · exact (same 1 (one_pow _) _ (seventh_block S) (by rw [eq]; exact le_self_add)
      (by rw [seventh_card, three])).symm
  · rfl
  exact (same v hv _ (full_block sp nv) (by rw [eq]; exact le_add_self.trans le_add_self)
    (by rw [card_cycleBag]; decide)).symm

end ConductorDescent.SmallNorm
