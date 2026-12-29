module

public import Order25TableABCPageCards
public import Order25TableSparseTranslation
public import Order25SpectrumStatement
import Order25SpectrumLocalRanks

/-! Verify the six table rows and exhibit the nonconstant affine translation word k for
representative 011. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

open SixTables (code member)
open LegendrePairs.Order25.FifthCensus.ProfileData (entry plain)

/-- The original indexed member's row word, anchored at the physical zero column. -/
@[expose] def tableMemberRow (n : Fin 6) (i j : Axis) : F :=
  member n i j - member n i (0,0)

/-- The original indexed member's column word, anchored at the physical zero row. -/
@[expose] def tableMemberCol (n : Fin 6) (i j : Axis) : F :=
  member n j i - member n (0,0) i

private theorem table_seed_rows (n : Fin 6) :
    literalRow (code n).1 (code n).2.1 (code n).2.2 = tableMemberRow n := by
  funext i j
  simp only [literalRow, tableMemberRow, entry, plain, Equiv.refl_apply, axes,
    sparse, member]; ring

private theorem table_seed_cols (n : Fin 6) :
    literalCol (code n).1 (code n).2.1 (code n).2.2 = tableMemberCol n := by
  funext i j
  simp only [literalCol, tableMemberCol, entry, plain, Equiv.refl_apply, axes,
    sparse, member]; ring

/-- Printed orbit-size column in the original row order. -/
@[expose] def tableOrbitSize (n : Fin 6) : ℕ :=
  if n = 0 then 1 else if n = 1 ∨ n = 2 then 2 else if n = 5 then 80 else 20

/-- Printed kernel-order column, the same on both physical shores. -/
@[expose] def tableKernelSize (n : Fin 6) : ℕ := if n = 0 then 25 else 5

private theorem page_card_read (n : Fin 6) :
    Nat.card (TablePageOrbit (code n)) = tableOrbitSize n := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := table_abc_page_cards
  have cases_n : ∀ i : Fin 6, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by decide
  rcases cases_n n with rfl|rfl|rfl|rfl|rfl|rfl
  · simpa [SixTables.code,tableOrbitSize] using h0
  · simpa [SixTables.code,tableOrbitSize] using h1
  · simpa [SixTables.code,tableOrbitSize] using h2
  · simpa [SixTables.code,tableOrbitSize] using h3
  · simpa [SixTables.code,tableOrbitSize] using h4
  · simpa [SixTables.code,tableOrbitSize] using h5

private theorem literal_member_kernel_read (n : Fin 6) :
    Nat.card {v : Axis → F // literalMoves (tableMemberRow n) v} = tableKernelSize n ∧
    Nat.card {v : Axis → F // literalMoves (tableMemberCol n) v} = tableKernelSize n := by
  rw [← table_seed_rows n, ← table_seed_cols n]
  by_cases hn : n = 0
  · subst n
    simpa [SixTables.code,tableKernelSize] using zero_kernel_cards
  · have nonzero_code : ∀ i : Fin 6, i ≠ 0 →
        (code i).1 ≠ 0 ∨ (code i).2.1 ≠ 0 ∨ (code i).2.2 ≠ 0 := by decide
    simpa only [tableKernelSize,ite_eq_right hn] using nonzero_kernel_cards (nonzero_code n hn)

/-- All five printed numerical cells on one original indexed member. -/
theorem table_abc_indexed_row (n : Fin 6) :
    Nat.card (TablePageOrbit (code n)) = tableOrbitSize n ∧
    Nat.card {v : Axis → F // literalMoves (tableMemberRow n) v} = tableKernelSize n ∧
    Nat.card {v : Axis → F // literalMoves (tableMemberCol n) v} = tableKernelSize n ∧
    GapData.defect ℝ (member n) = 96 ∧
    GapData.defect ℚ (member n) = Spectra.rationalAt n := by
  obtain ⟨hR,hC⟩ := literal_member_kernel_read n
  obtain ⟨hr,hq⟩ := marked_ranks n
  refine ⟨page_card_read n, hR, hC, ?_, ?_⟩
  · change GapPair.Projected.defect ℝ phase (member n) = 96
    exact hr
  · change GapPair.Projected.defect ℚ phase (member n) = Spectra.rationalAt n
    exact hq

private theorem slot_five_difference (j : Axis) :
    tableMemberRow 5 (1,2) j - tableMemberRow 5 (1,1) j = j.1 := by
  simp only [tableMemberRow,member]; ring

/-- Slot 5 has a genuine projective translation by the nonconstant word k.
Quotienting projective codewords by affine-in-k words would erase this move. -/
theorem table_abc_wrong_affine_word_control :
    literalMoves (tableMemberRow 5) (fun j => j.1) ∧
    (∃ a b : F, ∀ j : Axis,
      tableMemberRow 5 (1,2) j - tableMemberRow 5 (1,1) j = a+b*j.1) ∧
    ¬ (∃ c : F, ∀ j : Axis,
      tableMemberRow 5 (1,2) j - tableMemberRow 5 (1,1) j = c) := by
  refine ⟨?_, ⟨0,1,fun j => by rw [slot_five_difference,one_mul,zero_add]⟩, ?_⟩
  · rw [← table_seed_rows 5]
    have hn : (code 5).1 ≠ 0 ∨ (code 5).2.1 ≠ 0 ∨ (code 5).2.2 ≠ 0 := by decide
    exact (literalRow_moves_iff hn (fun j => j.1)).mpr ⟨1,fun j => (one_mul j.1).symm⟩
  · rintro ⟨c,h⟩
    have e0 : (0 : F) = c := (slot_five_difference (0,0)).symm.trans (h (0,0))
    have e1 : (1 : F) = c := (slot_five_difference (1,0)).symm.trans (h (1,0))
    exact (by decide : (0 : F) ≠ 1) (e0.trans e1.symm)

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
end
