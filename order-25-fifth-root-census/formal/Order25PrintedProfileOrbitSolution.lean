module

public import Order25PrintedProfileOrbitStatement
public import Order25PrintedProfileCoverage

/-! Verify the orbit count and check the orbit of the constant word. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster

open ProfileData (sameProfile)

private theorem orbit_word_read (i : Fin 10) (w : Words) :
    sameProfile (printedProfile i) (decodeWord w) ↔ w ∈ cell i := by
  simpa only [decode_normalized_word] using (cell_read i (decodeWord w)).symm

private def orbitWordEquiv (i : Fin 10) : OrbitWord i ≃ ↥(cell i) where
  toFun w := ⟨w.val, (orbit_word_read i w.val).mp w.property⟩
  invFun w := ⟨w.val, (orbit_word_read i w.val).mpr w.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem orbit_word_card (i : Fin 10) : Nat.card (OrbitWord i) = (cell i).card := by
  rw [Nat.card_congr (orbitWordEquiv i), Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Read back the sizes and exhaustion proved by the original ordered actor images. -/
theorem printed_profile_orbit_native :
    (∀ i : Fin 10, Nat.card (OrbitWord i) = expectedSize i) ∧
    (∀ w : Words, ∃! i : Fin 10, sameProfile (printedProfile i) (decodeWord w)) ∧
    Nat.card Words = 7776 := by
  refine ⟨fun i => (orbit_word_card i).trans (cell_card i),
    fun w => ten_representatives (decodeWord w), ?_⟩
  rw [Nat.card_eq_fintype_card, word_card]; decide

theorem printedProfileOrbit : printedProfileOrbitClaim :=
  printed_profile_orbit_native

/-- Exercise the original constant printed representative, without changing its key. -/
theorem printedProfileOrbit_constant :
    Nat.card (OrbitWord 0) = 6 ∧
    ∃! i : Fin 10, sameProfile (printedProfile i) (decodeWord (printedInput 0)) :=
  ⟨printed_profile_orbit_native.1 0, printedProfileOrbit.2.1 (printedInput 0)⟩

/-- The unmutated actor-image certificate rules out a seventh word in the first orbit. -/
theorem constant_orbit_seven_refuted : Nat.card (OrbitWord 0) ≠ 7 := by
  have six : Nat.card (OrbitWord 0) = 6 :=
    (orbit_word_card 0).trans (cell_card 0)
  intro seven
  exact (by decide : (6 : ℕ) ≠ 7) (six.symm.trans seven)

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster
end
