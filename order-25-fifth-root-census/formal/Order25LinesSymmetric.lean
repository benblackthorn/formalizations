module

public import Order25LinesFixedCount
import Order25UnionTransport
import Order25OrbitLiftOriginal

/-! Recover a symmetric representative of the ordinary class from the exponent criterion. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit.Compare

open LegendrePairs.QuinticTranslation.LabelGuard.TransposeJoin (T)
open LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale

open scoped Classical ComplexConjugate

open Order25.RowIncidence.Physical (arm_iff)

/-- Recover a symmetric matrix in the given ordinary equivalence class. -/
theorem symmetric_readback (x : FixedDeck) :
    ∃ H : Deck, tag H = x.val ∧ T (digits H) = digits H ∧
      ∀ i j : Axis, H.val i j = H.val j i := by
  obtain ⟨B,e,hb,et,s⟩ := Affine.Symmetric.original_symmetric (fixedEquiv x)
  obtain ⟨G,t,_⟩ := x.property
  have a : Affine.tag B = Affine.tag (digits G) :=
    (e.trans (fixed_read x)).trans (congrArg restore t).symm
  have b := (ordinary_table B (digits G)).mpr a
  rw [read_back] at b
  let H : Deck := ⟨table B,⟨hb.1,hb.2.1⟩,(arm_iff b).mpr G.property.2⟩
  have r : digits H = B := unique_digits (digits H) B (read_back H)
  refine ⟨H,((tag_eq H G).mpr b).trans t,?_,s⟩
  rw [r]
  exact et

theorem physical_symmetry (c : Classes) :
    FixedBoth c ↔ ∃ H : Deck, tag H = c ∧ ∀ i j : Axis, H.val i j = H.val j i := by
  constructor
  · intro h
    obtain ⟨H,e,_,s⟩ := symmetric_readback ⟨c,h⟩
    exact ⟨H,e,s⟩
  · rintro ⟨H,e,s⟩
    have t : (fun i j => H.val j i) = H.val := funext fun i => funext fun j => s j i
    refine ⟨H,e,?_⟩
    rw [t]
    exact (tag_eq H H).mp rfl

end LegendrePairs.Order25.Lines.Orbit.Compare
