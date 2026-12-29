module

public import BHP8JointModel
public import Mathlib.Data.ZMod.Units

public section

/- Reduce the sign and the order-four block only. The true dial in
   MatchedRates keeps the whole inverse residue modulo q. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge.Joint

open Butson.EightMoment.Rotation.Circles.Sync (letter)

/-- The twist exponent reduced modulo four. -/
@[expose] def phase4 (u : (ZMod 8)ˣ) : Fin 4 :=
  ⟨u.val.val % 4, Nat.mod_lt _ (by decide)⟩

private theorem reciprocal (u : (ZMod 8)ˣ) : (u⁻¹).val = u.val := by
  have e : ∀ a b : ZMod 8, a*b = 1 → b = a := by decide
  exact e u.val u.inv u.val_inv

theorem generator_tag {q : ℕ} [NeZero q] (h : 8 ∣ q)
    (w : ↥(Set.univ : Set (ZMod q)ˣ)) :
    tag (dvd_trans (by decide : 4 ∣ 8) h) (generator h angles w) =
      phase4 (ZMod.unitsMap h w.val) := by
  have e : (((w.val⁻¹).val.val : ℕ) : ZMod 8) = (ZMod.unitsMap h w.val).val := by
    calc
      _ = ((↑(w.val⁻¹) : ZMod q).cast : ZMod 8) := by rw [ZMod.natCast_val]
      _ = (ZMod.unitsMap h (w.val⁻¹)).val := (ZMod.unitsMap_val h _).symm
      _ = _ := by rw [map_inv, reciprocal]
  have t := congrArg (fun z : ZMod 8 => z.val) e
  change (((w.val⁻¹).val.val : ℕ) : ZMod 8).val = (ZMod.unitsMap h w.val).val.val at t
  rw [ZMod.val_natCast] at t
  apply Fin.ext
  change (w.val⁻¹).val.val % 4 = (ZMod.unitsMap h w.val).val.val % 4
  rw [← t, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8)]

/-- Unit modulo eight representing the negative of three. -/
@[expose] def five : (ZMod 8)ˣ := ⟨5,5,by decide,by decide⟩
/-- Unit modulo eight representing the negative of one. -/
@[expose] def seven : (ZMod 8)ˣ := ⟨7,7,by decide,by decide⟩

private theorem unit_ext {a b : (ZMod 8)ˣ} (e : a.val.val = b.val.val) :
    a = b := by
  apply Units.ext
  exact Fin.ext e

theorem labels (u : (ZMod 8)ˣ) :
    u = letter false ∨ u = letter true ∨ u = five ∨ u = seven := by
  rcases four u with a | b | c | d
  · left
    apply unit_ext
    exact a
  · right; left
    apply unit_ext
    exact b
  · right; right; left
    apply unit_ext
    exact c
  · right; right; right
    apply unit_ext
    exact d

end Butson.EightMoment.PeakBridge.Joint
end
