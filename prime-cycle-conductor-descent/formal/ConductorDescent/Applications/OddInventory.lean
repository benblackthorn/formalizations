module

public import ConductorDescent.Applications.OddColumns
public import ConductorDescent.Applications.PlaneBasics
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Each proposed mask has the required size and centre

The first walk uses unit weights. The second uses the time
indices as weights. Nonempty masks of size divisible by five
are automatically proper at length twenty-nine.
-/

public section

namespace ConductorDescent.OddCatalog

/-- A physical mask from the first twenty-nine columns. -/
@[expose]
def sites (i : ℕ) : Finset (ZMod 29) := Finset.univ.filter fun x => (entry x.val).testBit i

/-- The sign used to sort the autocorrelation key. -/
@[expose]
def sign (i : ℕ) : Bool := (entry 29).testBit i

/-- The mask sizes admitted by the binary comparison. -/
@[expose]
def Allowed (S : Finset (ZMod 29)) : Prop := 0 < S.card ∧ S.card < 29 ∧ 5 ∣ S.card

theorem at_site {i : ℕ} {x : ZMod 29} : x ∈ sites i ↔ (entry x.val).testBit i = true := by
  simp [sites]

theorem sum_sites {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ j ∈ Finset.range 29, f j = ∑ j : ZMod 29, f j.val := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact (ZMod.finEquiv 29).toEquiv.sum_comp (fun j => f j.val)

private theorem valid : Plane.anyBit entry 29 = space ∧ walk 5 entry (fun _ => 1) 29 0 = space ∧
    walk 29 entry id 29 0 = space := by decide +kernel

theorem permitted {i : ℕ} (hi : i < width) : Allowed (sites i) := by
  have hn : (Plane.anyBit entry 29).testBit i = true := by rw [valid.1, space_bit hi]
  obtain ⟨j, hj, he⟩ := Plane.anyBit_iff.mp hn
  have hs : (sites i).card ≤ 29 := by simpa [ZMod.card] using (sites i).card_le_univ
  have hp : 0 < (sites i).card := Finset.card_pos.mpr
    ⟨j, at_site.mpr (by rwa [ZMod.val_natCast_of_lt hj])⟩
  have hw : (walk 5 entry (fun _ => 1) 29 0).testBit i = true := by
    rw [valid.2.1, space_bit hi]
  rw [walk_bit hi (by simp) (by decide), sum_sites, ← Finset.card_filter] at hw
  have hd : 5 ∣ (sites i).card := Nat.dvd_of_mod_eq_zero hw
  exact ⟨hp, by omega, hd⟩

theorem centred {i : ℕ} (hi : i < width) : ∑ x ∈ sites i, x = 0 := by
  have hw : (walk 29 entry id 29 0).testBit i = true := by rw [valid.2.2, space_bit hi]
  rw [walk_bit (g := id) hi (fun _ hj => hj.le) (by decide), sum_sites] at hw
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hw)
  rw [sites, Finset.sum_filter]
  simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, id_eq, ZMod.natCast_zmod_val] using he

end ConductorDescent.OddCatalog
