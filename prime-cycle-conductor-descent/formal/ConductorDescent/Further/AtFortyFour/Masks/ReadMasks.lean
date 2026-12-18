module

public import ConductorDescent.Further.AtFortyFour.Masks.Classification
public import ConductorDescent.Further.AtFortyFour.Chart
public import ConductorDescent.Further.AtFortyFour.Masks.Digits

/-!
# The digit masks of a higher row at three

Pass from the intersection theorem at each group element to the two
binary masks. Reflecting the eleven-cycle absorbs their common sign.
-/

public section

namespace ConductorDescent.FortyFour

open Finset

variable {G : Type*} [Fintype G] [CommGroup G] {k : Bool} {n : ℕ}

/-- Map `true` to ternary digit one and `false` to digit two. -/
@[expose]
def colour (a : Bool) : ZMod 3 := if a then 1 else 2

theorem colour_ne (a : Bool) : colour a ≠ 0 := by revert a; decide

theorem occupied (H : Higher 3 n G) (a : Bool) : ∃ x, digit H x = colour a := by
  obtain ⟨y, ny, ne⟩ := two_digits H _ (colour_ne (!a))
  have all : ∀ (b : Bool) (u : ZMod 3), u ≠ 0 → u ≠ colour (!b) → u = colour b := by decide
  exact ⟨y, all a _ ny ne⟩

namespace Chart

/-- The two indicators of the higher row’s nonzero first digits in these coordinates. -/
@[expose]
def masks (f : Chart k G) (H : Higher 3 n G) : Masks :=
  fun a c j => if digit H (f.point (c,j)) = colour a then 1 else 0

omit [Fintype G] in
/-- Reflect positions and displacements modulo eleven while retaining the fibre indices. -/
def reflect (f : Chart k G) : Chart k G where
  point := ((Equiv.refl I).prodCongr (Equiv.neg J)).trans f.point
  lag := ((Equiv.refl I).prodCongr (Equiv.neg J)).trans f.lag
  move c d i j := by
    change f.point (c,-i) * f.lag (d,-j) = f.point (plus k c d, -(i+j))
    rw [f.move, neg_add]

theorem vanishing (f : Chart k G) (H : Higher 3 n G) : Vanishing k (f.masks H) := by
  intro a b d j
  have h := intersection H _ _ (colour_ne a) (colour_ne b) (f.lag (d,j))
  rw [← ZMod.natCast_eq_zero_iff, ← sum_boole, ← Equiv.sum_comp f.point,
    Fintype.sum_prod_type] at h
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro i _
  rw [f.move, masks, masks]
  simp only [ite_mul, one_mul, zero_mul, ← ite_and]

theorem genuine (f : Chart k G) (H : Higher 3 n G) : Genuine (f.masks H) where
  binary a c j := by unfold masks; split <;> simp
  width a c j := by
    have both : ∀ (u : ZMod 3) (b : Bool),
        (if u = colour b then (1 : ZMod 3) else 0).val +
          (if u = colour (!b) then (1 : ZMod 3) else 0).val ≤ 1 := by decide
    exact both _ a
  nonempty a := by
    obtain ⟨x, hx⟩ := occupied H a
    obtain ⟨⟨c,j⟩, rfl⟩ := f.point.surjective x
    refine ⟨c, fun e => ?_⟩
    have z := congrFun e j
    simp [masks, hx] at z
  weight := (f.vanishing H).weight

end Chart

theorem higher_masks (H : Higher 3 n G) :
    ∃ (k : Bool) (f : Chart k G), Classified (f.masks H) := by
  obtain ⟨k, ⟨f⟩⟩ := coordinates (G := G) (by rw [Nat.card_eq_fintype_card, H.size])
  rcases (f.genuine H).masks (f.vanishing H) with pos | neg
  · exact ⟨k, f, pos⟩
  exact ⟨k, f.reflect, neg⟩

end ConductorDescent.FortyFour
