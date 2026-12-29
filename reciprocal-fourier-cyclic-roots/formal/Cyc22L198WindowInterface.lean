module

public import Cyc22L198Graph

public section

/- The denominators inverted are exactly those already units in the
   specified image, not an assumed nonzerodivisor set. -/
namespace RF.CyclicRootRoles.At22.Overlap
open scoped BigOperators Classical
noncomputable section
variable {A T : Type} [CommRing A] [CommRing T]

theorem inverse_of_unit {x : A} (hx : IsUnit x) : ∃ b : A, b*x = 1 := by
  obtain ⟨u, rfl⟩ := hx
  exact ⟨↑u⁻¹, u.inv_val⟩

theorem unit_of_inverse {x b : A} (h : b*x = 1) : IsUnit x :=
  ⟨⟨x, b, (mul_comm x b).trans h, h⟩, rfl⟩

theorem remove_unit {x b : A} (hb : IsUnit b) (h : b*x = 0) : x = 0 := by
  obtain ⟨y, hy⟩ := inverse_of_unit hb
  rw [← one_mul x, ← hy, mul_assoc, h, mul_zero]

variable (f : A →+* T)

/-- Multiplicative set of elements mapped to units. -/
@[expose] def denominators : Submonoid A where
  carrier := {x | IsUnit (f x)}
  one_mem' := by
    change IsUnit (f 1)
    rw [map_one]
    exact isUnit_one
  mul_mem' := by
    intro x y hx hy
    change IsUnit (f (x*y))
    rw [map_mul]
    exact IsUnit.mul hx hy

/-- Localization inverting the elements whose images are units. -/
abbrev Window := Localization (denominators f)

/-- Canonical map into the localization at the overlap denominators. -/
abbrev read : A →+* Window f := algebraMap A (Window f)

theorem allowed (x : A) (hx : IsUnit (f x)) : IsUnit (read f x) :=
  IsLocalization.map_units (S := Window f) (⟨x,hx⟩ : denominators f)

theorem reduced (z : Window f) :
    ∃ a : A, ∃ y : denominators f, z * read f y.val = read f a := by
  obtain ⟨⟨a,y⟩, eq⟩ := IsLocalization.surj (denominators f) z
  exact ⟨a,y,eq⟩

theorem read_zero (x : A) :
    read f x = 0 ↔ ∃ y : denominators f, y.val * x = 0 :=
  IsLocalization.map_eq_zero_iff (denominators f) (Window f) x

/-- Map out of the localization induced by the original homomorphism. -/
@[expose] def back : Window f →+* T :=
  IsLocalization.lift (S := Window f) (M := denominators f) (g := f)
    (fun y : denominators f => y.property)

theorem read_back (x : A) : back f (read f x) = f x :=
  IsLocalization.lift_eq (S := Window f) (M := denominators f) (g := f)
    (fun y : denominators f => y.property) x

theorem reflects (z : Window f) (hz : IsUnit (back f z)) : IsUnit z := by
  obtain ⟨a,y,e⟩ := reduced f z
  have ha : IsUnit (f a) := by
    rw [← read_back f a, ← e, map_mul, read_back]
    exact hz.mul y.property
  obtain ⟨v,hv⟩ := inverse_of_unit (allowed f a ha)
  apply unit_of_inverse (b := v * read f y.val)
  rw [mul_assoc, mul_comm (read f y.val), e, hv]

theorem keeps_cancel (t : A) (reg : ∀ x, t*x = 0 → x = 0)
    (z : Window f) (hz : read f t * z = 0) : z = 0 := by
  obtain ⟨a,y,e⟩ := reduced f z
  have h : read f (t*a) = 0 := by
    rw [map_mul, ← e, ← mul_assoc, hz, zero_mul]
  obtain ⟨b,hb⟩ := (read_zero f _).mp h
  rw [mul_left_comm] at hb
  have aa : read f a = 0 := (read_zero f _).mpr ⟨b,reg _ hb⟩
  apply remove_unit (allowed f y.val y.property)
  rw [mul_comm, e, aa]

end
end RF.CyclicRootRoles.At22.Overlap
