module

public import ConductorDescent.Census24.OddSigns
import Mathlib.Algebra.Field.ZMod

/-!
# Changing the scale of a palette

The order of the representatives is immaterial. Reorder a
scaled list to compare it directly with the retained palettes.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

variable {q d : ℕ} {p : List ℕ}

/-- The absolute representative after multiplication by d. -/
@[expose]
def times (q d a : ℕ) : ℕ := min (d*a%q) (q-d*a%q)

/-- Insert a residue in order. -/
@[expose]
def place (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y::ys => if x ≤ y then x::y::ys else y::place x ys

/-- Insertion sort for the short lists of labels. -/
@[expose]
def arrange : List ℕ → List ℕ
  | [] => []
  | x::xs => place x (arrange xs)

theorem place_perm (x : ℕ) (xs : List ℕ) : (place x xs).Perm (x::xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    rw [place]
    split
    · exact List.Perm.refl _
    exact (ih.cons _).trans (List.Perm.swap _ _ _)

theorem arrange_perm (xs : List ℕ) : (arrange xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (place_perm _ _).trans (ih.cons _)

/-- Sort the new magnitudes. -/
@[expose]
def change (q d : ℕ) (p : List ℕ) :=
  arrange (p.map (times q d))

private theorem support_iff {a : ℕ} {zs : Slots q} :
    a ∈ support zs ↔ ∃ x ∈ zs, x ≠ 0 ∧ mag x = a := by
  constructor
  · intro h
    obtain ⟨h₁,x,hx,rfl⟩ := mem_support.mp h
    exact ⟨x,hx,fun he => h₁ (by simp [he,mag]),rfl⟩
  rintro ⟨x,hx,h₁,rfl⟩
  exact mem_support.mpr ⟨(mag_pos h₁).ne',_,hx,rfl⟩

variable [Fact q.Prime]

private theorem times_val (hd : d < q) {a : ZMod q} (ha : a ≠ 0) (hn : (d : ZMod q) ≠ 0) :
    times q d a.val = mag ((d : ZMod q)*a) := by
  have : NeZero ((d : ZMod q)*a) := ⟨mul_ne_zero hn ha⟩
  rw [times, mag, ZMod.val_neg_of_ne_zero, ZMod.val_mul, ZMod.val_natCast_of_lt hd]

private theorem times_mag (hd : d < q) {a : ZMod q} (ha : a ≠ 0) (hn : (d : ZMod q) ≠ 0) :
    times q d (mag a) = mag ((d : ZMod q)*a) := by
  rcases mag_choice a with hx|hx
  · rw [hx, times_val hd ha hn]
  rw [hx, times_val hd (neg_ne_zero.mpr ha) hn, mul_neg, mag_neg]

theorem Uses.change (hq : q.Coprime 5) (hd : d < q) (hn : 0 < d) (h : Uses q p) :
    Uses q (change q d p) := by
  obtain ⟨xs,ys,ht,hp⟩ := h
  have hd' : (d : ZMod q) ≠ 0 := by
    rw [Ne, ← ZMod.val_eq_zero, ZMod.val_natCast_of_lt hd]
    exact hn.ne'
  refine ⟨_,_,ht.scale hq hd',fun a => ?_⟩
  rw [OddLabels.change, (arrange_perm _).mem_iff, List.mem_map, ← List.map_append, support_iff]
  constructor
  · rintro ⟨n,hu,rfl⟩
    obtain ⟨x,hx,he,rfl⟩ := support_iff.mp ((hp _).mp hu)
    exact ⟨(d : ZMod q)*x,List.mem_map_of_mem hx,mul_ne_zero hd' he,(times_mag hd he hd').symm⟩
  rintro ⟨b,hb,hx,rfl⟩
  obtain ⟨x,hs,rfl⟩ := List.mem_map.mp hb
  have he : x ≠ 0 := fun ht => hx (by rw [ht,mul_zero])
  exact ⟨mag x,(hp _).mpr (support_iff.mpr ⟨x,hs,he,rfl⟩),times_mag hd he hd'⟩

end ConductorDescent.Census24.OddLabels
