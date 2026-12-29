module

public import Cyc22ErasePatchAt

public section

/- Generate the entire local vanishing ideal over its own algebra.
   The local algebra is not assumed finite-dimensional. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch
open scoped BigOperators Classical

variable {q : ℂ} {k : ↥(roster q)} {h w a : G → ℂ}
variable {R : Type} [CommRing R] [Algebra ℂ R]

/-- Finite collection of all patch variable labels. -/
@[expose] def letters : Finset Slot :=
  ((({.base,.radial} : Finset Slot) ∪ Finset.univ.image Slot.time) ∪
    Finset.univ.image Slot.first) ∪ Finset.univ.image Slot.second

theorem mem_letters (i : Slot) : i ∈ letters := by
  rw [letters,Finset.mem_union,Finset.mem_union,Finset.mem_union]
  cases i with
  | base => exact Or.inl (Or.inl (Or.inl (by simp)))
  | radial => exact Or.inl (Or.inl (Or.inl (by simp)))
  | time n => exact Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr ⟨n,Finset.mem_univ _,rfl⟩)))
  | first n => exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨n,Finset.mem_univ _,rfl⟩))
  | second n => exact Or.inr (Finset.mem_image.mpr ⟨n,Finset.mem_univ _,rfl⟩)

theorem change_mul {S : Type} [CommRing S] [Algebra ℂ S] (p : S →ₐ[ℂ] ℂ)
    (x y : S) :
    increment p (x*y) = x*increment p y + algebraMap ℂ S (p y)*increment p x := by
  simp only [increment_at,map_mul]
  ring

variable {c : Choice q k h w} {p : special c →ₐ[ℂ] ℂ}
variable {φ : After c →ₐ[ℂ] R} {η : Fibre (φ (base c)) →ₐ[ℂ] ℂ}

end Cyc22.LengthInterface.Erasure.Moving.Patch
end
