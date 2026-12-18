module

public import ConductorDescent.Interval.TriangleDirections
import ConductorDescent.Interval.TriangleNinth

/-!
# Descent from triangle counts on the cyclic group of order eight

For normalized pairs over an odd multiple of three, equal multiplicities
within each cube class at every nonidentity lag force all entries into
the fifteenth roots. The number of prime factors and their exponents
are unrestricted.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary

variable {k : ℕ} {W V : Fin 8 → ℂ} {f : Fin 3 → ℂ}

private theorem classes (h : Presents W f) (hf : IsRow k f) : Labels k (cubes f) := by
  refine ⟨fun i => letter_pow (hf i), by rw [cubes, h.base, one_pow], ?_⟩
  rcases h with ⟨_, rfl⟩ | ⟨pal, _⟩
  · left
    ext i
    simp [cubes]
  · exact .inr pal.2.2

private theorem ninth_rows {g : Fin 3 → ℂ} (h : Presents W f) (l : Presents V g)
    (hf : IsRow 3 (cubes f)) (hg : IsRow 3 (cubes g))
    (zero : 521 ∣ score false (root 9) W + score false (root 9) V) :
    IsRow 3 W ∧ IsRow 3 V := by
  have nine {F : Fin 3 → ℂ} (r : IsRow 3 (cubes F)) : IsRow 9 F := by
    intro i
    change F i ^ (3 * 3) = 1
    rw [pow_mul]
    exact r i
  rcases ninth_score h (nine hf) with ⟨hw, a⟩ | a <;>
    rcases ninth_score l (nine hg) with ⟨hv, b⟩ | b
  · exact ⟨hw, hv⟩
  · rw [a, zero_add] at zero
    exact (b.not_dvd zero).elim
  · rw [b, add_zero] at zero
    exact (a.not_dvd zero).elim
  · exact (a.no_pair b zero).elim

private theorem descend (ko : Odd k) (hw : Eligible k W) (hv : Eligible k V)
    (zero : ∀ z, 521 ∣ score false z W + score false z V) : IsRow 15 W ∧ IsRow 15 V := by
  obtain ⟨f, hf, h⟩ := hw.presentation
  obtain ⟨g, hg, l⟩ := hv.presentation
  rcases orders ko (classes h hf) (classes l hg) (rich h l zero) with ⟨a, b⟩ | ⟨a, b⟩
  · obtain ⟨x, y⟩ := ninth_rows h l a b (zero _)
    exact ⟨fun i => letter_of_dvd (by decide) (x i), fun i => letter_of_dvd (by decide) (y i)⟩
  · exact ⟨h.fifteen a, l.fifteen b⟩

private theorem restore (A : CyclicTime 8 → ℂ) (u : CyclicTime 8)
    (h : IsRow 15 (atOrigin A u)) : IsRow 15 A := by
  intro x
  have hit := h (x * u⁻¹).toAdd
  change A (x * u⁻¹ * u) ∈ roots 15 at hit
  rwa [inv_mul_cancel_right] at hit

/-- A normalized cyclic pair at order eight with triangle counts at all
nonidentity lags is already a pair over the fifteenth roots. -/
theorem from_balanced (ko : Odd k) (dv : 3 ∣ k) {P : CyclicPair 8}
    (hp : P ∈ normalizedPairs k (CyclicTime 8))
    (balance : ∀ t, t ≠ 1 → Balanced (rowBag (correctedList P.1 P.2 t))) :
    P ∈ normalizedPairs 15 (CyclicTime 8) := by
  obtain ⟨u, v, hw, hv⟩ := eligible_pair ko dv hp.1.1 hp.1.2.1 hp.2.1 hp.2.2 balance
  obtain ⟨l, r⟩ := descend ko hw hv (pooled ko.pos.ne' hp.1.1 hp.1.2.1 balance u v false)
  exact ⟨⟨restore _ u l, restore _ v r, hp.1.2.2⟩, hp.2⟩

end ConductorDescent.Interval.Triangles
