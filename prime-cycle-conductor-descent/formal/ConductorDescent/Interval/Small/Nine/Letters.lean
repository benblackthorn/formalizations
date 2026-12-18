module

public import ConductorDescent.Interval.Small.Nine.Offsets
import ConductorDescent.Interval.Realization

/-!
# Placing the numbered occurrences in the two time digits
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}
variable {ξ : ℂ} {m : Fin 3} {C : Grid G m}
theorem word_lt {n : ℕ} (h : n < 887) (i : Fin 9) : word n i.val < 315 :=
  (by decide +kernel : ∀ n : Fin 887, ∀ i : Fin 9, word n.val i.val < 315) ⟨n,h⟩ i

/-- An ordering that realizes a row of nine letters from the exponent catalogue. -/
structure Letters (ξ : ℂ) (A : G → ℂ) where
  /-- Index of the exponent list among the 887 possibilities. -/
  n : ℕ
  hn : n < 887
  /-- Auxiliary representative for the coset numbered one. -/
  a : ℂ
  /-- Auxiliary representative for the coset numbered two. -/
  b : ℂ
  sep : Apart a b
  /-- Bijection from numbered occurrences to the nine sites of the row. -/
  site : Fin 9 ≃ G
  letters : ∀ i, A (site i) = read ξ a b (word n i.val)

omit [Group G] in
theorem lettering (h : Fits ξ (rowBag A)) : Nonempty (Letters ξ A) := by
  obtain ⟨n,hn,a,b,sep,eq⟩ := h
  unfold bag at eq
  obtain ⟨e,h⟩ := match_bags eq.symm
  exact ⟨⟨n,hn,a,b,sep,e,h⟩⟩

namespace Letters

variable (s : Letters ξ A)

/-- Put occurrence zero at the identity of the chart. -/
@[expose]
def coords (C : Grid G m) : Fin 3 × Fin 3 ≃ Fin 9 :=
  (C.cell.trans (Equiv.mulLeft (s.site 0))).trans s.site.symm

omit [Fintype G] in
theorem zero (C : Grid G m) : s.coords C (0,0) = 0 := by simp [coords,C.base]

omit [Group G] [Fintype G] in
theorem lookup (h : IsPrimitiveRoot ξ 105) (hk : k ≠ 0) (legal : IsRow k A) (i j : Fin 9) :
    entry probeWeight (word s.n i.val) (word s.n j.val) =
      value ξ probeWeight (A (s.site i) * star (A (s.site j))) := by
  have nz := letter_ne_zero hk (legal (s.site j))
  rw [star_eq_inv hk (legal _), ← div_eq_mul_inv, s.letters, s.letters]
  rw [s.letters] at nz
  exact (entry_eq h tested s.sep (word_lt s.hn i) (word_lt s.hn j) nz).symm

omit [Group G] [Fintype G] in
theorem fifth (h : IsPrimitiveRoot ξ 105) (eq : s.n = 16) : IsRow 5 A := by
  intro x
  obtain ⟨i,rfl⟩ := s.site.surjective x
  rw [s.letters,eq]
  have small : word 16 i.val < 105 := (by decide : ∀ j : Fin 9, word 16 j.val < 105) _
  rw [read_base _ _ _ small]
  have dvd : 105 ∣ word 16 i.val * 5 :=
    (by decide : ∀ j : Fin 9, 105 ∣ word 16 j.val * 5) _
  change (ξ ^ (word 16 i.val)) ^ 5 = 1
  rw [← pow_mul]
  exact letter_of_dvd dvd h.pow_eq_one

end Letters

end ConductorDescent.Interval.Small.NineSites
