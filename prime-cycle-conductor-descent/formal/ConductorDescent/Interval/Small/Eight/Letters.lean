module

public import ConductorDescent.Interval.Small.Eight.Lags
public import ConductorDescent.Interval.Small.Eight.Reading
import ConductorDescent.Interval.Realization

/-!
# Numbering the eight occurrences of a signed row
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}
variable {ξ : ℂ} {n : ℕ}
open Strict Time
open NineSites (entry probeWeight tested)


theorem word_lt (h : n < 718) (i : Fin 8) : word n i.val < 315 := by
  unfold word
  split_ifs <;> simp only [negative, seven, five] <;> split_ifs <;> omega

/-- An ordering of the sites realizing a signed row from one of the 718 lists. -/
structure Letters (ξ : ℂ) (A : G → ℂ) where
  /-- Index of the exponent list, at most 700 exactly when the row sum is −1. -/
  n : ℕ
  hn : n < 718
  sign : n ≤ 700 ↔ rowSum A = -1
  /-- Auxiliary representative for the first coset outside the base coset. -/
  a : ℂ
  /-- Second auxiliary base, with 105th power distinct from those of 1 and a. -/
  b : ℂ
  sep : NineSites.Apart a b
  /-- Bijection from positions in the exponent list to the sites of A. -/
  site : Fin 8 ≃ G
  letters : ∀ i, A (site i) = NineSites.read ξ a b (word n i.val)

omit [Group G] in
theorem lettering (h : IsPrimitiveRoot ξ 105) (e : ξ ^ 35 = root 3)
    (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 8)
    (legal : IsRow k A) (sign : rowSum A = -1 ∨ rowSum A = 1) :
    Nonempty (Letters ξ A) := by
  obtain ⟨n,hn,⟨a,b,sep,eq⟩,neg⟩ := signed_lists h e ho least size legal sign
  unfold bag at eq
  obtain ⟨s,hs⟩ := match_bags eq.symm
  exact ⟨⟨n,hn,neg,a,b,sep,s,hs⟩⟩

namespace Letters

variable (s : Letters ξ A)

omit [Group G] in
theorem lookup (h : IsPrimitiveRoot ξ 105) (hk : k ≠ 0) (legal : IsRow k A) (i j : Fin 8) :
    entry probeWeight (word s.n i.val) (word s.n j.val) =
      value ξ probeWeight (A (s.site i) * star (A (s.site j))) := by
  have nz := letter_ne_zero hk (legal (s.site j))
  rw [star_eq_inv hk (legal _), ← div_eq_mul_inv, s.letters, s.letters]
  rw [s.letters] at nz
  exact (NineSites.entry_eq h tested s.sep (word_lt s.hn i) (word_lt s.hn j) nz).symm

omit [Group G] in
theorem ternary (h : IsPrimitiveRoot ξ 105) (eq : s.n = 0) : IsRow 3 A := by
  intro x
  obtain ⟨i,rfl⟩ := s.site.surjective x
  rw [s.letters, eq]
  have small : word 0 i.val < 105 := (by decide : ∀ j : Fin 8, word 0 j.val < 105) _
  rw [NineSites.read_base _ _ _ small]
  have dvd : 105 ∣ word 0 i.val * 3 :=
    (by decide : ∀ j : Fin 8, 105 ∣ word 0 j.val * 3) _
  change (ξ ^ word 0 i.val) ^ 3 = 1
  rw [← pow_mul]
  exact letter_of_dvd dvd h.pow_eq_one

end Letters

end ConductorDescent.Interval.Small.EightSites
