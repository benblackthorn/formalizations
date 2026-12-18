module

public import ConductorDescent.Interval.LastLabels
public import ConductorDescent.Interval.LastPart
import ConductorDescent.Interval.BlockCrossings
import ConductorDescent.Interval.PowerImages

/-!
# A directed crossing in a specified cycle

At a fixed lag, a directed crossing between blocks of
different prime lengths meets any given cycle at most once.
An edge between sevens can instead use only one coset
of seventh roots.
-/

public section

namespace ConductorDescent.Interval.Last

universe u v

open Boundary Finset Time Strict
open scoped Classical

variable {k q r : ℕ} {G : Type u} [Group G] {A : G → ℂ}
    {P : Part k} {S : Slot A q} {T : Slot A r} {t x y : G} {w : ℂ}

/-- The individual right-lag product. -/
@[expose]
noncomputable def term (A : G → ℂ) (t x : G) := A x * star (A (x * t))

/-- Entries of one cycle attained in the specified direction. -/
@[expose]
noncomputable def arrow (S : Slot A q) (T : Slot A r) (t : G) (P : Part k) : Finset ℂ :=
  P.values.filter fun z => ∃ x ∈ S.sites, x * t ∈ T.sites ∧ term A t x = z

theorem arrow_label (hk : k ≠ 0) (row : IsRow k A) (hit : (arrow S T t P).Nonempty) :
    S.label / T.label = P.label := by
  obtain ⟨z, hz⟩ := hit
  obtain ⟨mem, x, l, r, rfl⟩ := mem_filter.mp hz
  exact (S.ratio T hk row l r).symm.trans (P.common mem)

theorem unique_cross (hk : k ≠ 0) (row : IsRow k A) (diff : q ≠ r)
    (hx : x ∈ S.sites) (tx : x * t ∈ T.sites) (hy : y ∈ S.sites) (ty : y * t ∈ T.sites)
    {p : ℕ} (pp : p.Prime) (eq : term A t x ^ p = term A t y ^ p) : x = y := by
  rw [term, term, star_eq_inv hk (row _), star_eq_inv hk (row _),
    ← div_eq_mul_inv, ← div_eq_mul_inv] at eq
  have nz (x) := letter_ne_zero hk (row x)
  exact (power_ratio (nz _) (nz _) (nz _) S.prime T.prime diff pp
    (S.block.2 _ hx _ hy) (T.block.2 _ tx _ ty) eq).elim (S.block.1 hx hy)
      (fun e => mul_right_cancel (T.block.1 tx ty e))

theorem arrow_mixed (hk : k ≠ 0) (row : IsRow k A) (S : Slot A q) (T : Slot A r)
    (diff : q ≠ r) (t : G) (P : Part k) : (arrow S T t P).card ≤ 1 := by
  apply card_le_one.mpr
  intro z hz u hu
  obtain ⟨l, x, hx, tx, rfl⟩ := mem_filter.mp hz
  obtain ⟨d, y, hy, ty, rfl⟩ := mem_filter.mp hu
  have eq := unique_cross (S := S) (T := T) hk row diff hx tx hy ty P.prime
    ((P.power l).trans (P.power d).symm)
  rw [eq]

variable {U V : Slot A 7}

theorem arrow_equal (hk : k ≠ 0) (row : IsRow k A) (mem : w ∈ P.values)
    (miss : w ^ 7 ≠ A U.pin ^ 7 / A V.pin ^ 7) (t : G) : (arrow U V t P).card ≤ 1 := by
  have fixed (z : ℂ) (hz : z ∈ arrow U V t P) : z ^ 7 = A U.pin ^ 7 / A V.pin ^ 7 := by
    obtain ⟨_, x, hx, tx, rfl⟩ := mem_filter.mp hz
    rw [term, star_eq_inv hk (row _), ← div_eq_mul_inv, div_pow,
      U.block.2 _ hx _ U.mem, V.block.2 _ tx _ V.mem]
  apply card_le_one.mpr
  intro z hz u hu
  have common := (P.power (mem_filter.mp hz).1).trans (P.power (mem_filter.mp hu).1).symm
  by_cases eq : P.p = 7
  · have := (P.power mem).trans (P.power (mem_filter.mp hz).1).symm
    rw [eq] at this
    exact (miss (this.trans (fixed z hz))).elim
  exact equal_powers ((Nat.coprime_primes P.prime (by decide : Nat.Prime 7)).mpr eq)
    P.prime.pos common ((fixed z hz).trans (fixed u hu).symm)

end ConductorDescent.Interval.Last
