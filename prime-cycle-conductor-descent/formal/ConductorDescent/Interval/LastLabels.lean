module

public import ConductorDescent.Interval.LastFrame
public import ConductorDescent.Interval.LastLengths

/-!
# One power label per block

Each prime block is constant after raising to the product
of the three possible primes. The exceptional singleton
is kept separate.
-/

public section

namespace ConductorDescent.Interval.Last

universe u v

open Boundary Finset Time Strict
open scoped Classical

variable {k q r : ℕ} {G : Type u} {A : G → ℂ}

private theorem Slot.nonempty (s : Slot A q) : s.sites.Nonempty :=
  card_pos.mp (by have := s.prime.two_le; have := s.low; omega)

/-- One occupied site used to identify the common power. -/
noncomputable def Slot.pin (s : Slot A q) : G := s.nonempty.choose

theorem Slot.mem (s : Slot A q) : s.pin ∈ s.sites := s.nonempty.choose_spec

/-- The common power label. -/
@[expose]
noncomputable def Slot.label (s : Slot A q) : ℂ := A s.pin ^ 1001

theorem Slot.value (s : Slot A q) {x} (hx : x ∈ s.sites) : A x ^ 1001 = s.label := by
  unfold label
  obtain ⟨u, eq⟩ := s.divides
  rw [eq, pow_mul, pow_mul, s.block.2 x hx s.pin s.mem]

theorem Slot.nz (s : Slot A q) (hk : k ≠ 0) (row : IsRow k A) : s.label ≠ 0 :=
  pow_ne_zero 1001 (letter_ne_zero hk (row _))

theorem Slot.ratio (s : Slot A q) (t : Slot A r) (hk : k ≠ 0) (row : IsRow k A)
    {x y : G} (hx : x ∈ s.sites) (hy : y ∈ t.sites) :
    (A x * star (A y)) ^ 1001 = s.label / t.label := by
  rw [star_eq_inv hk (row _), ← div_eq_mul_inv, div_pow, s.value hx, t.value hy]

variable [Fintype G]

theorem frame (hk : k ≠ 0) (n : Fintype.card G = 24 ∨ Fintype.card G = 26)
    (h : Triple k q A) : Nonempty (Frame A q) := by
  have := shape n h
  have d : q ∣ 1001 := by rcases show q = 11 ∨ q = 13 by omega with rfl | rfl <;> decide
  obtain ⟨X, adj, parts⟩ := h.form
  have size := three_size parts
  obtain ⟨_, a, ha, _, ⟨_, _, b, hb, c, hc, rfl⟩, rfl⟩ := parts
  rcases adj with ⟨_, eq⟩ | ⟨_, eq⟩
  · have len := congrArg Multiset.card eq
    rw [size, card_rowBag, Fintype.card_option] at len
    exact frame_of_injection (B := completedRow A) (Option.some_injective G) (fun _ => rfl)
      (by rw [Fintype.card_option]) (by rw [Fintype.card_option]; omega) h.prime d hk
      ha hb hc eq.le
  have len := congrArg Multiset.card eq
  rw [card_rowBag, Multiset.card_add, Multiset.card_singleton, size] at len
  exact frame_of_injection (B := A) Function.injective_id (fun _ => rfl) (by omega)
    (by omega) h.prime d hk ha hb hc (by rw [eq]; exact le_add_self)

end ConductorDescent.Interval.Last
