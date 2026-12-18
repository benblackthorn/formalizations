module

public import ConductorDescent.Interval.NineteenForty

/-!
# The four signed row inventories at nineteen sites

A completed negative row consists of four pentagons or two blocks
of lengths seven and thirteen. Removing the distinguished one in
a positive row leaves two blocks of total length eighteen.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z w : ℂ}

/-- The inventory of a negative row completed by four pentagons. -/
structure Pentagons (k : ℕ) (A : G → ℂ) : Prop where
  neg : rowSum A = -1
  pack : Packing k (rowBag (completedRow A)) [5, 5, 5, 5]

/-- The three alternatives with distinct prime lengths, shorter first. -/
@[expose]
def Mixed (q s : ℕ) : Prop :=
  (q = 7 ∧ s = 13) ∨ (q = 5 ∧ s = 13) ∨ (q = 7 ∧ s = 11)

omit [Group G] in
theorem Pentagons.split (j : Pentagons k A) (hk : k ≠ 0) (n : Fintype.card G = 19) :
    SplitsIntoCycles 4 5 (completedRow A) :=
  j.pack.realize hk (by decide) (by simp) (by rw [Fintype.card_option, n])

private theorem two_of_pair (least : 5 = k.minFac) (h : Packing k X L)
    (len : L.length = 2) (total : L.sum = 18 ∨ L.sum = 20) :
    ∃ q s, Mixed q s ∧ Two k q s X := by
  cases h with
  | nil => simp at len
  | @cons q a Y R qp qd ha tail =>
    cases tail with
    | nil => simp at len
    | @cons r b Z T rp rd hb last =>
      cases last with
      | cons => simp at len
      | nil =>
        simp only [List.sum_cons, List.sum_nil, add_zero] at total
        have l := least.trans_le (Nat.minFac_le_of_dvd qp.two_le qd)
        have u := least.trans_le (Nat.minFac_le_of_dvd rp.two_le rd)
        have := prime_to_sixteen qp l (by omega)
        have := prime_to_sixteen rp u (by omega)
        rcases le_total q r with qr | rq
        · exact ⟨q, r, by unfold Mixed; omega, qd, rd, a, ha, b, hb, by rw [add_zero]⟩
        exact ⟨r, q, by unfold Mixed; omega, rd, qd, b, hb, a, ha, by rw [add_zero, add_comm]⟩

theorem Pair.shape (h : Pair k A B) (sign : rowSum A = -1 ∨ rowSum A = 1) :
    Pentagons k A ∨ ∃ q s, Mixed q s ∧ Double k q s A := by
  have n := h.size
  obtain ⟨X, adj, cyc⟩ :=
    adjusted_of_bound h.odd h.least (by decide) (by omega) (by omega) h.row sign
  obtain ⟨L, pack⟩ := lengths cyc
  have sz := adj.size
  have total := pack.total
  have parity := parity h.odd pack
  obtain ⟨_,_,_⟩ := budget h.least pack
  rcases show L.length = 2 ∨ (L.length = 4 ∧ L.count 5 = 4 ∧ X.card = 20) by omega with
    two | ⟨four, all, card⟩
  · obtain ⟨q, s, mixed, parts⟩ := two_of_pair h.least pack two (by omega)
    refine .inr ⟨q, s, mixed, ?_, ?_, ?_, ?_, X, adj, parts⟩
    · rcases mixed with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    · rcases mixed with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    · have := h.least
      unfold Mixed at mixed
      omega
    unfold Mixed at mixed
    omega
  obtain ⟨neg, rfl⟩ := adj.minus (by omega)
  have eq : L = List.replicate 4 5 :=
    List.eq_replicate_iff.mpr ⟨four, fun _ mem => all_five (all.trans four.symm) mem⟩
  rw [eq] at pack
  exact .inl ⟨neg, pack⟩

end ConductorDescent.Interval.Nineteen
