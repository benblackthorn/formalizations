module

public import ConductorDescent.Interval.TimeBands
public import ConductorDescent.Interval.TimeWeights

/-!
# Two outside lengths after the seventh power

At length fifty-six with least prime seven, any departure from
sevens requires two distinct outside primes. With at most
twenty-five labels, only eleven and thirteen are possible, with
one projected set of each length.
-/

public section

namespace ConductorDescent.Interval.Time

universe u v

open Boundary Finset
open scoped Classical

variable {k q : ℕ} {X : Multiset ℂ} {L : List ℕ} {S T U : Finset ℂ}

private theorem two_primes {r : ℕ} (qp : q.Prime) (rp : r.Prime)
    (l : 11 ≤ q) (h : 11 ≤ r) (ne : q ≠ r) (cap : q + r ≤ 26) :
    (q = 11 ∧ r = 13) ∨ (q = 13 ∧ r = 11) := by
  have test : ∀ i : Fin 16, 11 ≤ i.val → i.val.Prime → i.val = 11 ∨ i.val = 13 := by decide
  have a := test ⟨q, by omega⟩ l qp
  have b := test ⟨r, by omega⟩ h rp
  dsimp only at a b
  omega

theorem Packing.both (h : Packing k X L) (hk : 0 < k) (least : 7 = k.minFac)
    (size : L.sum = 56) (all : ∀ z ∈ X, z ^ 7 ∈ S) (few : S.card ≤ 25)
    (mem : q ∈ L) (ne : q ≠ 7) :
    ∃ T U, Band S 11 T ∧ Band S 13 U := by
  obtain ⟨r, hr, diff, qr⟩ := h.another least size mem ne
  obtain ⟨qp, qd, _⟩ := h.part mem
  obtain ⟨rp, rd, _⟩ := h.part hr
  obtain ⟨T, u⟩ := h.band hk.ne' mem (mt (Nat.prime_dvd_prime_iff_eq qp (by decide)).mp ne) all
  obtain ⟨U, v⟩ := h.band hk.ne' hr (mt (Nat.prime_dvd_prime_iff_eq rp (by decide)).mp diff) all
  have cap := u.room v qp rp qr.symm
  rcases two_primes qp rp (prime_low least qp qd ne) (prime_low least rp rd diff)
      qr.symm (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨T, U, u, v⟩
  · exact ⟨U, T, v, u⟩

theorem Band.options (eleven : Band S 11 T) (few : S.card ≤ 25)
    (other : Band S q U) (qp : q.Prime) (lo : 11 ≤ q) :
    q = 11 ∨ q = 13 := by
  by_cases ne : q = 11
  · exact .inl ne
  have cap := other.room eleven qp (by decide) ne
  have := two_primes qp (by decide : Nat.Prime 11) lo (by decide) ne (by omega)
  omega

theorem Packing.at_most_one (h : Packing k X L) (hk : 0 < k) (least : 7 = k.minFac)
    (size : L.sum = 56) (all : ∀ z ∈ X, z ^ 7 ∈ S) (few : S.card ≤ 25)
    (eleven : Band S 11 T) : L.count 13 ≤ 1 := by
  by_cases hit : 13 ∈ L
  · have res := weights (by decide : Nat.Prime 11) (by decide) (by decide) (by decide)
      size hit (by
        intro r hr
        by_cases eq : r = 7
        · exact .inl eq
        obtain ⟨rp, dv, _⟩ := h.part hr
        obtain ⟨U, line⟩ := h.band hk.ne' hr
          (mt (Nat.prime_dvd_prime_iff_eq rp (by decide)).mp eq) all
        exact .inr (eleven.options few line rp (prime_low least rp dv eq)).symm)
    omega
  rw [List.count_eq_zero.mpr hit]
  decide

end ConductorDescent.Interval.Time
