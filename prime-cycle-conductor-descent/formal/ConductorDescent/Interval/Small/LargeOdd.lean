module

public import ConductorDescent.Interval.Small.MarkedCuts
public import ConductorDescent.Interval.Small.ShortFives
import ConductorDescent.Interval.StrictCapacity
import ConductorDescent.SmallNorm.Forty
import ConductorDescent.Interval.PackSize

/-!
# Large blocks use up the available cycles at orders fifteen and seventeen
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

variable {S T U V : Finset G} {t : G}

variable [Group G]

theorem five_packing (ko : Odd k) (least : 5 = k.minFac) (hi : Fintype.card G ≤ 19)
    (pair : (A, B) ∈ legendrePairs k G) (ne : t ≠ 1) :
    ∃ L, Packing k (rowBag (correctedList A B t)) L ∧
      L.sum = 2 * (Fintype.card G + 1) ∧ L.length ≤ 2 * ((Fintype.card G + 1) / 5) := by
  obtain ⟨L, h⟩ := lengths (five_lags ko least hi pair t ne)
  exact ⟨L, h, h.total.trans (corrected_length _ _ _), h.limit ko least (corrected_length _ _ _)⟩

theorem rectangle_bound (hk : k ≠ 0) (row : IsRow k A) (qp : q.Prime) (rp : r.Prime)
    (ne : q ≠ r) (dis : Disjoint S T) (l : Block A q S) (u : Block A r T)
    (bound : ∀ t : G, t ≠ 1 → ∃ L, Packing k (rowBag (correctedList A B t)) L ∧ L.length ≤ m + 2) :
    (S.card - 1) * (T.card - 1) ≤ (Fintype.card G - 1) * m := by
  obtain ⟨U, us, V, vt, a, b, all⟩ := free_rectangle hk row qp rp ne l u
  refine (Nat.mul_le_mul (show S.card - 1 ≤ U.card by omega)
    (show T.card - 1 ≤ V.card by omega)).trans (capacity (dis.mono us vt) ?_)
  intro t nt
  obtain ⟨L, pack, size⟩ := bound t nt
  have := fewer_cuts hk row qp rp ne (small_block l us) (small_block u vt) pack
    (fun x hx hy p hp => all x hx (x * t) hy p (pack.part hp).1)
  omega

theorem large_five_block (ko : Odd k) (least : 5 = k.minFac)
    (nr : Fintype.card G = 15 ∧ r = 11 ∨ Fintype.card G = 17 ∧ r = 13)
    (pair : (A, B) ∈ legendrePairs k G) (h : Double k 5 r A) : False := by
  obtain ⟨S, T, dis, l, u, a, b, total, _⟩ := h.blocks ko.pos.ne'
  have bound : ∀ t : G, t ≠ 1 →
      ∃ L, Packing k (rowBag (correctedList A B t)) L ∧ L.length ≤ 2 + 2 := by
    intro t ne
    obtain ⟨L, pack, size, lim⟩ := five_packing ko least (by omega) pair ne
    have mem := h.present ko.pos.ne' pair.1 pack (by omega)
    obtain ⟨_, ⟨i, parity⟩, cap⟩ := pack.reserve ko least
    have := cap _ mem
    exact ⟨L, pack, by omega⟩
  have high := rectangle_bound ko.pos.ne' pair.1 h.left h.right (by omega) dis l u bound
  rcases le_or_gt 5 S.card with big | small
  · have := (Nat.mul_le_mul (show 4 ≤ S.card - 1 by omega)
      (show r - 2 ≤ T.card - 1 by omega)).trans high
    omega
  have := (Nat.mul_le_mul (show 3 ≤ S.card - 1 by omega)
    (show r - 1 ≤ T.card - 1 by omega)).trans high
  omega

theorem odd_15_17 (ko : Odd k) (least : 5 = k.minFac)
    (n : Fintype.card G = 15 ∨ Fintype.card G = 17)
    (pair : (A, B) ∈ legendrePairs k G) (s : rowSum A = -1 ∨ rowSum A = 1) :
    (Fintype.card G = 15 ∧ Double k 7 7 A) ∨
      (Fintype.card G = 17 ∧ (Double k 5 11 A ∨ Double k 7 11 A)) := by
  obtain ⟨q, r, h⟩ := double_of_bound ko least (by decide) (by omega) (by omega) (by omega)
    ⟨Fintype.card G / 2, by omega⟩ pair.1 s
  have := h.sorted
  have := h.total
  have := h.lower least
  have := small_primes h.left (by omega) (by omega)
  have := small_primes h.right (by omega) (by omega)
  rcases n with n | n
  · refine .inl ⟨n, ?_⟩
    by_cases l : q = 5
    · subst q
      exact (large_five_block ko least (.inl ⟨n, by omega⟩) pair h).elim
    obtain rfl : q = 7 := by omega
    obtain rfl : r = 7 := by omega
    exact h
  refine .inr ⟨n, ?_⟩
  by_cases big : r = 13
  · obtain rfl : q = 5 := by omega
    exact (large_five_block ko least (.inr ⟨n, big⟩) pair h).elim
  obtain rfl : r = 11 := by omega
  rcases (show q = 5 ∨ q = 7 by omega) with rfl | rfl
  · exact .inl h
  exact .inr h

end ConductorDescent.Interval.Small
