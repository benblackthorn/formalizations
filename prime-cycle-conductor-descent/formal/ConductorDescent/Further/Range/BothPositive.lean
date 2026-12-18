module

public import ConductorDescent.Further.Range.Forced
import ConductorDescent.Further.Range.Singletons
import ConductorDescent.Interval.Normalization
import ConductorDescent.Interval.PowerImages

/-!
# Both signs cannot be positive

A nonidentity direction common to all lags fixes the second prime.
The singleton puts every label of a full block in one of at most
four positions. Equality in the direction count forbids this.
-/

public section

namespace ConductorDescent.Further.Range

open Boundary ConductorDescent.Interval

universe u

variable {k p q r h : ℕ} {G : Type u} {A B : G → ℂ} {X Y : Multiset ℂ}

open Finset

variable {d j : ℕ} {S T F : Finset ℂ}

private theorem fixed_prime (qp : q.Prime) (rp : r.Prime)
    (many : 1 < F.card) (u : ∀ z ∈ F, z ∈ roots q) (v : ∀ z ∈ F, z ∈ roots r) : r = q := by
  by_contra diff
  have le : F.card ≤ 1 := by
    refine card_le_one.mpr fun x hx y hy => ?_
    have eq (z) (hz : z ∈ F) : z = 1 :=
      coprime_roots ((Nat.coprime_primes rp qp).mpr diff) (v z hz) (u z hz)
    exact (eq x hx).trans (eq y hy).symm
  omega

private theorem crowded (qp : q.Prime) (hi : q ≤ p + 4)
    (size : F.card = p) (sub : ∀ z ∈ F, z ∈ roots q)
    (other : ∀ z ∈ S, z ∉ F ∧ z ∈ roots q) : S.card ≤ 4 := by
  have dis : Disjoint S F := disjoint_left.mpr (fun _ h => (other _ h).1)
  have all : ↑(S ∪ F : Finset ℂ) ⊆ roots q :=
    fun z hz => (mem_union.mp hz).elim (fun m => (other z m).2) (sub z)
  have card := Set.encard_mono all
  rw [encard_roots qp.pos, Set.encard_coe_eq_coe_finsetCard, card_union_of_disjoint dis] at card
  have le : S.card + F.card ≤ q := by exact_mod_cast card
  omega

variable [Group G] [Fintype G]

theorem both_positive (lim : Limits k p A B) (pp : p.Prime) (hb : IsRow k B)
    (size : 1 < Fintype.card G) (rp : r.Prime) (rd : r ∣ k)
    (l : Plus k r A) (v : Plus k r B) : False := by
  obtain ⟨h, eq⟩ := l.length
  rw [mul_comm] at eq
  have len : Fintype.card G = h * r + 1 := by omega
  obtain ⟨S, o, ho, cs, ls, hits⟩ := l.labels rp (dvd_refl _) len
  obtain ⟨T, e, he, ct, lt, _⟩ := v.labels rp (dvd_refl _) len
  let F := fixed S T
  have band : InPrimaryRange p (h * r + 2) := by
    rw [show h * r + 2 = Fintype.card G + 1 by omega]
    exact lim.small
  have left := two_outside lim.odd.pos.ne' lim.row fixed_one (left_ratios (T := T)) ho ls
  have right := two_outside lim.odd.pos.ne' hb fixed_one (right_ratios (S := S)) he lt
  have each (t : G) (ne : t ≠ 1) := positive_lag lim.odd lim.least lim.lo pp rp rd band
    (fixed_one (S := S) (T := T)) (by rw [two_mul]; exact fixed_card cs ct) (lim.lists t ne)
    (by rw [corrected_length, len, Nat.add_assoc]) (by
      rw [outside_lag _ fixed_one]
      exact Nat.add_le_add (left t).1 (right t).1)
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp size
  obtain ⟨t, ne⟩ := exists_ne (1 : G)
  obtain ⟨_, card, sharp, height, _, q, qp, hi, inside, _⟩ := each t ne
  have many : 1 < F.card := card ▸ pp.one_lt
  have other (z) (hz : z ∈ S) : z ∉ F ∧ z ∈ roots q := by
    obtain ⟨x, diff, rfl⟩ := hits z hz
    let s := x⁻¹ * o
    have xs : x * s = o := mul_inv_cancel_left _ _
    have nz : s ≠ 1 := fun w => diff (by simpa only [w, mul_one] using xs)
    obtain ⟨_, _, _, _, cost, b, bp, _, support, cover⟩ := each s nz
    have same := fixed_prime qp bp many inside support
    rw [outside_lag _ fixed_one] at cost
    have used := (right s).1
    have two := (left s).1
    refine ⟨(left s).2 (by omega) x xs, ?_⟩
    rw [← same]
    apply cover
    have hit : A x * star (A (x * s)) ∈ rowBag (correctedList A B s) :=
      Multiset.mem_map.mpr ⟨Sum.inl (some x), mem_univ_val _, rfl⟩
    simpa only [xs, ho, star_one, mul_one] using hit
  have le := crowded qp hi card inside other
  have bound := fixed_card le ct
  have lower := pairs_mono height
  change 20 ≤ pairs h at lower
  change (fixed S T).card ≤ 12 + pairs h + 1 at bound
  omega


end ConductorDescent.Further.Range
