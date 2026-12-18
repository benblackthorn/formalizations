module

public import ConductorDescent.Interval.SevenCross
import ConductorDescent.Interval.ShortLengths

/-!
# A heptagon cannot occur in a decomposition

The remaining eleven entries would include a pentagon or form an
eleven-cycle. The first case contains the forbidden pair of incomplete
polygons. The second requires at least seventeen cubes.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary Finset

variable {k p q : ℕ} {S : Finset ℂ} {X Y : Multiset ℂ} {a b : ℂ}

private theorem trim {A : Finset ℂ} (cop : p.Coprime q) (pos : 0 < p)
    (card : A.card = p) (power : ∀ z ∈ A, z ^ p = a) (b : ℂ) :
    ∃ T : Finset ℂ, T ⊆ A ∧ p - 1 ≤ T.card ∧ ∀ z ∈ T, z ^ p = a ∧ z ^ q ≠ b := by
  have one : (A.filter fun z => z ^ q = b).card ≤ 1 := by
    refine card_le_one.mpr (fun x hx y hy => ?_)
    obtain ⟨l, r⟩ := mem_filter.mp hx
    obtain ⟨u, v⟩ := mem_filter.mp hy
    exact equal_powers cop pos ((power _ l).trans (power _ u).symm) (r.trans v.symm)
  refine ⟨_, filter_subset (fun z => ¬ z ^ q = b) A, ?_, ?_⟩
  · have := card_filter_add_card_filter_not (s := A) (fun z => z ^ q = b)
    omega
  · intro z hz
    exact ⟨power _ (mem_filter.mp hz).1, (mem_filter.mp hz).2⟩

private theorem eleven (ko : Odd k) (least : 3 = k.minFac) (cyc : Cycles k Y)
    (len : Y.card = 11) :
    ∃ c ∈ roots k, cycleBag 5 c ≤ Y ∨ cycleBag 11 c ≤ Y := by
  cases cyc with
  | nil => simp at len
  | @cons p b pp pd hb Z tail =>
    rw [Multiset.card_add, card_cycleBag] at len
    by_cases empty : Z.card = 0
    · exact ⟨b, hb, .inr (by rw [show p = 11 by omega]; exact le_self_add)⟩
    have lp := odd_ge_three pp (ko.of_dvd_nat pd)
    obtain ⟨i, hi⟩ := ko.of_dvd_nat pd
    obtain ⟨r, s, rp, sp, rd, sd, sum, c, hc, d, hd, eq⟩ :=
      two_of_even ko least tail (by omega) ⟨5 - i, by omega⟩ (by omega)
    have lr := odd_ge_three rp (ko.of_dvd_nat rd)
    have ls := odd_ge_three sp (ko.of_dvd_nat sd)
    obtain ⟨j, hj⟩ := ko.of_dvd_nat rd
    obtain ⟨m, hm⟩ := ko.of_dvd_nat sd
    rcases (show p = 5 ∨ r = 5 ∨ s = 5 by omega) with rfl | rfl | rfl
    · exact ⟨b, hb, .inl le_self_add⟩
    · exact ⟨c, hc, .inl (by rw [eq]; exact le_self_add.trans le_add_self)⟩
    · exact ⟨d, hd, .inl (by rw [eq]; exact le_add_self.trans le_add_self)⟩

theorem Restricted.no_seven (h : Restricted S) (ko : Odd k) (least : 3 = k.minFac)
    (all : ∀ z ∈ X, z ^ 3 ∈ S) (size : X.card = 18)
    (ha : a ∈ roots k) (cyc : Cycles k Y) (eq : X = cycleBag 7 a + Y) : False := by
  obtain ⟨A, sa, ca, pa⟩ := images ko.pos.ne' ha (by decide : Nat.Prime 7)
    (by decide) (by rw [eq]; exact le_self_add) all
  have len : Y.card = 11 := by
    rw [eq, Multiset.card_add, card_cycleBag] at size
    omega
  obtain ⟨b, hb, five | high⟩ := eleven ko least cyc len
  · obtain ⟨B, sb, cb, pb⟩ := images ko.pos.ne' hb (by decide : Nat.Prime 5) (by decide)
      (five.trans (by rw [eq]; exact le_add_self)) all
    obtain ⟨U, su, cu, pu⟩ := trim (by decide : Nat.Coprime 7 5) (by decide) ca pa ((b ^ 5) ^ 3)
    obtain ⟨V, sv, cv, pv⟩ := trim (by decide : Nat.Coprime 5 7) (by decide) cb pb ((a ^ 7) ^ 3)
    exact h.no_cross (su.trans sa) (sv.trans sb) cu cv pu pv
  · obtain ⟨B, sb, cb, pb⟩ := images ko.pos.ne' hb (by decide : Nat.Prime 11) (by decide)
      (high.trans (by rw [eq]; exact le_add_self)) all
    have meet : (A ∩ B).card ≤ 1 := by
      refine card_le_one.mpr (fun x hx y hy => ?_)
      obtain ⟨l, r⟩ := mem_inter.mp hx
      obtain ⟨u, v⟩ := mem_inter.mp hy
      exact equal_powers (by decide : Nat.Coprime 7 11) (by decide) ((pa _ l).trans (pa _ u).symm)
        ((pb _ r).trans (pb _ v).symm)
    have le := (card_le_card (union_subset sa sb)).trans h.1
    have := card_union_add_card_inter A B
    omega

end ConductorDescent.Interval.Triangles
