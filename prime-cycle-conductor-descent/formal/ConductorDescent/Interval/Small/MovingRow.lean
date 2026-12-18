module

public import ConductorDescent.Interval.Small.MovingPower
import ConductorDescent.Interval.Small.Moving
import ConductorDescent.SmallNorm.BlockLabels
import ConductorDescent.Interval.AssemblyBags

/-!
# The three cycles of the adjusted companion row
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

namespace SingleShift

variable {y z : ℕ}

theorem few_labels (adj : Adjusted B X) (tri : Three k 5 y z X)
    (ys : y = 5 ∨ y = 7) (zs : z = 5 ∨ z = 7) (fd : 5 ∣ m) (sd : 7 ∣ m) :
    (powerImage m (rowBag B)).card ≤ 4 := by
  have test (v : ℕ) (h : v = 5 ∨ v = 7) : v.Prime ∧ v ∣ m := by
    rcases h with rfl | rfl
    · exact ⟨by decide, fd⟩
    · exact ⟨by decide, sd⟩
  have yd := test _ ys
  have zd := test _ zs
  have size := tri.labels (by decide) yd.1 zd.1 fd yd.2 zd.2
  rcases adj with ⟨_, rfl⟩ | ⟨_, eq⟩
  · apply le_trans _ (size.trans (by decide : 3 ≤ 4))
    exact card_le_card (labels_mono m (by rw [Assembly.completed]; exact Multiset.le_cons_self _ _))
  rw [eq]
  apply (labels_add m _ _).trans
  simpa [powerImage] using (Nat.add_le_add_left size 1)

theorem exclude [Group G] (hk : 0 < k) (row : IsRow k B)
    (cases : Fintype.card G = 16 ∧ p = 5 ∨ Fintype.card G = 18 ∧ p = 7)
    (adj : Adjusted B X) (tri : Three k 5 y z X)
    (ys : y = 5 ∨ y = 7) (zs : z = 5 ∨ z = 7) (order : y ≤ z) (length : 5 + y + z = X.card)
    (fd : 5 ∣ m * p) (sd : 7 ∣ m * p)
    (bp : ∀ x, (B x ^ m) ^ p = 1)
    (small : p ∣ m → powerCount m 1 (rowBag B) < Fintype.card G)
    (move : ∀ t : G, t ≠ 1 → powerCount m 1 (products t B) = Fintype.card G ∨
      powerCount m 1 (products t B) + moved p m = Fintype.card G) : False := by
  obtain ⟨s, _, dv, dc, total⟩ := moved_total hk row move
  have test (v : ℕ) (h : v = 5 ∨ v = 7) : v.Prime ∧ v ∣ m * p := by
    rcases h with rfl | rfl
    · exact ⟨by decide, fd⟩
    · exact ⟨by decide, sd⟩
  have pp := (test p (by omega)).1
  have yd := test _ ys
  have zd := test _ zs
  have all (x : ℂ) (mem : x ∈ rowBag B) : (x ^ m) ^ p = 1 := by
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp mem
    exact bp i
  have pow (x : ℂ) (mem : x ∈ X) : (x ^ m) ^ p = 1 := by
    rcases adj with ⟨_, rfl⟩ | ⟨_, eq⟩
    · rw [Assembly.completed] at mem
      rcases Multiset.mem_cons.mp mem with rfl | h
      · simp
      exact all _ h
    exact all _ (by rw [eq]; exact Multiset.mem_add.mpr (.inr mem))
  have eq := tally hk pp (by decide) yd.1 zd.1 fd yd.2 zd.2 tri pow
  apply incompatible cases ys zs order small dv dc total eq
  have one : powerCount m 1 {1} = 1 := by simp [powerCount]
  rcases adj with ⟨_, rfl⟩ | ⟨_, same⟩
  · left
    rw [Assembly.completed, ← Multiset.singleton_add, add_unit_links, powerCount_add, one]
    rw [Assembly.completed, Multiset.card_cons, card_rowBag] at length
    omega
  right
  rw [same, add_unit_links, powerCount_add, one]
  have sz := card_rowBag B
  rw [same, Multiset.card_add, Multiset.card_singleton] at sz
  omega

end SingleShift

end ConductorDescent.Interval.Small
