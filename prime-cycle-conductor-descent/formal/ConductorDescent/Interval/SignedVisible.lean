module

public import ConductorDescent.Interval.SignedExpense

/-!
# Finding a mixed direction on an outside axis

The equal-length edges leave at least six labels uncovered at
eighteen and at least two at sixteen. The only tight case at
sixteen would use both singleton terms on an eleven-cycle. Its
complement has length twenty-three, so some further cycle would
have to be outside as well.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm Further.Range
open scoped Classical

universe u

variable {k r : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {L : Layout k A} {R : Layout k B} {t : G} {h z : ℂ} {X : Multiset ℂ}

theorem outside_part (least : 5 = k.minFac) (cy : Cycles k X) (no : ¬ Short k X) :
    ∃ r z Y, r.Prime ∧ r ∣ k ∧ z ∈ roots k ∧ 11 ≤ r ∧ Cycles k Y ∧
      X = cycleBag r z + Y := by
  induction cy with
  | nil => exact (no ⟨0,0,by simp,.nil,.nil⟩).elim
  | @cons q a qp qd ha U u ih =>
    by_cases big : 11 ≤ q
    · exact ⟨q,a,U,qp,qd,ha,big,u,rfl⟩
    have low := Nat.minFac_le_of_dvd qp.two_le qd
    have choice : q = 5 ∨ q = 7 := by
      have e : q ≠ 6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) qp
      have f : q ≠ 8 := by rintro rfl; exact (by decide : ¬ Nat.Prime 8) qp
      have g : q ≠ 9 := by rintro rfl; exact (by decide : ¬ Nat.Prime 9) qp
      have h : q ≠ 10 := by rintro rfl; exact (by decide : ¬ Nat.Prime 10) qp
      omega
    have miss : ¬ Short k U := by
      rintro ⟨S,T,rfl,s,u⟩
      apply no
      rcases choice with e | e
      · exact ⟨_,_,(add_assoc _ _ _).symm,.cons q a qp qd ha e s,u⟩
      exact ⟨_,_,add_left_comm _ _ _,s,.cons q a qp qd ha e u⟩
    obtain ⟨r,z,Y,rp,rd,hz,b,tail,eq⟩ := ih miss
    exact ⟨r,z,_,rp,rd,hz,b,.cons q a qp qd ha tail,by rw [eq,add_left_comm]⟩

omit [Group G] in
theorem pure_size (L : Layout k A) (R : Layout k B) (rp : r.Prime)
    (mix : L.p ≠ L.q ∨ R.p ≠ R.q) :
    r ≤ (axis r \ (L.equal ∪ R.equal)).card + 1 +
      (if Fintype.card G = 16 then 8 else 4) := by
  have a := L.shape
  have b := R.shape
  unfold Shape at a b
  have e := card_sdiff_add_card_inter (axis r) (L.equal ∪ R.equal)
  rw [axis_size rp] at e
  have upper := (card_le_card (inter_subset_right (s₁ := axis r) (s₂ := L.equal ∪ R.equal))).trans
    ((card_union_le _ _).trans (Nat.add_le_add L.equal_bound R.equal_bound))
  by_cases l : L.p = L.q <;> by_cases d : R.p = R.q <;>
    simp only [l,d,ite_true,ite_false] at upper <;> split <;> omega

theorem Tile.visible (tile : Tile k A B t r z) (L : Layout k A) (R : Layout k B)
    (hk : 0 < k) (least : 5 = k.minFac) (big : 11 ≤ r) (mix : L.p ≠ L.q ∨ R.p ≠ R.q) :
    ∃ q, q.Prime ∧ 11 ≤ q ∧ ∃ h ∈ axis q, h ∉ L.equal ∪ R.equal ∧ h ∈ L.edges ∪ R.edges := by
  by_contra! bad
  have low {q : ℕ} {w : ℂ} (tile : Tile k A B t q w) (b : 11 ≤ q) :
      q ≤ cost L R t (cycleBag q w) + 1 + (if Fintype.card G = 16 then 8 else 4) := by
    have sub : axis q \ (L.equal ∪ R.equal) ⊆ axis q \ (L.edges ∪ R.edges) := by
      intro d hd
      obtain ⟨hit,miss⟩ := mem_sdiff.mp hd
      exact mem_sdiff.mpr ⟨hit,bad q tile.prime b d hit miss⟩
    have := (card_le_card sub).trans (tile.expense L R hk least b)
    have := pure_size L R tile.prime mix
    omega
  have a := L.shape
  have b := R.shape
  unfold Shape at a b
  have first := low tile big
  have cap := tile.cost_le L R
  have n : Fintype.card G = 16 := by split at first <;> omega
  rw [ite_eq_left n] at first
  have size : r = 11 := by omega
  obtain ⟨U,u,eq⟩ := tile.tail
  have no : ¬ Short k U := by
    rintro ⟨S,T,rfl,s,v⟩
    have len := corrected_length A B t
    rw [eq,Multiset.card_add,card_cycleBag,Multiset.card_add] at len
    have := s.divides
    have := v.divides
    omega
  obtain ⟨q,w,Y,qp,qd,hw,qb,cy,rfl⟩ := outside_part least u no
  have next : Tile k A B t q w :=
    ⟨qp,qd,hw,_,.cons r z tile.prime tile.divides tile.letter cy,by rw [eq,add_left_comm]⟩
  have last := low next qb
  rw [ite_eq_left n] at last
  have total := allowance L R t
  rw [eq,cost_add,cost_add] at total
  omega

end ConductorDescent.Interval.SignedEven
