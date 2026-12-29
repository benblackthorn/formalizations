module

public import Cyc22EraseLiveThreeZeroProfiles

public section

/- A centered triple has nonsquare second symmetric coefficient exactly
   when its third one vanishes. Opposite second coefficients cannot pass. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Mix
open scoped BigOperators Classical
open Moment Lifts
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

theorem square_class {t : Triad} (st : Separate t) (ct : mass t = 0) :
    e2 t ∈ Half.squares ↔ e3 t ≠ 0 := by
  obtain ⟨a,b,c⟩ := t
  have eq : c = -(a+b) := by
    calc
      _ = mass (a,b,c)-(a+b) := by simp only [mass]; ring
      _ = _ := by rw [ct,zero_sub]
  subst c
  have rule : ∀ i j : Axis, i ≠ j → i ≠ -(i+j) → j ≠ -(i+j) →
      (e2 (i,j,-(i+j)) ∈ Half.squares ↔ e3 (i,j,-(i+j)) ≠ 0) := by decide
  exact rule _ _ st.1 st.2.1 st.2.2

theorem impossible {t s : Triad} (st : Separate t) (ss : Separate s)
    (ct : mass t=0) (cs : mass s=0) (p : e2 t + e2 s=0) (r : e3 t - e3 s=0) : False := by
  have eq : e2 t = -e2 s := by
    calc
      _ = e2 t + e2 s - e2 s := by ring
      _ = _ := by rw [p,zero_sub]
  have b : e2 t ∈ Half.squares ↔ e2 s ∈ Half.squares := by
    rw [square_class st ct,square_class ss cs,sub_eq_zero.mp r]
  have bad : ∀ i : Axis, i ≠ 0 → ¬ (-i ∈ Half.squares ↔ i ∈ Half.squares) := by decide
  rw [eq] at b
  exact bad _ (normalized_e2 ss cs) b

theorem full_row {M : Finset Axis} {t s : Triad}
    (st : Separate t) (ss : Separate s) (z : ∀ n, m n (body M t s)=0)
    (size : M.card=4 ∨ M.card=5) (zero : 0 ∈ M) (one : 1 ∈ M) :
    ∃ c d : Axis, M = Half.arc c d ∧ d ≠ 0 := by
  obtain ⟨p,r,u,v⟩ := score_list M
  have a := zero_score st ss z
  rw [p] at a
  have six : (6:Axis) ≠ 0 := by decide
  rcases profile size zero one ((mul_eq_zero.mp a).resolve_left six) with j|j|j
  · have h : score M mass ≠ 0 ∧ score M mass2 ≠ 0 ∧ score M mass3 ≠ 0 := by
      rw [r,u,v]
      exact ⟨mul_ne_zero six j.1,mul_ne_zero six j.2.1,mul_ne_zero six j.2.2⟩
    obtain ⟨i,k⟩ := high_scores st ss z h
    exact (impossible (keep_separate st _) (keep_separate ss _) (centered t)
      (centered s) i k).elim
  · exact ⟨_,1,j,by decide⟩
  exact ⟨_,-1,j,by decide⟩

theorem no_empty {q : ℂ} {R C : Finset G}
    (hq : IsPrimitiveRoot q 22) (seat : Order.Ready R C)
    (live : Live q R C) (v0 : (doubled R).card=0) : False := by
  obtain ⟨y,st,it⟩ := short_key seat.1.narrow seat.1.beginKeys.1 seat.1.beginKeys.2
  obtain ⟨s,ss,js⟩ := picked_three (holes C)
    ((complementary C seat.1.col).1.trans seat.1.narrow)
  obtain ⟨h,w,line⟩ := live.2.2.2
  have z := Probe.right_view hq line seat.1 (v0.le.trans (Nat.zero_le _)) it js
  have g := Probe.left_view hq line seat.1 (v0.le.trans (Nat.zero_le _)) it js
  have sz : (alone R).card=4 ∨ (alone R).card=5 := by
    have f := alone_size R
    have d := seat.1.wide
    rw [v0, Nat.zero_add] at f
    rw [f]
    exact d
  obtain ⟨first,next⟩ := seat.2.1 v0
  obtain ⟨c,d,e,n⟩ := full_row st ss (ordinary hq st z v0) sz first next
  exact Half.intact hq seat.1 v0 e n st ss z g

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Mix
end
