module

public import ConductorDescent.Interval.Small.Eleven.Support

/-!
# There are precisely two prime cycles on nonempty support
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}
variable {n : ℕ} {W : G → ℂ}


theorem gap (ho : Odd k) (cyc : Cycles k X) : X.card = 0 ∨ 3 ≤ X.card := by
  cases cyc with
  | nil => exact .inl rfl
  | cons q _ qp qd _ _ =>
    rw [Multiset.card_add,card_cycleBag]
    exact .inr ((odd_ge_three qp (ho.of_dvd_nat qd)).trans (Nat.le_add_right _ _))

/-- Two cycles of odd prime lengths totaling at most ten, each rotated by a kth root. -/
@[expose]
def Two (k : ℕ) (X : Multiset ℂ) (p r : ℕ) : Prop :=
  p.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ r ∧ p+r ≤ 10 ∧
    ∃ a ∈ roots k, ∃ b ∈ roots k, X = cycleBag p a + cycleBag r b

theorem two (ho : Odd k) (cyc : Cycles k X) (size : X.card ≤ 10)
    (even : 2 ∣ X.card) (pos : 0 < X.card) : ∃ p r, Two k X p r := by
  cases cyc with
  | nil => simp at pos
  | @cons p a pp pd ha Y rest =>
    rw [Multiset.card_add,card_cycleBag] at pos size even
    have op := ho.of_dvd_nat pd
    have lp := odd_ge_three pp op
    cases rest with
    | nil =>
      obtain ⟨i,e⟩ := op
      rw [Multiset.card_zero] at even
      omega
    | @cons r b rp rd hb Z tail =>
      rw [Multiset.card_add,card_cycleBag] at size even
      have orr := ho.of_dvd_nat rd
      have lr := odd_ge_three rp orr
      have zero : Z.card = 0 := by
        obtain ⟨i,e⟩ := op
        obtain ⟨j,g⟩ := orr
        cases tail with
        | nil => rfl
        | @cons s c sp sd hc V last =>
          rw [Multiset.card_add,card_cycleBag] at size even ⊢
          have ls := odd_ge_three sp (ho.of_dvd_nat sd)
          obtain ⟨l,f⟩ := ho.of_dvd_nat sd
          have := gap ho last
          omega
      exact ⟨p,r,pp,rp,lp,lr,by omega,a,ha,b,hb,by
        rw [Multiset.card_eq_zero.mp zero,add_zero]⟩

theorem Wave.two (h : Wave k q A B W) (some : (live W).Nonempty) :
    ∃ p r, Two k (terms W) p r := by
  apply ElevenSites.two h.odd h.cycles <;> rw [mass]
  · exact h.bound
  · exact h.even
  exact card_pos.mpr some

theorem Wave.many (h : Wave k q A B W) (some : (live W).Nonempty) : 6 ≤ (live W).card := by
  obtain ⟨p,r,_,_,a,b,_,x,_,y,_,e⟩ := h.two some
  rw [← mass,e,Multiset.card_add,card_cycleBag,card_cycleBag]
  omega

end ConductorDescent.Interval.Small.ElevenSites
