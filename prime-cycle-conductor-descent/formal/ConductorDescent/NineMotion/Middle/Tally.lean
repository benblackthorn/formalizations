module

public import ConductorDescent.NineMotion.Middle.Population
import Mathlib.Data.Finset.Card

/-!
# Lower bounds certified by ordered lists

Adjacent blocks may leave gaps. We need only that their
intervals do not overlap and that all entries claimed in
one block are distinct.
-/

public section

namespace ConductorDescent.NineMotion.Middle

open Finset

/-- At least m different entries of [a,b) have property P. -/
def Tally (P : ℕ → Prop) (a b m : ℕ) : Prop :=
  ∃ S : Finset ℕ, S.card = m ∧ ∀ t ∈ S, a ≤ t ∧ t < b ∧ P t

namespace Tally

variable {P Q : ℕ → Prop} {a b c d k m n : ℕ}

theorem join (h : Tally P a b m) (g : Tally P c d n) (hc : b ≤ c) (ab : a ≤ b) (cd : c ≤ d)
    (he : m + n = k) : Tally P a d k := by
  obtain ⟨S,hs,us⟩ := h
  obtain ⟨T,ht,ut⟩ := g
  have hd : Disjoint S T := by
    apply disjoint_left.mpr
    intro t u v
    have := us t u
    have := ut t v
    omega
  refine ⟨S ∪ T,by rw [card_union_of_disjoint hd,hs,ht,he],?_⟩
  intro t mem
  rcases mem_union.mp mem with js|jt
  · obtain ⟨h₁,h₂,h₃⟩ := us t js
    exact ⟨h₁,by omega,h₃⟩
  obtain ⟨h₁,h₂,h₃⟩ := ut t jt
  exact ⟨by omega,h₂,h₃⟩

theorem list {s : Finset ℕ} (f : ℕ → ℕ) (hs : s.card = m)
    (hb : ∀ i ∈ s, a ≤ f i ∧ f i < b ∧ P (f i))
    (ho : ∀ i ∈ s, ∀ j ∈ s, i < j → f i < f j) : Tally P a b m := by
  have hin : Set.InjOn f ↑s := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact ((ho i hi j hj h).ne he).elim
    · exact h
    exact ((ho j hj i hi h).ne he.symm).elim
  refine ⟨s.image f, (card_image_iff.mpr hin).trans hs, ?_⟩
  intro t ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  exact hb i hi

theorem cover (hp : Tally P a b m) (hq : Tally Q c d n)
    {A : ℕ → Prop} (hs : ∀ x, P x → A x) (ht : ∀ x, Q x → A x) (hd : ∀ x, P x → ¬Q x)
    (bound : ∀ S : Finset ℕ, (∀ x ∈ S, A x) → S.card ≤ m+n) {x : ℕ} (hx : A x) :
    P x ∨ Q x := by
  obtain ⟨S,cs,us⟩ := hp
  obtain ⟨T,ct,ut⟩ := hq
  have sep : Disjoint S T := disjoint_left.mpr fun {i} u v =>
    hd i (us i u).2.2 (ut i v).2.2
  have mem : x ∈ S ∪ T := by
    by_contra hn
    have h := bound (insert x (S ∪ T)) (by
      intro t ht'
      rcases mem_insert.mp ht' with rfl|hj
      · exact hx
      rcases mem_union.mp hj with u|v
      · exact hs t (us t u).2.2
      exact ht t (ut t v).2.2)
    rw [card_insert_of_notMem hn,card_union_of_disjoint sep,cs,ct] at h
    omega
  exact (mem_union.mp mem).imp (fun u => (us x u).2.2) (fun v => (ut x v).2.2)

end Tally

end ConductorDescent.NineMotion.Middle
