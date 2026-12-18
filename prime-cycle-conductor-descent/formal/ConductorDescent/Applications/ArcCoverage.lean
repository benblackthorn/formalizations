module

public import ConductorDescent.Applications.ArcCopies
import ConductorDescent.Applications.ArcBound
import Mathlib.Data.Finset.Sigma

/-!
# Exact coverage by rotation weights

An injection of the weighted representatives fills the upper
bound on parity arrays. Every admissible array therefore has
a representative and a choice of the three parameters.
-/

public section

namespace ConductorDescent.Pentagon.Parity

private theorem fill (O : ℕ → Finset Choice) (hm : ∀ x, (O x).card = mass x)
    (ho : ∀ {x p}, p ∈ O x → Valid x p) (S : Finset ℕ) (hS : ∀ x ∈ S, Admits x)
    (hc : ∑ x ∈ S, mass x = 17840040) {F : Row} (hf : Good F) :
    ∃ x ∈ S, ∃ p, Valid x p ∧ copy x p = F := by
  classical
  let T : Finset (Σ _ : ℕ, Choice) := S.sigma O
  let f := fun z : Σ _ : ℕ, Choice => copy z.1 z.2
  have hinj : Set.InjOn f ↑T := by
    rintro ⟨x,p⟩ hp ⟨y,q⟩ hq he
    obtain ⟨hx,hp⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hy,hq⟩ := Finset.mem_sigma.mp hq
    obtain ⟨rfl,rfl⟩ := independent (x := x) (y := y) (p := p) (q := q)
      (hS x hx) (hS y hy) (ho hp) (ho hq) he
    rfl
  have hs : (T.image f).card = 17840040 := by
    rw [Finset.card_image_of_injOn hinj]
    simp only [T, Finset.card_sigma, hm, hc]
  obtain ⟨U,hu,hU⟩ := upper
  have sub : T.image f ⊆ U := by
    intro G hg
    obtain ⟨⟨x,p⟩,hp,rfl⟩ := Finset.mem_image.mp hg
    exact hU _ (image_good p.1 p.2.1 p.2.2 (hS x (Finset.mem_sigma.mp hp).1).2.good)
  have he := Finset.eq_of_subset_of_card_le sub (hu.trans hs.symm.le)
  obtain ⟨⟨x,p⟩,hp,he⟩ := Finset.mem_image.mp (show F ∈ T.image f by rw [he]; exact hU F hf)
  exact ⟨x, (Finset.mem_sigma.mp hp).1, p, ho (Finset.mem_sigma.mp hp).2, he⟩

theorem cover (S : Finset ℕ) (hS : ∀ x ∈ S, Admits x)
    (hc : ∑ x ∈ S, mass x = 17840040) {F : Row} (hf : Good F) :
    ∃ x ∈ S, ∃ p, Valid x p ∧ copy x p = F :=
  fill options options_card (@allowed) S hS hc hf

end ConductorDescent.Pentagon.Parity
