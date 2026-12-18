module

public import ConductorDescent.Applications.LowBridge
public import ConductorDescent.Applications.LowVisibility
import ConductorDescent.Applications.LowProfiles
import ConductorDescent.Applications.LowSupport
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Exhausting all wide low rows by their weights

Saturation of the upper bound proves coverage of every wide row.
Each covered row has both digit directions visible, so any possible
mate must also be wide and hence covered.
-/

public section

namespace ConductorDescent.Nineteen.Low

/-- No compatible pair within a proposed list of low rows. -/
@[expose]
def Separated (S : Finset Word) : Prop := ∀ u ∈ S, ∀ v ∈ S, ¬ Coupled u v

/-- A separated collection which saturates the combinatorial bound. -/
@[expose]
def Roster : Prop :=
  ∃ S : Finset Word, (∀ u ∈ S, Candidate u) ∧ Separated S ∧ ∑ u ∈ S, mass u = 632215584

private theorem covers (S : Finset Word) (hs : ∀ u ∈ S, Candidate u)
    (hk : ∑ u ∈ S, mass u = 632215584) (y : Word) (hy : Good y) (hw : Wide y) :
    ∃ u ∈ S, ∃ w ∈ seats u, seated u w = y := by
  classical
  let placeAll : (Σ _ : Word, Coordinates) → Word := fun x => seated x.1 x.2
  let rows := S.sigma (fun u => seats u)
  have hi : Set.InjOn placeAll ↑rows := by
    rintro ⟨u, w⟩ hx ⟨v, z⟩ hy' he
    obtain ⟨hu, h₁⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hv, h₂⟩ := Finset.mem_sigma.mp hy'
    obtain ⟨ha, hb⟩ := distinguish (hs u hu) (hs v hv) h₁ h₂ he
    change u = v at ha
    change w = z at hb
    rw [ha, hb]
  have hc : (rows.image placeAll).card = 632215584 * 19 := by
    rw [Finset.card_image_of_injOn hi]
    unfold rows
    simp only [Finset.card_sigma, seat_card, ← Finset.sum_mul, hk]
  have hm : y ∈ rows.image placeAll := by
    by_contra hn
    have he : (insert y (rows.image placeAll)).card ≤ 632215584 * 19 := by
      apply wide_bound
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ⟨hy, hw⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hu, h₁⟩ := Finset.mem_sigma.mp hx
      exact placed_domain (hs _ hu) h₁
    rw [Finset.card_insert_of_notMem hn, hc] at he
    omega
  obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hm
  obtain ⟨hu, h₁⟩ := Finset.mem_sigma.mp hx
  exact ⟨_, hu, _, h₁, he⟩

private theorem first_narrow (h : Roster) {x y : Word}
    (hx : Good x) (hy : Good y) (hc : Coupled x y) : ¬ Wide x := by
  intro hwide
  obtain ⟨S, hs, hn, hk⟩ := h
  obtain ⟨u, hu, w, hw, rfl⟩ := covers S hs hk x hx hwide
  have hy' := (hc.both (placed_both (hs u hu) hw)).wide hy
  obtain ⟨v, hv, z, hz, rfl⟩ := covers S hs hk y hy hy'
  exact hn u hu v hv (hc.original (hs u hu) (hs v hv) hw hz)

theorem binary_of_roster (h : Roster) : BinarySupport (CyclicTime 19) :=
  binary_of_narrow fun _ _ hu hv hc =>
    ⟨first_narrow h hu hv hc, first_narrow h hv hu hc.swap⟩

end ConductorDescent.Nineteen.Low
