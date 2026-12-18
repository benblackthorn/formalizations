module

public import ConductorDescent.Applications.NativeBridge
import ConductorDescent.Applications.NativeTotal
public import ConductorDescent.Applications.NativeInjection
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Completeness by counting placements

Each representative accounts for a disjoint family of words.
If their total reaches the elementary upper bound, every flat
word belongs to one of these families. Complementarity then
descends to two of the representatives.
-/

public section

namespace ConductorDescent.Nineteen

/-- No two words in the finite set have complementary histograms,
including a word compared with itself. -/
@[expose]
def Separated (S : Finset Word) : Prop := ∀ u ∈ S, ∀ v ∈ S, ¬ Paired u v

/-- A finite certificate for the native comparison. -/
@[expose]
def Roster : Prop :=
  ∃ S : Finset Word, (∀ u ∈ S, Canonical u) ∧ Separated S ∧ ∑ u ∈ S, mass u = 3216213000

private theorem covers (S : Finset Word) (hs : ∀ u ∈ S, Canonical u)
    (hk : ∑ u ∈ S, mass u = 3216213000) (y : Word) (hy : Flat y) :
    ∃ u ∈ S, ∃ w ∈ seats u, seated u w = y := by
  classical
  let placeAll : (Σ _ : Word, Coordinates) → Word := fun x => seated x.1 x.2
  let rows := S.sigma (fun u => seats u)
  have hi : Set.InjOn placeAll ↑rows := by
    rintro ⟨u, w⟩ hx ⟨v, z⟩ hy' he
    obtain ⟨hu, hw⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hv, hz⟩ := Finset.mem_sigma.mp hy'
    obtain ⟨ha, hb⟩ := seated_injective (hs u hu) (hs v hv) hw hz he
    change u = v at ha
    change w = z at hb
    rw [ha, hb]
  have hc : (rows.image placeAll).card = 3216213000 * 19 := by
    rw [Finset.card_image_of_injOn hi]
    unfold rows
    simp only [Finset.card_sigma, seats_card, ← Finset.sum_mul, hk]
  have hm : y ∈ rows.image placeAll := by
    by_contra hn
    have he : (insert y (rows.image placeAll)).card ≤ 3216213000 * 19 := by
      apply flat_bound
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hu, hw⟩ := Finset.mem_sigma.mp hx
      exact seated_flat (hs _ hu) hw
    rw [Finset.card_insert_of_notMem hn, hc] at he
    omega
  obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hm
  obtain ⟨hu, hw⟩ := Finset.mem_sigma.mp hx
  exact ⟨_, hu, _, hw, he⟩

theorem no_native_of_roster (h : Roster) :
    ¬ ∃ e f : CyclicTime 19 → Fin 5, FlatCounts e f 4 := by
  obtain ⟨S, hs, hn, hk⟩ := h
  rintro ⟨e, f, hef⟩
  obtain ⟨y, x, hy, hx, hp⟩ := from_flat hef
  obtain ⟨u, hu, w, hw, rfl⟩ := covers S hs hk y hy
  obtain ⟨v, hv, z, hz, rfl⟩ := covers S hs hk x hx
  exact hn u hu v hv (hp.original (hs _ hu) (hs _ hv) hw hz)

end ConductorDescent.Nineteen
