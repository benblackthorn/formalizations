module

public import ConductorDescent.Applications.NativeRows

/-!
# Modular rows at length nineteen

For alphabets of order 5^a with a ≥ 2 the five digit classes
are counted modulo five. The lag condition again reverses time on
the second row. A transition visible in either of the two opposite
bins of a digit direction must also be visible on the other row.
-/

public section

namespace ConductorDescent.Nineteen.Low

/-- Digit counts after adjoining one zero. -/
@[expose]
def Good (u : Word) : Prop :=
  ∀ d, 5 ∣ (sites u d).card + (if d = 0 then 1 else 0)

/-- The rows to be excluded have at least three occupied digits. -/
@[expose]
def Wide (u : Word) : Prop := 2 < (Finset.univ.image u).card

/-- Complementary transition counts modulo five, with the second lag reversed. -/
@[expose]
def Coupled (u v : Word) : Prop :=
  ∀ t, t ≠ 0 → ∀ d, (hist u t d : ZMod 5) + hist v (-t) d + (if d = 0 then 2 else 0) = 0

/-- A transition visible modulo five in the given digit direction. -/
@[expose]
def Visible (u : Word) (a b : ZMod 5) : Prop :=
  ∃ t : ZMod 19, t ≠ 0 ∧ ((hist u t a : ZMod 5) ≠ 0 ∨ (hist u t b : ZMod 5) ≠ 0)

/-- Both nonzero digit directions occur among visible transitions. -/
@[expose]
def Both (u : Word) : Prop := Visible u 1 4 ∧ Visible u 2 3

variable {u v : Word}

theorem Coupled.swap (h : Coupled u v) : Coupled v u := by
  intro t ht d
  have he := h (-t) (neg_ne_zero.mpr ht) d
  rwa [neg_neg, add_comm (hist u (-t) d : ZMod 5)] at he

private theorem visible_across (h : Coupled u v) {a b : ZMod 5}
    (ha : a ≠ 0) (hb : b ≠ 0) (hu : Visible u a b) : Visible v a b := by
  obtain ⟨t, ht, hs⟩ := hu
  have he (d : ZMod 5) (hd : d ≠ 0) (h₀ : (hist u t d : ZMod 5) ≠ 0) :
      (hist v (-t) d : ZMod 5) ≠ 0 := by
    intro hz
    have hf := h t ht d
    rw [ite_eq_right hd, hz, add_zero, add_zero] at hf
    exact h₀ hf
  exact ⟨_, neg_ne_zero.mpr ht, hs.imp (he _ ha) (he _ hb)⟩

theorem Coupled.both (h : Coupled u v) (hu : Both u) : Both v :=
  ⟨visible_across h (by decide) (by decide) hu.1, visible_across h (by decide) (by decide) hu.2⟩

theorem Good.zero_mem (h : Good u) : 0 ∈ Finset.univ.image u := by
  by_contra hn
  have he : sites u 0 = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    exact fun i hi => hn (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, site_iff.mp hi⟩)
  have hm := h 0
  rw [he, Finset.card_empty, ite_eq_left rfl] at hm
  exact (by decide : ¬5 ∣ 0 + 1) hm

theorem zero_size {u : Word} (hu : Good u) (hw : Wide u) :
    0 < (sites u 0).card ∧ (sites u 0).card < 19 := by
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hu.zero_mem
  refine ⟨Finset.card_pos.mpr ⟨j, site_iff.mpr hj⟩, ?_⟩
  by_contra! hn
  have he : sites u 0 = Finset.univ := Finset.eq_of_subset_of_card_le
    (Finset.subset_univ _) (by rw [Finset.card_univ, ZMod.card]; exact hn)
  have hsub : Finset.univ.image u ⊆ {0} := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_singleton.mpr (site_iff.mp (he.symm ▸ hi))
  have hs := Finset.card_le_card hsub
  rw [Finset.card_singleton] at hs
  unfold Wide at hw
  omega

end ConductorDescent.Nineteen.Low
