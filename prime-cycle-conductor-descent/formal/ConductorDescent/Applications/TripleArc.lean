module

public import ConductorDescent.Applications.AffineWords

/-!
# Two possible steps for a three-letter support

Choose a common scale and translate each support separately.
The first fits inside zero and its two neighbours, the second
inside a triple of step one or two. If either triple is incomplete,
both supports fit triples with a common step.
-/

public section

namespace ConductorDescent.Triples

/-- Zero and two opposite digits. -/
@[expose]
def Arc (d x : ZMod 5) : Prop := x = 0 ∨ x = d ∨ x = -d

instance (d x : ZMod 5) : Decidable (Arc d x) := by unfold Arc; infer_instance

/-- Every digit lies in the indicated triple. -/
@[expose]
def Inside (u : ResidueWord) (d : ZMod 5) : Prop := ∀ i, Arc d (u i)

/-- Every digit of the indicated arc occurs. -/
@[expose]
def Filled (u : ResidueWord) (d : ZMod 5) : Prop := ∀ x, Arc d x → ∃ i, u i = x

/-- Both supports fit triples with the same step. -/
@[expose]
def Common (u v : ResidueWord) : Prop :=
  ∃ k c e : ZMod 5, k ≠ 0 ∧ Inside (affineDigits k c u) 1 ∧ Inside (affineDigits k e v) 1

/-- Both triples are full and their steps differ up to sign. -/
@[expose]
def Different (u v : ResidueWord) : Prop :=
  ∃ k c e : ZMod 5, k ≠ 0 ∧ Inside (affineDigits k c u) 1 ∧ Inside (affineDigits k e v) 2 ∧
    Filled (affineDigits k c u) 1 ∧ Filled (affineDigits k e v) 2

variable {u v : ResidueWord}

private theorem gaps (h : wordWidth u ≤ 3) :
    ∃ d e, d ≠ e ∧ ∀ x, u x ≠ d ∧ u x ≠ e := by
  have hc : 1 < (occupiedResidues u)ᶜ.card := by
    rw [Finset.card_compl, ZMod.card]
    unfold wordWidth at h
    omega
  obtain ⟨d, hd, e, he, hne⟩ := Finset.one_lt_card.mp hc
  refine ⟨d, e, hne, fun x => ⟨?_, ?_⟩⟩
  · exact fun heq => Finset.mem_compl.mp hd (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, heq⟩)
  exact fun heq => Finset.mem_compl.mp he (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, heq⟩)

private theorem start : ∀ d e : ZMod 5, d ≠ e →
    ∃ k c : ZMod 5, k ≠ 0 ∧ ∀ x, x ≠ d → x ≠ e → Arc 1 (k * x + c) := by decide

private theorem finish : ∀ k d e : ZMod 5, k ≠ 0 → d ≠ e →
    (∃ c : ZMod 5, ∀ x, x ≠ d → x ≠ e → Arc 1 (k * x + c)) ∨
    (∃ c : ZMod 5, ∀ x, x ≠ d → x ≠ e → Arc 2 (k * x + c)) := by decide

private theorem change (hu : Inside u 1) (h : ¬Filled u 1) :
    ∃ c : ZMod 5, ∀ i, Arc 1 (2 * u i + c) := by
  unfold Filled at h
  push Not at h
  obtain ⟨d, hd, he⟩ := h
  obtain ⟨c, hc⟩ := (by decide : ∀ d : ZMod 5, Arc 1 d →
    ∃ c, ∀ x, Arc 1 x → x ≠ d → Arc 1 (2 * x + c)) d hd
  exact ⟨c, fun i => hc _ (hu i) (he i)⟩

private theorem translate (hu : Inside u 2) (h : ¬Filled u 2) :
    ∃ c : ZMod 5, ∀ i, Arc 1 (u i + c) := by
  unfold Filled at h
  push Not at h
  obtain ⟨d, hd, he⟩ := h
  obtain ⟨c, hc⟩ := (by decide : ∀ d : ZMod 5, Arc 2 d →
    ∃ c, ∀ x, Arc 2 x → x ≠ d → Arc 1 (x + c)) d hd
  exact ⟨c, fun i => hc _ (hu i) (he i)⟩

theorem dichotomy (hu : wordWidth u ≤ 3) (hv : wordWidth v ≤ 3) :
    Common u v ∨ Different u v := by
  obtain ⟨d, e, hde, hm⟩ := gaps hu
  obtain ⟨k, c, hk, hh⟩ := start d e hde
  have hx : Inside (affineDigits k c u) 1 := fun i => hh _ (hm i).1 (hm i).2
  obtain ⟨f, g, hfg, hn⟩ := gaps hv
  rcases finish k f g hk hfg with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact .inl ⟨k, c, r, hk, hx, fun i => hr _ (hn i).1 (hn i).2⟩
  have hy : Inside (affineDigits k r v) 2 := fun i => hr _ (hn i).1 (hn i).2
  by_cases ht : Filled (affineDigits k r v) 2
  · by_cases hs : Filled (affineDigits k c u) 1
    · exact .inr ⟨k, c, r, hk, hx, hy, hs, ht⟩
    obtain ⟨l, hl⟩ := change hx hs
    have h₂ : 2 * k ≠ 0 := (by decide : ∀ x : ZMod 5, x ≠ 0 → 2 * x ≠ 0) _ hk
    refine .inl ⟨2 * k, 2 * c + l, 2 * r, h₂, fun i => ?_, fun i => ?_⟩
    · simpa only [affineDigits, mul_add, mul_assoc, add_assoc] using hl i
    simpa only [affineDigits, mul_add, mul_assoc] using
      (by decide : ∀ x : ZMod 5, Arc 2 x → Arc 1 (2 * x)) _ (hy i)
  obtain ⟨l, hl⟩ := translate hy ht
  exact .inl ⟨k, c, r + l, hk, hx, fun i => by
    simpa only [affineDigits, add_assoc] using hl i⟩

end ConductorDescent.Triples
