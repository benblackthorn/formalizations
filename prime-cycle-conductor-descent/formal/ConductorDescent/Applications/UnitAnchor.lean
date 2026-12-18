module

public import ConductorDescent.Applications.UnitCheck
public import ConductorDescent.Applications.UnitRates
import ConductorDescent.Applications.EqualConductors
import ConductorDescent.Applications.MotionAnchor
import ConductorDescent.Applications.PooledStandard
import ConductorDescent.Applications.PowerLabels
import ConductorDescent.Applications.RefinementSmall

/-!
# Every selected multiplier is a unit

The product constraints and exceptional cases let one try
multipliers up to twelve. A nonunit choice would give a sparse
height pair of radius two at an anchor of order dividing 25.
-/

public section

namespace ConductorDescent.UnitLift

open Motion Pooled

variable {A B : CyclicTime 29 → ℂ} {ζ : ℂ} {u v : Word} {x : List ℕ} {t d : ℕ}

/-- The chosen multiplier lifts all differences on the two rows. -/
@[expose]
def Fits (A B : CyclicTime 29 → ℂ) (ζ : ℂ) (d : ℕ) : Prop :=
  let S := Dilation.digits 25 ζ (labels A)
  let T := Dilation.digits 25 ζ (labels B)
  ∀ i j k l, Within S T i j → Within S T k l →
    (25 : ℤ) ∣ ((i : ℤ) - j) - ((k : ℤ) - l) →
    Dilation.center 25 (i * d) - Dilation.center 25 (j * d) =
      Dilation.center 25 (k * d) - Dilation.center 25 (l * d)

private theorem fits (p : Presentation A B ζ u v) (hr : Reading u v x t)
    (hx : (rejected x d).testBit t ≠ true) : Fits A B ζ d := by
  unfold Fits
  rw [marked_digits p.root p.left, marked_digits p.root p.right]
  apply hr.unflagged
  intro he
  apply hx
  unfold rejected
  split <;> simp [Nat.testBit_or, he]

theorem selected (p : Presentation A B ζ u v) (hc : rowConductor A = 125)
    (hr : Reading u v x t) (hx : (rejected x d).testBit t ≠ true)
    (hd : 0 < d) (hl : d < 25) : factor d = 1 ∧ Mobile 5 12 := by
  have hp := p.normalized
  obtain ⟨h, hrow, he⟩ := Dilation.on_rows_at p.root
    (powers_of_labels (m := 25) hp.1.1 hp.1.2.1) (fits p hr hx)
  obtain ⟨_, _, _, h₁, h₂, _⟩ := common_power_at_twenty_nine (a := 3) hp
  have hb : rowConductor B = 125 := h₂.trans (h₁.symm.trans hc)
  have ha (x) (h : x ∈ labels A) := he x (Finset.mem_union_left _ h)
  have hb' (x) (h : x ∈ labels B) := he x (Finset.mem_union_right _ h)
  obtain ⟨U, hu⟩ := rates p.root hc hd hl ha
  obtain ⟨V, hv⟩ := rates p.root hb hd hl hb'
  obtain ⟨X, Y, hf⟩ := Motion.anchor hp hu hv (nonzero_rate p.root hd hl) hd hrow
  have hm : Limited U V (12 / factor d) := ⟨hu.bound, hv.bound⟩
  rcases (digit_shape hd hl (by decide : 0 < 25)).1 with he | he
  · rw [he] at hm hf
    exact ⟨he, X, Y, U, V, hf, hm, hu.active, hv.active⟩
  rw [he] at hm hf
  apply False.elim
  apply hx
  simp only [rejected, he, ite_eq_right (by decide : (5 : ℕ) ≠ 1), Nat.testBit_or, Bool.or_eq_true]
  rcases Refinement.full_of_small (a := 2) (hf.frame (by decide)) hm hu.active with hs | hs
  · exact Or.inl (Or.inr (broad_of_full hr (by decide : 0 < 2) p.root hd hl
      (marked_digits p.root p.left) ha hu hs))
  exact Or.inr (broad_of_full hr (by decide : 1 < 2) p.root hd hl
    (marked_digits p.root p.right) hb' hv hs)

theorem centered (hp : (A, B) ∈ normalizedPairs 125 (CyclicTime 29))
    (hc : rowConductor A = 125) :
    (∃ ζ, IsPrimitiveRoot ζ 25 ∧ ∃ d, 0 < d ∧ d ≤ 12 ∧ factor d = 1 ∧ Fits A B ζ d) ∧
      Mobile 5 12 := by
  obtain ⟨ζ, u, v, x, p, hx, hl⟩ := standard hp hc
  obtain ⟨t, hr⟩ := reading p.repeated hl
  obtain ⟨d, hd, hu, he⟩ := chosen p hr hx
  obtain ⟨hf, hm⟩ := selected p hc hr he hd (by omega)
  exact ⟨⟨ζ, p.root, d, hd, hu, hf, fits p hr he⟩, hm⟩

end ConductorDescent.UnitLift
