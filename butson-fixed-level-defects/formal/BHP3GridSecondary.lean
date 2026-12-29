module

public import BHP3GridSaturation

public section

/- The independent signed tests for B₂ are used once on each
ordered pair of triples, including pairs from different characters. -/
namespace BHP3Rect.Paired
open Spectrum Spectrum.Listed BHP3Minor.Lift

theorem second_triple (χ : Phase ℂ) (b : ℂ) (i : Wave) :
    tripleMat χ b 3 i = (5*b) • triple (kind i.2) ((turnValue χ 1 i.1)^3) := by
  rw [tripleMat,turnValue,turnValue,mul_one,Gauss.val_three]

variable {χ : Phase ℂ} {b : ℂ}

theorem signed_box (hn : χ.val 1 ≠ 1) (hb : 10*b = 1) (x : Budget) (p : Thick) :
    tripleMat χ b 3 p.val.1 * boxAt χ x p = boxAt χ x p * tripleMat χ b 3 p.val.1 ↔
      part x p 1 = 0 ∧ part x p 2 = 0 := by
  have h := turn_guard hn p.val.1.1
  have e := Wheel.local_pair h.1 h.2 (kind p.val.1.2) (half hb) (boxAt χ x p)
  rw [second_triple]
  constructor
  · intro second
    obtain ⟨c,hc⟩ := e.mp ⟨first_eq χ b x p,second⟩
    have he : boxAt χ x p = Wheel.form (seedMat χ p.val.1) c 0 0 := by
      rw [hc]
      simp [Wheel.form]
    exact (form_coeff (seed_guard hn p.val.1) he).2
  · rintro ⟨hr,hs⟩
    refine (e.mpr ⟨part x p 0, ?_⟩).2
    simp [boxAt,Wheel.form,hr,hs]

/-- Each allowed block polynomial has vanishing linear and quadratic coefficients. -/
@[expose] def ScalarOnly (x : Budget) : Prop :=
  ∀ p : Thick, part x p 1 = 0 ∧ part x p 2 = 0

theorem second_iff (hn : χ.val 1 ≠ 1) (hb : 10*b = 1) (x : Budget) :
    coded χ x ∈ endSpace (letter χ b 3) ↔ ScalarOnly x := by
  rw [exact_blocks]
  exact ⟨fun h p => (signed_box hn hb x p).mp (h p),
    fun h p => (signed_box hn hb x p).mpr (h p)⟩

end BHP3Rect.Paired
