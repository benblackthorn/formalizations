module

public import RFT41OrdinarySigns

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module Filter Topology
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable {s : Set E} {f : E →ₗ[ℝ] ℝ} {v : E}

/-- Splitting a nonempty relatively open convex patch contributes one
additional hit exactly when it meets the central plane. -/
theorem split_hit (hs : Convex ℝ s) (hv : flexible s v) (hf : f v = 1) :
    hit (s ∩ low f) + hit (s ∩ high f) = hit s + hit (s ∩ mid f) := by
  unfold hit
  by_cases hz : (s ∩ mid f).Nonempty
  · obtain ⟨hl, hh⟩ := sign_both hv hf hz
    have hn : s.Nonempty := ⟨hz.choose, hz.choose_spec.1⟩
    rw [ite_eq_left hl, ite_eq_left hh, ite_eq_left hn, ite_eq_left hz]
  rw [ite_eq_right hz]
  by_cases hn : s.Nonempty
  · obtain ⟨x, hx⟩ := hn
    rw [ite_eq_left (show s.Nonempty from ⟨x, hx⟩)]
    rcases lt_trichotomy (f x) 0 with h | h | h
    · have hl : (s ∩ low f).Nonempty := ⟨x, hx, h⟩
      rw [ite_eq_left hl, ite_eq_right (fun hh => hz (sign_zero hs hl hh))]
    · exact False.elim (hz ⟨x, hx, h⟩)
    · have hh : (s ∩ high f).Nonempty := ⟨x, hx, h⟩
      rw [ite_eq_right (fun hl => hz (sign_zero hs hl hh)), ite_eq_left hh, zero_add, add_zero]
  · have he (a : Set E) : ¬(s ∩ a).Nonempty := fun ⟨x, hx, _⟩ => hn ⟨x, hx⟩
    rw [ite_eq_right (he (low f)), ite_eq_right (he (high f)), ite_eq_right hn]

theorem flex_open (hs : IsOpen s) (v : E) : flexible s v := by
  intro x hx
  have hc : Continuous (fun t : ℝ => x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact hc.continuousAt.eventually (hs.eventually_mem (by simpa using hx))

theorem flex_inter {t : Set E} (hs : flexible s v) (ht : flexible t v) :
    flexible (s ∩ t) v :=
  fun x hx => (hs x hx.1).and (ht x hx.2)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
