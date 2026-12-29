module

public import Order25LinesStatement
import Order25LinesMoves
import Order25LinesPull
import Order25LinesDirection
import Order25LinesFlat
import Mathlib.Tactic.Ring

/-! Characterize ordinary equivalence by reachability of charts, including the flat case. -/

public section

namespace LegendrePairs.Order25.Lines

attribute [local instance] primeFiveFact

variable {B C : Chart}

/-- Precisely one orbit, with the first slot map chosen as the identity.
    No multiplier, projective base point, or column constant has to agree. -/
theorem flat_to_flat (hb : Flat B) (hc : Flat C) : Reach B C := by
  obtain ⟨l,f,g,a,b,c,d,ha,hπ,hD⟩ := hb
  obtain ⟨m,F₁,G₁,A₁,B₁,C₁,D₁,hA,hPi,hE⟩ := hc
  let r := m.trans l.symm
  have hr (s : F) : l (r s) = m s := l.apply_symm_apply (m s)
  let u := fun k => A₁ k * (a k)⁻¹
  let v := fun k => (B₁ k - b k) * (a k)⁻¹
  have hu (k : F) : u k * a k = A₁ k := by
    unfold u
    rw [mul_assoc,inv_mul_cancel₀ (ha k),mul_one]
  have hv (k : F) : v k * a k = B₁ k - b k := by
    unfold v
    rw [mul_assoc,inv_mul_cancel₀ (ha k),mul_one]
  refine ⟨r,1,0, (fun s => F₁ s - f (r s)), (fun s => G₁ s - g (r s)),
    u,v, (fun k => C₁ k - u k*c k), (fun k => D₁ k - d k - v k*c k),
    one_ne_zero,(fun k => mul_ne_zero (hA k) (inv_ne_zero (ha k))),?_,?_⟩
  · intro k s
    simp only [one_mul,add_zero,hπ,hPi,hr]
    rw [← hu k]
    ring
  · intro k s
    simp only [one_mul,add_zero,hD,hE,hπ,hr]
    have hB : B₁ k = v k * a k + b k := by rw [hv k]; ring
    rw [hB]
    ring

/-- Literal chart law on both strata, with no translation-count premise. -/
theorem ordinary_iff_reach (B C : Chart) : Ordinary B C ↔ Reach B C := by
  refine ⟨?_,realize⟩
  intro h
  by_cases hb : Five B
  · exact to_read hb h
  · have hc : ¬ Five C := fun hc => hb (five_forward hc h.back)
    exact flat_to_flat (flat_of_extra hb) (flat_of_extra hc)

end LegendrePairs.Order25.Lines
