module

public import Cyc22SixSingleCircle

/-! Injectivity on four directions fills the entire four-valued right hand side. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Neither of the two binary choices is assumed independent on the masks. -/
@[expose] noncomputable def choice (d b : ℂ) (s : Bool × Bool) : ℂ :=
  (if s.1 then 0 else -d) + if s.2 then b*d else -(b*d)

private theorem filled {f : F → ℂ} (hi : Function.Injective f)
    {E : Finset F} (he : E.card = 4) (d b : ℂ)
    (hv : ∀ t ∈ E, ∃ s, f t = choice d b s) :
    ∀ s, ∃ t ∈ E, f t = choice d b s := by
  classical
  have hs : E.image f ⊆ Finset.univ.image (choice d b) := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨s, h⟩ := hv t ht
    exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, h.symm⟩
  have hc : (Finset.univ.image (choice d b)).card ≤ (E.image f).card := by
    rw [Finset.card_image_of_injective _ hi, he]
    exact Finset.card_image_le.trans (by simp)
  have hu := Finset.eq_of_subset_of_card_le hs hc
  intro s
  apply Finset.mem_image.mp
  rw [hu]
  exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩

theorem slope_zero (q : C22ProjectiveRoot) {E : Finset F} {l a : F}
    (he : E.card = 4) (ha : a ∉ E) (hl : l ≠ 0) (c d b : ℂ)
    (hv : ∀ t ∈ E, ∃ s, c * (capWave q (l*t) - capWave q (l*a)) = choice d b s) :
    c = 0 := by
  by_contra hc
  let f (t : F) := c * (capWave q (l*t) - capWave q (l*a))
  have hi : Function.Injective f := by
    intro t u h
    have h' := mul_left_cancel₀ hc h
    have hw : capWave q (l*t) = capWave q (l*u) := by
      calc
        _ = (capWave q (l*t) - capWave q (l*a)) + capWave q (l*a) := by ring
        _ = (capWave q (l*u) - capWave q (l*a)) + capWave q (l*a) :=
          congrArg (fun x => x + capWave q (l*a)) h'
        _ = _ := by ring
    exact mul_left_cancel₀ hl (wave_separates q hw)
  have hf := filled hi he d b hv
  obtain ⟨u, hu, hpos⟩ := hf (true, true)
  obtain ⟨v, hv', hneg⟩ := hf (true, false)
  have hz : f u + f v = 0 := by rw [hpos, hneg]; simp [choice]
  have hne : f u ≠ 0 := by
    intro h
    have h' : u = a := hi (h.trans (by simp [f] : 0 = f a))
    exact ha (h' ▸ hu)
  have hd : u ≠ v := by
    intro h
    rw [← h, ← two_mul] at hz
    exact (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hne) hz
  have hm : capWave q (l*u) + capWave q (l*v) =
      capWave q (l*a) + capWave q (l*a) := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ hc
    calc
      _ = f u + f v := by unfold f; ring
      _ = _ := by rw [hz, mul_zero]
  exact hd (mul_left_cancel₀ hl (wave_separates q (wave_midpoint q _ _ _ hm)))

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

end
