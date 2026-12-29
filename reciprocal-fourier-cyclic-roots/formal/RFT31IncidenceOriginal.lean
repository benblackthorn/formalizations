module

public import RFT31IncidencePowers

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed

open ShortRelation
open scoped Classical

variable {n : ℕ} [NeZero n] {ω : ℂ} {x v : ZMod n → ℂ} {d C : ℕ}

/-- No choice of order or coordinate-dependent exponent is made in this step. -/
theorem original_labels (F : Frame n) (hx : torsion x) (h0 : x 0 = 1)
    (D r : ℕ) (hr : ∀ i, labelPower F x hx D i ^ r = 1) :
    ∀ j, x j ^ (D * r) = 1 := by
  intro j
  have hh : ((F.entry j).elim 1 (labelPower F x hx D)) ^ r = 1 := by
    cases F.entry j with
    | none => exact one_pow _
    | some i => exact hr i
  have hu := congrArg (fun u : ℂˣ => (u : ℂ)) hh
  change ((((F.entry j).elim 1 (labelPower F x hx D) : ℂˣ) : ℂ) ^ r) = 1 at hu
  rw [coordinate F hx h0, ← pow_mul] at hu
  exact hu

theorem singleton {y : ZMod 1 → ℂ} (h0 : y 0 = 1) (d C : ℕ) : certificate y d C := by
  refine ⟨1, by decide, by decide, ?_⟩
  intro j
  rw [Subsingleton.elim j 0, h0, one_pow]

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed
