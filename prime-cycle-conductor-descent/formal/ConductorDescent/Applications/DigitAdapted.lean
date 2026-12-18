module

public import ConductorDescent.Applications.DigitExtra

/-!
# The basis with differences as parameters

Back substitution in the extended system still reconstructs
every physical solution. The last seven coordinates of the
input are temporary and can be discarded after reconstruction.
-/

public section

namespace ConductorDescent.DigitCheck

open Motion

/-- The nineteen free coordinates in the extended system. -/
@[expose]
def adapted (B : Batch) : ℕ → Lanes := basis B.width 65 54 19 (augmented B)

/-- Check both the dimension and all the proposed equations in dimension nineteen. -/
@[expose]
def supplies19 (B : Batch) (id : ℕ) : Bool :=
  tally B.width (pivot B.width 65 54 (augmented B)) 65 19 == mask B.width &&
    sameRows (quadratics B 19 (adapted B)) (offered id B.width 19) 32

variable {B : Batch} {p id : ℕ}

theorem adapted_span (hp : p < B.width) (hn : B.row p < 327)
    (h : (tally B.width (pivot B.width 65 54 (augmented B)) 65 19).testBit p = true) :
    Spans B p 19 (adapted B) := by
  intro u v hs
  obtain ⟨y, hy⟩ := ((hs.linear_system hp hn).extend hp).parametrize_checked hp h
  refine ⟨y, fun i hi => ?_⟩
  rw [adapted, ← hy i (by omega), extend, ite_eq_left hi]

theorem collapse_of_supplied19 (hp : p < B.width) (hn : B.row p < 327)
    (h : supplies19 B id = true) (he : ¬Point B.width p 19 (offered id B.width 19)) :
    Collapse (B.row p) (B.code p) := by
  simp only [supplies19, Bool.and_eq_true, beq_iff_eq] at h
  exact (adapted_span hp hn (by rw [h.1, mask_bit hp])).collapse hp
    (fun hx => he (hx.transfer h.2))

end ConductorDescent.DigitCheck
