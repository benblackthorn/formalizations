module

public import ConductorDescent.Applications.RowDilation
public import ConductorDescent.Applications.PureAt
public import ConductorDescent.Applications.JointRows
import ConductorDescent.Applications.HighPowers
import ConductorDescent.Applications.PowerLabels

/-!
# A local obstruction to descent

At length 24 and order 125 a lift on the two rows already gives
descent under the order-25 inclusion. For prime label orders other
than five a similar criterion uses the order-ten purity test.
-/

public section

namespace ConductorDescent

open ConductorDescent.Dilation

variable {A B : CyclicTime 24 → ℂ}

theorem no_row_lift
    (hs : normalizedPairs 25 (CyclicTime 24) ⊆ normalizedPairs 5 (CyclicTime 24))
    (hp : (A, B) ∈ normalizedPairs 125 (CyclicTime 24))
    (hn : (A, B) ∉ normalizedPairs 5 (CyclicTime 24))
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 25) :
    ¬ RowLift 25 (digits 25 ζ (labels A)) (digits 25 ζ (labels B)) := by
  intro hl
  obtain ⟨d, hd, hd', h, he⟩ := on_rows hζ (powers_of_labels (m := 25) hp.1.1 hp.1.2.1) hl
  have ht := split_of_normalized (r := 5) (n := 2) (by simp [CyclicTime]) hp
  have hw := lower_by_tilt (n := 1) (by decide : 1 + 1 ≤ 2) hs ht
    (joint_alphabet.mpr ⟨hp.1.1, hp.1.2.1⟩) he hd hd'
  obtain ⟨ha, hb⟩ := joint_alphabet.mp hw
  exact hn (hs (ht.normalized ha hb))

end ConductorDescent
