module

public import ConductorDescent.Applications.MiddleInconsistent
public import ConductorDescent.Applications.MiddleSizes
import ConductorDescent.Applications.MiddleAll

/-!
# Rejection of either prescribed middle level

Select one middle height together with the endpoint of
its parity. Membership and the two cardinality options
place this word in a checked augmented system.
-/

public section

namespace ConductorDescent.MiddleMasks

open Motion Crossings HeightFactors

open DigitCheck

variable {M : ℕ → Bool} {U : Heights} {p q d : ℤ}

private theorem data (h : Pair M U p d) (hd : p ≠ d) (hpq : p ≠ q) (hdq : d ≠ q)
    (hs : Steady (level U p + level U d) (level U p) (level U q)) :
    Input M (atHeight U p) (level U p + level U d) (level U p) (level U q) := by
  refine ⟨?_, ?_, ?_, ?_, hs⟩
  · intro i hi he
    exact (h i hi).mpr (.inl (of_decide_eq_true he))
  · intro i hi
    simp only [Pi.add_apply, level, h i hi]
    split_ifs <;> first | omega | decide
  · intro i _
    simp only [level, atHeight, decide_eq_true_eq]
  intro i hi hm
  have := (h i hi).mp hm
  exact ite_eq_right (by omega)

theorem exclude {n : ℕ} {r : Bool} (hn : n < 327)
    (h : Pair (Solo.column n r (Solo.useOdd n r)) U p d) (hc : RowCounts U)
    (hp : ∃ i, U i = p) (hd : ∃ i, U i = d) (hn' : p ≠ d) (hpq : p ≠ q) (hdq : d ≠ q)
    (hs : Steady (level U p + level U d) (level U p) (level U q)) : False := by
  have ht := all_checked n (Nat.zero_le _) hn r
  simp only [accept, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ht
  obtain ⟨hl, hr⟩ := h.sizes hc hp hd hn' ht.1
  have hz := ht.2.resolve_left hl.not_ge
  have hi := data h hn' hpq hdq hs
  rcases hr with he | ⟨hk, he⟩
  · exact rejected hi rfl he hz.1
  exact rejected hi rfl he (hz.2.resolve_left hk)

end ConductorDescent.MiddleMasks
