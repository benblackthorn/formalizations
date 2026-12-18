module

public import ConductorDescent.Applications.PentagonSchedule
public import ConductorDescent.Applications.PentagonProposal

/-!
# Two columns of signed pentagons

The field of 521 elements has a tenth root 5 and an eighth
root 315. Compare the five admissible inventories with the
projected half-turn. Keep the reports at all mixed matches.
-/

public section

namespace ConductorDescent.Pentagon.Signs

open Grid Check


/-- The alphabet of ten letters with the projected half-turn. -/
@[expose]
def signs : Schedule := ⟨2,521,10,5,520,235,315,true⟩

/-- Proposed rows and retained positions at the first split. -/
noncomputable def openingBank : ℕ × List ℕ × Offer :=
  eval% ((delta% proposal) 2 1 521 520 5 10 0 true ((delta% opening) 2) 0 (2^39))

/-- The two-column records carried to the next comparison. -/
@[expose]
noncomputable def pairs : List ℕ := eval% (delta% openingBank).2.1

private theorem lower : Scan.Window signs.first.test 0 (2^39) 1031 pairs := by
  have h : signs.first.Basis := by constructor <;> decide +kernel
  refine checked h (by decide +kernel) openingBank.2.2 ?_
  decide +kernel

-- The smaller leading residue never occupies the top half.
private theorem upper : Scan.Window signs.first.test (2^39) (2^40) 0 [] := by
  have h : signs.first.Basis := by constructor <;> decide +kernel
  let o := proposal 2 1 521 520 5 10 0 true (opening 2) (2^39) (2^40)
  refine checked h (by decide +kernel) o.2.2 ?_
  change audit signs.first (2^39) (2^40) 0 [] ([],[],[]) = true
  simp only [audit, Scan.ordered, pow_zero, Nat.sub_self, Nat.and_zero]
  decide +kernel

theorem first : Scan.Window signs.first.test 0 (2^40) 1031 pairs := by
  simpa only [List.append_nil] using lower.join upper (by decide) (by decide)

end ConductorDescent.Pentagon.Signs
