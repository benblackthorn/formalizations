module

public import ConductorDescent.Applications.PhaseLabels
public import ConductorDescent.Applications.RowAngles
public import ConductorDescent.Applications.SplitPairs
public import ConductorDescent.Applications.Tilting
import ConductorDescent.Applications.LagSites
import ConductorDescent.Applications.MovingCycles

/-!
# Moving a pair while retaining its pentagons

Regard each corrected lag as two endpoint lists on the same index set.
At a correction both endpoints are the added one, so both remain fixed.
-/

public section

namespace ConductorDescent

variable {G : Type*} {d r : ℕ} {h : ℂ → ℝ}

variable [Group G] [Fintype G] {A B : G → ℂ}

private theorem within_row (A B : G → ℂ) (s : G) (i : Option G ⊕ Option G) :
    Within (labels A) (labels B) (sites A B i ^ 5) (sites A B (advance s i) ^ 5) := by
  have hm (W : G → ℂ) (x : Option G) : completedRow W x ^ 5 ∈ labels W :=
    Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
  rcases i with (x | y)
  · exact Or.inl ⟨hm A x, hm A (x.map (· * s))⟩
  exact Or.inr ⟨hm B y, hm B (y.map (· * s))⟩

/-- Compatible lifts give a one-parameter family retaining all
partitions and absolute values simultaneously. -/
theorem SplitPair.move (hp : SplitPair r A B)
    (ha : RowAngles (labels A) (labels B) d h) (t : ℝ) :
    SplitPair r (tiltRow 5 h t A) (tiltRow 5 h t B) := by
  have hn := sites_unit hp.1 hp.2.1
  refine ⟨fun x => (norm_tilt 5 h t _).trans (hp.1 x),
    fun x => (norm_tilt 5 h t _).trans (hp.2.1 x), ?_, ?_, fun s hs => ?_⟩
  · rw [tilt_completed ha.fixed]
    exact tilt_cycles hp.2.2.1 h t
  · rw [tilt_completed ha.fixed]
    exact tilt_cycles hp.2.2.2.1 h t
  · have hw := hp.2.2.2.2 s hs
    rw [corrected_product] at hw
    rw [corrected_product, tilt_sites ha.fixed]
    exact tilt_product_cycles ha t hn (fun x => hn (advance s x))
      (within_row A B s) hw

end ConductorDescent
