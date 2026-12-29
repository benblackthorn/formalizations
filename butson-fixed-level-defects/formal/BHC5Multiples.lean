module

public import BHC5Numbered

import BHC5BareRankBridge
import BHC5PhysicalDephase
import BHC5PhysicalRate

public section

/-! Proof of Corollary 5 at the exact seed and lifted inputs. The one
leading constant is fixed by the seed before selecting any q, and
the positive divisor is fixed before the Fourier primitive root. -/

noncomputable section
open Filter BHP3Rect BHT4Block.Physical
namespace Butson.SheetMeasure.FifthInflation

open LocalVolume.Hilbert

private theorem read (q c g : ℕ) (b : ℝ)
    {I : ℕ → Type} [∀ r, Fintype (I r)] (M : ∀ r, Matrix (I r) (I r) ℂ)
    (X Y : ℕ → ℝ)
    (f : ∀ r, (Module.finrank ℝ (Numbered.rows Complex.ofRealHom (M r)) : ℝ) = X r ∧
              (Module.finrank ℚ (Numbered.rows (Rat.castHom ℂ) (M r)) : ℝ) = Y r)
    (d : ∀ r (a : I r), ((Numbered.defects (M r) a).1 : ℝ) = primed q X r ∧
                         ((Numbered.defects (M r) a).2 : ℝ) = primed q Y r)
    (live : ∀ᶠ r in atTop, 0 < X r ∧ 0 < primed q X r)
    (fRate : Share c g X Y b) (dRate : Share c g (primed q X) (primed q Y) b) :
    both (I := I) c g b M := by
  have x : (fun r => (Module.finrank ℝ (Numbered.rows Complex.ofRealHom (M r)) : ℝ)) = X :=
    funext fun r => (f r).1
  have y : (fun r => (Module.finrank ℚ (Numbered.rows (Rat.castHom ℂ) (M r)) : ℝ)) = Y :=
    funext fun r => (f r).2
  constructor
  · rw [x, y]
    exact ⟨live.mono (fun _ z => z.1), fRate⟩
  · intro a
    have dx : (fun r => ((Numbered.defects (M r) (a r)).1 : ℝ)) = primed q X :=
      funext fun r => (d r (a r)).1
    have dy : (fun r => ((Numbered.defects (M r) (a r)).2 : ℝ)) = primed q Y :=
      funext fun r => (d r (a r)).2
    rw [dx, dy]
    exact ⟨live.mono (fun _ z => z.2), dRate⟩

theorem fifth_fourier_inflation : multiplesOfFive := by
  intro ζ hζ
  obtain ⟨a, b, ha, hb, s, _, plain, stripped, fixed⟩ := physical_rate ζ hζ
  refine ⟨b / a, div_pos hb ha, ?_, ?_⟩
  · exact read 1 _ _ _ (I := BHT4Block.Tower.Word) (BHT4Block.Tower.matrix ζ hζ)
      (seed (C ζ hζ)) (seed (G ζ hζ)) (bare_rank_transfer ζ hζ) (bare_mark_transfer ζ hζ)
      ((s.eventual_pos ha).and ((s.dephase zero_lt_one).eventual_pos ha)) plain stripped
  · intro q inst h
    obtain ⟨_, _, m, pos, dv, _, lifted⟩ := fixed q h
    refine ⟨m, pos, dv, ?_⟩
    intro ξ hz
    obtain ⟨_, _, live, full, dephased⟩ := lifted ξ hz
    refine ⟨fun _ hr => Physical.tower_least hζ hz h hr, ?_⟩
    exact read q _ _ _ (I := Physical.Word q) (input ζ hζ q ξ)
      (liftedSize (first ζ hζ q) (letters hz)) (liftedSize (joint ζ hζ h) (letters hz))
      (fun r => ⟨real_full ζ hζ hz h r, rational_full ζ hζ hz h r⟩)
      (actual_defects ζ hζ hz h) live full dephased

end Butson.SheetMeasure.FifthInflation
end
