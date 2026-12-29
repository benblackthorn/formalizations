module

public import Order25SpectrumLocalRecover
public import Order25SpectrumStatement

public section

/- The identical ordered members and positive phase supply both defect fields.
   The 49 removed coordinates are one shared pair of axes, not a per-packet correction. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

open General (basic letter Rayspace paths_iff steady sound real_size)
open General.UniformCase (pt plus pt_zero translate straighten conjugate)
open SixTables (member)

namespace LocalPacket

theorem cyclic (x : Modes) : translate x = x ↔ still 0 x := by
  constructor
  · intro h
    refine ⟨?_,fun _ _ _ => Or.inr (Or.inr (Or.inl rfl))⟩
    intro a p i
    have shift (t : F) : x (pt a p t) p = x (pt a p (t+1)) p := by
      have read : x (pt (pt a p t) p 1) p = x (pt a p t) p :=
        congrFun (congrFun h (pt a p t)) p
      rw [plus,add_comm (1:F) t] at read
      exact read.symm
    have reach := constant_step (d:=(1:F)) (by decide) (fun t => x (pt a p t) p) shift 0 i
    simpa only [pt_zero] using reach
  · intro h
    exact funext fun a => funext fun p => (h.1 a p 1).symm

theorem single (n : Fin 6) (x : Modes) :
    x ∈ Rayspace basic (datum n) ↔ still 0 (straighten (datum n) x) := by
  have reset : ∀ a p, General.UniformCase.bill (datum n) a p=0 :=
    clean (slot n).1 (slot n).2.2 (slot n).2.1
  rw [paths_iff,← steady,← cyclic,← conjugate reset]
  exact ⟨congrArg (straighten (datum n)),fun e => (straighten (datum n)).injective e⟩

theorem real_count (n : Fin 6) : defect ℝ phase (member n) + 49 = 145 := by
  rw [members]
  change defect ℝ phase (letter basic (datum n)) + 49 = 145
  exact (real_size basic (datum n)).trans
    ((recover 0 (straighten (datum n)) (single n)).trans every_size)

theorem joint_count (n : Fin 6) :
    defect ℚ phase (member n) + 49 = Fintype.card (Lane n) := by
  rw [members]
  change defect ℚ phase (letter basic (datum n)) + 49 = _
  rw [← Strips.cost_at_origin ℚ _ (sound basic (datum n)).1]
  change fullDim (Rat.castHom ℂ) (entries phase (letter basic (datum n))) = _
  rw [transfer]
  apply recover n (LinearEquiv.refl ℂ Modes)
  intro x
  exact (all_read (datum n) x).trans (stationary n x)

end LocalPacket

theorem marked_ranks (n : Fin 6) :
    defect ℝ phase (member n) = 96 ∧ defect ℚ phase (member n) = Spectra.rationalAt n := by
  have q := LocalPacket.joint_count n
  rw [LocalPacket.lane_size] at q
  have price : (if n=0 then 145 else if n=5 then 69 else 65) = Spectra.rationalAt n + 49 :=
    (show ∀ n : Fin 6, (if n=0 then 145 else if n=5 then 69 else 65) =
        Spectra.rationalAt n + 49 by decide) n
  exact ⟨Nat.add_right_cancel ((LocalPacket.real_count n).trans (show 145=96+49 by decide)),
    Nat.add_right_cancel (q.trans price)⟩

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
end
