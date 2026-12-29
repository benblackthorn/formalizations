module

public import BHT11DirectSectors

public section

noncomputable section
namespace BHT11Direct.Sectors

variable {q p r : ℕ} {ζ η : ℂ}

/-- Clock exponent removing the word-dependent phase on a selected line. -/
def phaseAt (ρ : ZMod q →+* ZMod p) (j : Label q p r) (s : ZMod q) : ZMod p :=
  gauge ρ j.1.2 j.2.2.1 j.2.2.2 s

theorem phase_origin (ρ : ZMod q →+* ZMod p) (j : Label q p r) :
    phaseAt ρ j 0 = 0 := by simp [phaseAt,gauge]

theorem pull_ratio (law : RootLaw p η) (ζ : ℂ) (ρ : ZMod q →+* ZMod p)
    (j : Label q p r) (u : (ZMod q)ˣ) (s : ZMod q) :
    phase η (-phaseAt ρ j s) * ratio ζ η ρ u (slot j s) =
      phase ζ (edge j.1.1 j.1.2 u s (line j.1.1 j.1.2 (offset j) s)) *
        phase η (-phaseAt ρ j (s+jump j.1.2 u)) := by
  let C := ρ (↑(u⁻¹) : ZMod q) * dot j.2.2.1 j.2.2.2
  let E := edge j.1.1 j.1.2 u s (line j.1.1 j.1.2 (offset j) s)
  change phase η (-phaseAt ρ j s) * (phase η (-C) * phase ζ E) =
    phase ζ E * phase η (-phaseAt ρ j (s+jump j.1.2 u))
  have step : phaseAt ρ j (s+jump j.1.2 u) = phaseAt ρ j s + C :=
    gauge_step ρ j.1.2 u j.2.2.1 j.2.2.2 s
  rw [step, show -(phaseAt ρ j s + C) = -phaseAt ρ j s + -C by ring, law.plus]
  ring

theorem push_one (law : RootLaw p η) (root : RootLaw q ζ) (ρ : ZMod q →+* ZMod p)
    (j : Label q p r) (s : ZMod q) :
    phase η (phaseAt ρ j s) =
      ratio ζ η ρ 1 (slot j s) * phase η (phaseAt ρ j (s+jump j.1.2 1)) := by
  let u : (ZMod q)ˣ := 1
  let C := ρ (↑(u⁻¹) : ZMod q) * dot j.2.2.1 j.2.2.2
  change phase η (phaseAt ρ j s) = (phase η (-C) *
    phase ζ (edge j.1.1 j.1.2 1 s (line j.1.1 j.1.2 (offset j) s))) *
      phase η (phaseAt ρ j (s+jump j.1.2 1))
  have step : phaseAt ρ j (s+jump j.1.2 1) = phaseAt ρ j s + C :=
    gauge_step ρ j.1.2 u j.2.2.1 j.2.2.2 s
  rw [pointwise j.1.1 j.1.2 1 (offset j) s (allowed j), root.at_zero, mul_one, step, ← law.plus]
  exact congrArg (phase η) (by ring)

theorem extracted (law : RootLaw p η) (ρ : ZMod q →+* ZMod p)
    (Y : ↥(Joint ζ η ρ r)) (j : Label q p r) (u : (ZMod q)ˣ) :
    Follows ζ j.1.1 j.1.2 u (offset j)
      (fun s => phase η (-phaseAt ρ j s) * Y.val (slot j s)) := by
  intro s
  have e : Y.val (slot j s) = ratio ζ η ρ u (slot j s) * Y.val (go u (slot j s)) :=
    Y.property u trivial (slot j s)
  dsimp only
  rw [e, go_slot, ← mul_assoc, pull_ratio law, mul_assoc]

theorem lost [NeZero q] (law : RootLaw p η) (root : RootLaw q ζ)
    (faith : Function.Injective (fun v : ZMod q => phase ζ v))
    (liftNat : ∀ t : ZMod q, ∃ n : ℕ, (n : ZMod q) = t)
    (two : (2 : ZMod q) ≠ 0) (ρ : ZMod q →+* ZMod p)
    (Y : ↥(Joint ζ η ρ r)) (j : Label q p r) : Y.val (slot j 0) = 0 := by
  by_contra ne
  have start : phase η (-phaseAt ρ j 0) * Y.val (slot j 0) ≠ 0 := by
    rwa [phase_origin, neg_zero, law.at_zero, one_mul]
  have avoids := (joint_survives root faith liftNat two j.1.1 j.1.2 (offset j)).mp
    ⟨_,extracted law ρ Y j,0,start⟩
  exact (avoids.2 (j.1.1 * j.2.1.val)).1 rfl

end BHT11Direct.Sectors
