module

public import BHP8PeakHaar
public import BHP8PeakFold
public import BHP8ClockWeight

public section

/- The finite clock multiplier is computed on words from the genuine
   dial, then recovered at every point by continuity. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge

variable {G D : Type} [Group G] [TopologicalSpace G] [Group D] [TopologicalSpace D]
    {q : ℕ} [NeZero q] {S : Set (ZMod q)ˣ}

theorem word_tick (gen : S → G) (c : Coordinates G D q)
    (ht : ∀ u : S, (c.tick (gen u)).val = (↑(u.val⁻¹) : ZMod q).val)
    (xs : List S) :
    (c.tick (denseWord gen xs)).val = ticks (xs.map Subtype.val) % q := by
  have z : c.tick (1 : G) = 0 := by
    have a := c.step 1 1
    rw [one_mul] at a
    exact add_left_cancel (a.symm.trans (add_zero _).symm)
  induction xs with
  | nil => simp [denseWord, z, ticks]
  | cons u us ih =>
    rw [denseWord, c.step, Fin.val_add, ih, List.map_cons, ticks, ← ht u]
    rw [Nat.add_mod (c.tick (gen u)).val (ticks (us.map Subtype.val)) q,
      Nat.mod_eq_of_lt (c.tick (gen u)).isLt]

theorem clock_trace (gen : S → G) (hd : DenseRange (denseWord gen))
    (c : Coordinates G D q)
    (ht : ∀ u : S, (c.tick (gen u)).val = (↑(u.val⁻¹) : ZMod q).val)
    (W : G →* Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ)
    (cw : ∀ i j, Continuous fun g => W g i j)
    (hw : ∀ u : S, W (gen u) = dial u.val) (g : G) :
    (W g).trace = (clockMass (c.tick g) : ℂ) := by
  have ct : Continuous (fun b => (clockMass (c.tick b) : ℂ)) :=
    ⟨fun s _ => c.open_tick ((fun t : Fin q => (clockMass t : ℂ)) ⁻¹' s)⟩
  have cm : Continuous (fun b => (W b).trace) :=
    (continuous_matrix (f := fun b => W b) cw).matrix_trace
  have a (xs : List S) : W (denseWord gen xs) = productOf dial (xs.map Subtype.val) := by
    induction xs with
    | nil => rw [denseWord, map_one, List.map_nil, productOf]
    | cons u us ih => rw [denseWord, map_mul, hw, ih, List.map_cons, productOf]
  refine congrFun (hd.equalizer cm ct ?_) g
  funext xs
  change (W (denseWord gen xs)).trace = (clockMass (c.tick (denseWord gen xs)) : ℂ)
  rw [a, clock_weight, clockMass, word_tick gen c ht, ← Nat.gcd_rec,
    Nat.gcd_comm q (ticks (xs.map Subtype.val))]
  push_cast; rfl

end Butson.EightMoment.PeakBridge
end
