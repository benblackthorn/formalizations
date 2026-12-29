module

public import BHC5LiteralSheets

import BHT4SeedMoments

public section

/-! The seed constants are chosen before q and are determined by
the SAME C and G with the SAME diagonal tensor actions. The finite
cover divisor is chosen before the primitive Fourier root. The result
is a law of complex fixed dimensions on the original paired groups,
not a change-of-field or least-level theorem. -/

noncomputable section
open Filter BHT4Block.Physical
open scoped Matrix.Norms.Operator Topology
namespace Butson.SheetMeasure.LocalVolume.Hilbert
open BHT4Block.Physical renaming dimension → size

theorem physical_rate (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      Profile 1 (size (C ζ hζ)) (seed (C ζ hζ)) a ∧
      Profile 1 (size (G ζ hζ)) (seed (G ζ hζ)) b ∧
      Share (size (C ζ hζ)) (size (G ζ hζ)) (seed (C ζ hζ)) (seed (G ζ hζ)) (b / a) ∧
      Share (size (C ζ hζ)) (size (G ζ hζ))
        (primed 1 (seed (C ζ hζ))) (primed 1 (seed (G ζ hζ))) (b / a) ∧
      ∀ (q : ℕ) [NeZero q] (h : 5 ∣ q),
        let kC := Nat.card (vertical (first ζ hζ q))
        let kG := Nat.card (vertical (joint ζ hζ h))
        kC ∣ kG ∧ kG ∣ q ∧
        ∃ m : ℕ, 0 < m ∧ m ∣ q ∧ kG = kC * m ∧
          ∀ (ξ : ℂ) (hz : IsPrimitiveRoot ξ q),
            let X := liftedSize (first ζ hζ q) (letters hz)
            let Y := liftedSize (joint ζ hζ h) (letters hz)
            Profile q (size (C ζ hζ)) X (a / (kC : ℝ)) ∧
            Profile q (size (G ζ hζ)) Y (b / (kG : ℝ)) ∧
            (∀ᶠ r in atTop, 0 < X r ∧ 0 < primed q X r) ∧
            Share (size (C ζ hζ)) (size (G ζ hζ)) X Y ((b / a) / (m : ℝ)) ∧
            Share (size (C ζ hζ)) (size (G ζ hζ))
              (primed q X) (primed q Y) ((b / a) / (m : ℝ)) := by
  obtain ⟨⟨a, ha, s₁⟩, ⟨b, hb, s₂⟩⟩ := signed_seeds ζ hζ
  have sC : Profile 1 (size (C ζ hζ)) (seed (C ζ hζ)) a :=
    (seed_scale _ _ _).mpr s₁
  have sG : Profile 1 (size (G ζ hζ)) (seed (G ζ hζ)) b :=
    (seed_scale _ _ _).mpr s₂
  refine ⟨a, b, ha, hb, sC, sG, sC.share sG zero_lt_one ha,
    (sC.dephase zero_lt_one).share (sG.dephase zero_lt_one) zero_lt_one ha, ?_⟩
  intro q inst h
  have order : Nat.card (Partial.Cycle q) = q := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr
      (Multiplicative.toAdd : Partial.Cycle q ≃ ZMod q), ZMod.card]
  have sub := include_first ζ hζ h
  obtain ⟨d₁, d₂, m, pos, dv, factor⟩ := divisor sub order
  refine ⟨d₁, d₂, m, pos, dv, factor, ?_⟩
  intro ξ hz
  obtain ⟨a', _, sc, μC, νC, cyclic⟩ := first_profile ζ hζ hz
  obtain ⟨b', _, sg, μG, νG, full⟩ := joint_profile ζ hζ hz h
  have ac : a' = a := tendsto_nhds_unique ((seed_scale _ _ _).mp sc) s₁
  have bg : b' = b := tendsto_nhds_unique ((seed_scale _ _ _).mp sg) s₂
  rw [ac] at cyclic
  rw [bg] at full
  have ck : Clock (Partial.step q) q (fun t => meanTrace (letters hz t)) :=
    Partial.exact_clock hz (cast_ne q)
  obtain ⟨_, n, _, _, fn, live, fullRate, dephased⟩ := ordinary_law ck sub cyclic full
  have eq : n = m := Nat.mul_left_cancel Nat.card_pos (fn.symm.trans factor)
  rw [eq] at fullRate dephased
  exact ⟨cyclic.profile ck, full.profile ck, live, fullRate, dephased⟩

end Butson.SheetMeasure.LocalVolume.Hilbert
end
