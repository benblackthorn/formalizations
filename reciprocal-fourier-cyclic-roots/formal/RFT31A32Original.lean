module

public import RFT31A32Evaluate

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

open CyclotomicBank OddBanks

theorem both_ends32 {ω : ℂ} (hω : IsPrimitiveRoot ω 26)
    (S : Mask) (tgt : ℤ) (hs : 0 < S.card) (hl : S.card < 26)
    (k : Slot) (ε j : Bool) :
    let b := anchor31 k
    let η := eta31 ω b
    let m := odd (mu32 (oddBits S b))
    let c := lhs (-paley S b) (nu32 (oddBits S b))
    (ω^2)^k.val * (scalar31 (sign ε) * value η c) ≠
      value η m - cut S tgt j • (1 : ℂ) := by
  have hy := primitive_eta hω (anchor_ne k)
  dsimp only
  rw [← eval_plain32 S (anchor31 k) hy.pow_eq_one,
    eval_C32 S (anchor31 k) hy.pow_eq_one (sign ε)]
  by_cases hk : k = 0
  · have ey : (ω^2)^k.val = 1 := by rw [hk]; exact pow_zero _
    rw [ey, one_mul]
    exact at_one31 hy _ _ _ (cut_ne S tgt hs hl j)
  · have ey : (ω^2)^k.val = eta31 ω (anchor31 k) := by
      simp only [eta31, anchor31, ite_eq_right hk]
    rw [ey]
    exact impossible32 hy (oddBits S (anchor31 k)) ε
      (sign ε * (-paley S (anchor31 k))) (cut_ne S tgt hs hl j)

/-- All torsion orders, both actual primitive roots, every proper
nonempty physical mask and every integer target for P32/A. -/
theorem avoids_A32 : Avoids p32A := by
  intro q ω z hq hω hz S hs hl tgt hzero
  have hp := colour_root32 hq
  obtain ⟨nz,nv,tv⟩ := torsion_phase hp hz
  obtain ⟨k,ε,j,H⟩ := conductor_done ((q^5)^4) (ω^2) ((q^5)^3*z)
    (original_cubic hp) (fourier_square hω) nv tv
  let b := anchor31 k
  let m := odd (mu32 (oddBits S b))
  let c := lhs (-paley S b) (nu32 (oddBits S b))
  have E := H (mass S tgt) m c (mass_ne S tgt hs hl)
  have eb := original_banks32 hq hω nz S tgt (anchor_ne k)
  dsimp only at eb
  have eq := eb.symm.trans hzero
  have hd : ((q^5)^4)^2-(q^5)^4 = skew31 (q^5) :=
    congrArg (fun a : ℂ => a-(q^5)^4) (pow_mul (q^5) 4 2).symm
  dsimp only at E
  rw [hd] at E
  exact (both_ends32 hω S tgt hs hl k ε j) (E eq)

end RFT31.OriginalSix.Pilot
