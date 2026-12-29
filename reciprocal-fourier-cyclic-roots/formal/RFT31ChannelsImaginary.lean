module

public import RFT31ChannelsStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Channels

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity T39Orbit

variable {ω u : ℂ} {w P : Time → ℂ} {T : Finset Time} {n : ℕ}
  {z i : R} {d b c : Bool}

attribute [local instance] Legendre.Kary.Signed.Laurent.FourierNewton.T39Orbit.primeOrbitStatement

theorem imagShape (d : Bool) (T : Finset Time) (z : R) :
    imagSum d T z = (diff T z - diff T (-z))*factor d := by
  have he (i : R) :
      imagTerm d T z i =
        (if i = 1 then diff T z * factor d else 0) -
          (if i = -1 then diff T (-z) * factor d else 0) := by
    by_cases hp : i = 1
    · subst i
      simp [imagTerm,oddImag,show (1 : R) ≠ -1 by decide]
    by_cases hn : i = -1
    · subst i
      simp [imagTerm,oddImag,hp,div_neg]
    simp [imagTerm,oddImag,hp,hn]
  simp only [imagSum,he,Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
    ite_eq_left (Finset.mem_univ _)]
  exact (sub_mul _ _ _).symm

theorem mirror (hf : flat d T n) (z : R) : diff T (-z) = diff T z := by
  by_cases hz : z = 0
  · rw [hz,neg_zero]
  have h := (hf z hz).2
  rw [imagShape] at h
  have hn : factor d ≠ 0 := by cases d <;> decide
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hn)).symm

theorem cardThirteen (hf : flat d T n) (hn : T.Nonempty) (hp : T ≠ Finset.univ) :
    T.card = 13 := by
  have h := (hf 1 one_ne_zero).1
  unfold residue at h
  have h₁ : 0 < T.card := Finset.card_pos.mpr hn
  have h₂ : T.card < (Finset.univ : Finset Time).card := by
    apply Finset.card_lt_card
    exact ⟨Finset.subset_univ _,fun h => hp (Finset.Subset.antisymm (Finset.subset_univ _) h)⟩
  rw [Finset.card_univ,ZMod.card] at h₂
  omega

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Channels
