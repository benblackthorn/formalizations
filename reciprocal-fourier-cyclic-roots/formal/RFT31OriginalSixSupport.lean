module

import RFT31Mod60Phase
public import RFT31OriginalSixReading
public import RFT31FaceTable

public section

open Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Mod60 renaming twelfth → twelve

noncomputable section
namespace RFT31.OriginalSix.Pilot.FaceBridge

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle
open Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth

theorem point_order (n : ℕ) (hn : 0 < n) :
    IsPrimitiveRoot (ShortWindow.point n) n :=
  Complex.isPrimitiveRoot_exp n hn.ne'

theorem parameter_power {m : Fin 391} {rev : Bool} (h : Displayed.test m rev) :
    0 < m.val ∧ (Displayed.parameter m rev)^m.val = 1 := by
  have hm : 0 < m.val := by
    apply Nat.pos_of_ne_zero
    intro e
    rcases h.1 with ⟨a,ha⟩ | ⟨a,ha⟩ | ⟨a,ha⟩ <;> rw [e,zero_mul] at ha <;> norm_num at ha
  have a := (point_order m.val hm).pow_eq_one
  refine ⟨hm,?_⟩
  unfold Displayed.parameter
  split
  · rw [inv_pow,a,inv_one]
  · exact a

theorem shifted_power {q t : ℂ} (hq : IsPrimitiveRoot q 12)
    {n : ℕ} (hn : 0<n) (h : t^n=1) :
    t ≠ 0 ∧ ∃ v : ℕ, 0<v ∧ (q*t)^v=1 := by
  have nt : t ≠ 0 := by
    intro e
    rw [e,zero_pow hn.ne'] at h
    exact zero_ne_one h
  refine ⟨nt,12*n,Nat.mul_pos (by decide) hn,?_⟩
  rw [mul_pow,pow_mul,hq.pow_eq_one,one_pow,one_mul,Nat.mul_comm 12 n,pow_mul,h,one_pow]

theorem subset_target {q ω z : ℂ} (hq : IsPrimitiveRoot q 12)
    (hω : IsPrimitiveRoot ω 26) (hz : ∃ n : ℕ, 0<n ∧ z^n=1)
    (i : Fin 6) (b : Bool) (S : Finset (ZMod 26))
    (hs : S.Nonempty) (hl : S ≠ Finset.univ) (r : Fin 26) :
    (∑ k ∈ S, lagAt (six i b) q ω z (index k)) ≠ 26*(r.val : ℂ) := by
  have ss : S ⊂ Finset.univ := ⟨Finset.subset_univ S,
    fun h => hl (le_antisymm (Finset.subset_univ S) h)⟩
  have c := Finset.card_lt_card ss
  rw [Finset.card_univ,ZMod.card] at c
  have small : (S.map index.toEmbedding).card < 26 := by
    rw [Finset.card_map]
    exact c
  have big : 0 < (S.map index.toEmbedding).card := by
    rw [Finset.card_map]
    exact Finset.card_pos.mpr hs
  have a := avoids_six i b q ω z hq hω hz (S.map index.toEmbedding) big small (r.val : ℤ)
  unfold residual at a
  have e : ((r.val : ℤ) : ℂ) = (r.val : ℂ) := by norm_cast
  rw [Finset.sum_map,e] at a
  intro eq
  exact a (sub_eq_zero.mpr eq)

/-- No inventory is needed to evaluate the six literal inputs. These
are all the actual shortened tests, including either admitted orientation. -/
theorem support_rows {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 60)
    (i : Fin 6) (b : Bool) (m : Fin 391) (rev : Bool) (ht : Displayed.test m rev)
    (S : Finset NinthRoster.Time) (hs : S.Nonempty) (hl : S ≠ Finset.univ)
    (r : Fin 26) :
    (∑ k ∈ S, Displayed.powers ζ (SixInputs.X i) b m rev k) ≠ 26*(r.val : ℂ) := by
  have hq := twelve hζ
  have hω := point_order 26 (by decide)
  obtain ⟨hm,he⟩ := parameter_power ht
  obtain ⟨nt,hz⟩ := shifted_power hq hm he
  have e (k : NinthRoster.Time) :
      Displayed.powers ζ (SixInputs.X i) b m rev k =
        lagAt (six i b) (ζ^5) (ShortWindow.point 26)
          (ζ^5*Displayed.parameter m rev) (index k) :=
    profile_lag hω (center_ne _ nt) (plain_at hζ nt i b) k
  simp only [e]
  exact subset_target hq hω hz i b S hs hl r

/-- Inventory.extra is data, not a theorem about arbitrary inventories. -/
theorem support_extra {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 60)
    (B : Mod60.Inventory) (original : B.extra = SixInputs.X) :
    Displayed.support ζ B := by
  intro i b m rev ht S hs hl r _
  rw [original]
  exact support_rows hζ i b m rev ht S hs hl r

end RFT31.OriginalSix.Pilot.FaceBridge
