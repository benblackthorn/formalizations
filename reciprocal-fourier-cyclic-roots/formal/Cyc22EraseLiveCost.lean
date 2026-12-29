module

public import Cyc22EraseLiveDeck

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Deck
open scoped BigOperators Classical
open Split (tag layer in_layer component shortWave)
open Split.Dyad (chi chi_add)
open Split.Trace (stripe)

variable {q : ℂ} {M : Finset Key} {Y : Finset G} {h w : G → ℂ}

/-- Twice the affine character sum with diagonal correction. -/
@[expose] def cost {K : Type} [CommRing K] (u : Key → K) (M : Finset Key) (y i : Key) : K :=
  2 * (∑ x ∈ M, u ((1-x)*y+x*i)) - (if y = i then 11*u y else 0)

theorem rows_bits (M : Finset Key) :
    layer (rows M) true = insert 0 M ∧ layer (rows M)ᶜ false = insert 1 M := by
  refine ⟨?_,(paired_keys M).1⟩
  ext x
  exact (in_layer _ _ _).trans (rows_at M true x)

theorem weighted (hq : IsPrimitiveRoot q 22) (off : 1 ∉ M)
    (line : Lines q (rows M) Y h w) {y : Key} (gap : y ∈ layer Yᶜ false) :
    wave q w (tag false 1) +
      2*(∑ x ∈ M, chi q ((1-x)*y)*shortWave q (component w true) x) =
        11*chi q y*component w true y := by
  have mem := Split.present (A := rows M) line.2.1 line.2.2.2
  erw [bit_compl,Finset.mem_compl] at gap
  have eqn := Split.Trace.stripe_sum hq mem true false y gap
  erw [(rows_bits M).2,Finset.sum_insert off] at eqn
  calc
    _ = chi q y * (chi q (-(y*1)) * stripe q w true false 1) +
        chi q y * (∑ k ∈ M, chi q (-(y*k)) * stripe q w true false k) := by
          apply congrArg₂ (· + ·)
          · erw [LiveTwo.weight hq,sub_self,zero_mul,LiveTwo.chi_zero,one_mul,LiveTwo.at_false]
            rfl
          · rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro k hk
            have sel : tag true k ∈ rows M := by
              rw [rows_at]
              exact Finset.mem_insert_of_mem hk
            erw [LiveTwo.weight hq,Split.Trace.stripe_pair hq mem true false k sel]
            ring
    _ = _ := by erw [← mul_add,eqn]; ring

theorem billing (hq : IsPrimitiveRoot q 22) (line : Lines q (rows M) Y h w) (y : Key) :
    (∑ i ∈ (show Finset Key from layer Y true), cost (chi q) M y i * component w true i) =
      2*(∑ x ∈ M, chi q ((1-x)*y)*shortWave q (component w true) x) -
        11*chi q y*component w true y := by
  have diagonal : (∑ i ∈ (show Finset Key from layer Y true), (if y = i then 11*chi q y else 0) *
      component w true i) = 11*chi q y*component w true y := by
    by_cases yes : y ∈ (show Finset Key from layer Y true)
    · erw [Finset.sum_eq_single_of_mem y yes
        (fun i _ ne => by rw [ite_eq_right (Ne.symm ne),zero_mul]),
        ite_eq_left rfl]
    have dead := Split.on_bit (Split.present (A := rows M) line.2.1 line.2.2.2) true y yes
    rw [dead,mul_zero]
    apply Finset.sum_eq_zero
    intro i hi
    rw [ite_eq_right (fun eq : y = i => yes (eq.symm ▸ hi)),zero_mul]
  simp only [cost,sub_mul (2 * _ : ℂ)]
  erw [Finset.sum_sub_distrib,diagonal]
  apply congrArg (· - 11*chi q y*component w true y)
  simp only [component_modes hq line,tone,chi_add hq,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  erw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  erw [← Finset.mul_sum, ← Finset.mul_sum]

theorem right_ledger (hq : IsPrimitiveRoot q 22) (off : 1 ∉ M)
    (line : Lines q (rows M) Y h w) {y : Key} (gap : y ∈ layer Yᶜ false) :
    (∑ i ∈ (show Finset Key from layer Y true), cost (chi q) M y i * component w true i) =
      -wave q w (tag false 1) := by
  rw [billing hq line,← weighted hq off line gap]
  ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Deck
end
