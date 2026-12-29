module

import Cyc22LiveMove
public import Cyc22EraseSplitWave
public import Cyc22EraseFlagsAddress
public import Cyc22EraseReadback
import Cyc22LiveOpposite

public section

/- An actual one-bit input forces the two output key supports
   to coincide. This excludes pure layers at eleven on both shores. -/
open Cyc22.LengthInterface.Boundary renaming freq_count → reflected_card
open Cyc22.LengthInterface.Boundary renaming freq_mem → in_freqZeros

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split
open scoped BigOperators Classical

variable {q : ℂ} {A V W : Finset G} {x : G → ℂ}

variable {z : G → ℂ}

theorem round_mem (hq : IsPrimitiveRoot q 22) (hz : z ∈ K q A V) :
    fwd q z ∈ K q (freqZeros V) Aᶜ := by
  constructor
  · intro i hi
    apply hz.2
    by_contra out
    exact hi (Finset.mem_compl.mpr out)
  · intro j hj
    exact (twice hq z j).mpr (hz.1 (-j) ((in_freqZeros V j).mp hj))

theorem back_mem (hq : IsPrimitiveRoot q 22) (hz : z ∈ K q (freqZeros V) Aᶜ) :
    reflected q z ∈ K q A V := by
  constructor
  · intro i hi
    have left : -i ∈ freqZeros V := (in_freqZeros V (-i)).mpr (by rw [neg_neg]; exact hi)
    rw [reflected,hz.2 (-i) left,zero_div]
  · intro j hj
    rw [wave_inverse hq]
    exact hz.1 j (fun bad => Finset.mem_compl.mp bad hj)

/-- Fourier equivalence of the nullspaces before and after support exchange. -/
@[expose] def exchange (hq : IsPrimitiveRoot q 22) (A V : Finset G) :
    K q A V ≃ₗ[ℂ] K q (freqZeros V) Aᶜ where
  toFun x := ⟨fwd q x.val,round_mem hq x.property⟩
  invFun y := ⟨reflected q y.val,back_mem hq y.property⟩
  left_inv x := Subtype.ext (wave_reverse hq x.val)
  right_inv y := Subtype.ext (wave_inverse hq y.val)
  map_add' x y := Subtype.ext (funext fun i => map_add (readWave q i) x.val y.val)
  map_smul' t x := Subtype.ext (funext fun i => map_smul (readWave q i) t x.val)

theorem across (hq : IsPrimitiveRoot q 22) (A V : Finset G) :
    dim q A V = dim q (freqZeros V) Aᶜ :=
  (exchange hq A V).finrank_eq

theorem absent {b : Bool} (one : ExactSupport x V)
    (small : ¬ 0 < (layer V b).card) : component x b = 0 := by
  funext i
  change x (tag b i) = 0
  by_contra nz
  exact small (Finset.card_pos.mpr ⟨i,(in_layer V b i).mpr ((one _).mp nz)⟩)

theorem same_keys (hq : IsPrimitiveRoot q 22)
    (two : ExactSupport (wave q x) W) {b : Bool} (z : component x b = 0) :
    layer W false = layer W true := by
  apply Finset.ext
  intro j
  rw [← wave_read] at two
  rw [in_layer,in_layer,← two _,← two _,
    physical_split hq x false,physical_split hq x true]
  cases b <;> simp [z,shortWave]

theorem occupied (hq : IsPrimitiveRoot q 22) (one : ExactSupport x V)
    (two : ExactSupport (wave q x) W) (n : W.card = 11) :
    ∀ b : Bool, 0 < (layer V b).card := by
  intro b
  by_contra small
  have same := same_keys hq two (absent one small)
  have size := split_card W
  rw [same] at size
  have test : ∀ i : Fin 12, i.val + i.val ≠ 11 := by decide
  have hl : (layer W true).card < 12 := by linarith only [size,n]
  exact test ⟨_,hl⟩ (size.symm.trans n)

theorem across_support (hq : IsPrimitiveRoot q 22) (one : ExactSupport x V)
    (two : ExactSupport (wave q x) Aᶜ) :
    ExactSupport (wave q x) Aᶜ ∧ ExactSupport (wave q (wave q x)) (freqZeros V)ᶜ := by
  refine ⟨two, ?_⟩
  intro i
  rw [Cyc22.LengthInterface.Boundary.wave_twice hq, Finset.mem_compl, in_freqZeros,
    not_not, ← one (-i)]
  exact mul_ne_zero_iff_left (by norm_num : (22 : ℂ) ≠ 0)

theorem mixed_eleven (hq : IsPrimitiveRoot q 22) (ca : A.card = 11)
    (cv : V.card = 11) (one : ExactSupport x V)
    (two : ExactSupport (wave q x) Aᶜ) :
    (∀ b : Bool, 0 < (layer V b).card) ∧
    (∀ b : Bool, 0 < (layer Aᶜ b).card) := by
  obtain ⟨other,back⟩ := across_support (A := A) hq one two
  have gc : Fintype.card G = 22 := ZMod.card 22
  have cs : (Aᶜ).card = 11 := by rw [Finset.card_compl,gc,ca]
  have ct : ((freqZeros V)ᶜ).card = 11 := by
    rw [Finset.card_compl,gc,reflected_card cv]
  exact ⟨occupied hq one two cs,occupied hq other back ct⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split
end
