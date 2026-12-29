module

public import Cyc22EraseLiveBorder

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Deck
open scoped BigOperators Classical
open Split (tag layer in_layer component shortWave)
open Split.Dyad (chi)

variable {q : ℂ} {M : Finset Key} {V : Finset G} {I H : Suit} {h w : G → ℂ}

theorem insert_signal (hq : IsPrimitiveRoot q 22) (skip : 2 ∉ M)
    (line : Lines q (rows M) V h w) :
    shortWave q (component w true) 2 ≠ 0 := by
  have yes : tag false 2 ∈ rows M := by
    erw [rows_at (x := (2:Key))]
    simp [skip,show (2:Key) ≠ 1 by decide]
  have no : tag true 2 ∉ rows M := by
    erw [rows_at (x := (2:Key))]
    simp [skip,show (2:Key) ≠ 0 by decide]
  have z : wave q w (tag false 2) = 0 := by
    by_contra nz
    exact (Finset.mem_compl.mp ((line.2.2.2 _).mp nz)) yes
  have t := (line.2.2.2 _).mpr (Finset.mem_compl.mpr no)
  erw [signal hq w] at z t
  intro off
  have e : pairWave q w (true,2) = 0 := off
  erw [e,mul_zero,add_zero] at z t
  exact t z

theorem east_live (hq : IsPrimitiveRoot q 22) (no : 0 ∉ M) (off : 1 ∉ M) (skip : 2 ∉ M)
    (live : Live q (rows M) V) (labels : Fields V I H) (f : I.Proper)
    (nz : minor (bill (chi q) M I H) I H.b H.c ≠ 0) :
    east (chi q) M I H ≠ 0 := by
  obtain ⟨h,w,line⟩ := live.2.2.2
  apply mandatory (I := I) (H := H) (bill (chi q) M I H) (component w true) (rise (chi q) I) nz
    (along_right hq no off line labels f)
  have sum : (∑ i ∈ I.keys, component w true i) = 0 := by
    rw [← labels.1]
    exact true_sum hq no line
  have must := insert_signal hq skip line
  erw [component_modes hq line, tone, labels.1] at must
  have lift := subtotal (fun x i => chi q (x*i)) f (component w true) sum 2
  intro bad
  exact must (lift.trans bad)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Deck
end
