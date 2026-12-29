module

import Cyc22EraseFlagsCut
public import Cyc22ErasePinCharge

public section

/- A second deletion would put rank ten on only nine columns.
   The coefficient pin L is in V, not a chart gauge on Fw. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.RadialBlock.Pin
open scoped BigOperators Classical

variable {q : ℂ} {A V : Finset G} {h w : G → ℂ}

theorem right_null (line : Lines q A V h w) : w ∈ K q A V := by
  constructor
  · intro i hi
    by_contra nz
    exact hi ((line.2.1 i).mp nz)
  · intro i hi
    rw [wave_read]
    by_contra nz
    exact Finset.mem_compl.mp ((line.2.2.2 i).mp nz) hi

theorem no_other (cv : V.card = 11) (rk : (subFourier q A V).rank = 10)
    (line : Lines q A V h w) (L : ↥V) {z : G → ℂ} (mem : z ∈ K q A V)
    (pin : z L.val = 0) : z = 0 := by
  have first := erase_column L.val L.property (right_null line)
    ((line.2.1 L.val).mpr L.property)
  have rest : z ∈ K q A (V.erase L.val) := by
    refine ⟨?_,mem.2⟩
    intro j hj
    by_cases eqn : j = L.val
    · rw [eqn,pin]
    · exact mem.1 j (fun t => hj (Finset.mem_erase.mpr ⟨eqn,t⟩))
  funext j
  change z j = 0
  by_contra nz
  have live : j ∈ V.erase L.val := by
    by_contra out
    exact nz (rest.1 j out)
  have second := erase_column j live rest nz
  have len := Finset.card_erase_add_one L.property
  have last := Finset.card_erase_add_one live
  have tally := read_rank q A ((V.erase L.val).erase j)
  have cap : (subFourier q A ((V.erase L.val).erase j)).rank ≤
      ((V.erase L.val).erase j).card := (Nat.le_add_right _ _).trans tally.le
  have e := Nat.add_le_add_right (Nat.add_le_add_right cap 1) 1
  rw [second,first,rk,last,len,cv] at e
  exact (by decide : ¬ (10+1+1:ℕ) ≤ 11) e

theorem along (cv : V.card = 11) (rk : (subFourier q A V).rank = 10)
    (line : Lines q A V h w) (L : ↥V) {z : G → ℂ} (mem : z ∈ K q A V) :
    ∃ c : ℂ, ∀ j, z j = c*w j := by
  let c := z L.val / w L.val
  have nz := (line.2.1 L.val).mpr L.property
  have rest : z - c • w ∈ K q A V :=
    (K q A V).sub_mem mem ((K q A V).smul_mem c (right_null line))
  have pin : (z - c • w) L.val = 0 := by
    change z L.val - z L.val / w L.val * w L.val = 0
    rw [div_mul_cancel₀ _ nz,sub_self]
  have eqn := sub_eq_zero.mp (no_other cv rk line L rest pin)
  exact ⟨c,fun j => congrFun eqn j⟩

/-- Transformed padded vector with a coordinate correction at the pinned equation. -/
@[expose] def rowPlus (q : ℂ) (V : Finset G) (I : G) (L : ↥V) (p : ↥V → ℂ) (i : G) :=
  fwd q (pad V p) i + probe I i * p L

theorem pairing (line : Lines q A V h w) (I : ↥A) (L : ↥V) (p : ↥V → ℂ) :
    (∑ i ∈ A, h i * rowPlus q V I.val L p i) = h I.val * p L := by
  simp only [rowPlus,mul_add,Finset.sum_add_distrib]
  rw [left_null line,zero_add]
  simp only [← mul_assoc,← Finset.sum_mul]
  rw [read_probe A h I.val I.property]

theorem border_zero (cv : V.card = 11) (rk : (subFourier q A V).rank = 10)
    (line : Lines q A V h w) (I : ↥A) (L : ↥V) (p : ↥V → ℂ)
    (zero : ∀ i ∈ A, rowPlus q V I.val L p i = 0) : p = 0 := by
  have ev := pairing line I L p
  have vanish : (∑ i ∈ A, h i * rowPlus q V I.val L p i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [zero i hi,mul_zero]
  have pin : p L = 0 :=
    (mul_eq_zero.mp (ev.symm.trans vanish)).resolve_left ((line.1 I.val).mpr I.property)
  have mem : pad V p ∈ K q A V := by
    refine ⟨off_pad p,?_⟩
    intro i hi
    simpa only [rowPlus,pin,mul_zero,add_zero] using zero i hi
  have eqn := no_other cv rk line L mem ((at_pad p L).trans pin)
  funext j
  exact (at_pad p j).symm.trans (congrFun eqn j.val)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.RadialBlock.Pin
end
