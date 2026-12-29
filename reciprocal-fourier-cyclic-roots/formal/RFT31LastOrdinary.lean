module

public import RFT31LastReady
public import RFT31LastTotal
import Mathlib.Data.Nat.ModEq

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

open HalfGuard AnchorSlot

variable {d e p a c k f g r : ℕ}

theorem result_cast (f g k : Label) :
    (result f.val g.val k.val : ZMod 8) = mark8 f g k := by
  have he (l : Label) : k.val = l.val ↔ k = l :=
    ⟨fun h => ZMod.val_injective 26 h, fun h => congrArg ZMod.val h⟩
  simp only [result, mark8, he]
  split <;> split <;> decide

theorem by_full (hd : ready d r) (f g : Label)
    (hh : entire d p a f.val g.val = true) : selected p a := by
  refine ⟨read 8 d,hd.1,hd.2.1,f,g,?_⟩
  intro k
  unfold entire at hh
  have he := every_at hh k.val_lt
  have hi := beq_iff_eq.mp he
  have hx := (ZMod.natCast_eq_natCast_iff' (column d p a k.val)
    (result f.val g.val k.val) 8).mpr hi
  rw [read_column, result_cast] at hx
  exact hx

theorem common (k : Label) : mark8 0 0 k = 4 := by
  unfold mark8
  split <;> decide

theorem fold_column (hd : ready d r) (hr : r ∣ 390)
    (ha : a ≡ c [MOD r]) (p : ℕ) (k : Label) :
    col (read 8 d) p a k = (column d p c (k.val%13) : ZMod 8) := by
  have h : ∀ j : Label, 690*j.val ≡ 690*(j.val%13) [MOD 390] := by decide
  have hk := (h k).of_dvd hr
  rw [read_column]
  refine Finset.sum_congr rfl ?_
  intro j _
  exact hd.2.2.2 _ _ (entry_congr hd.2.2.1 ha hk p j.1.val j.2.val)

theorem by_short (hd : ready d r) (hr : r ∣ 390)
    (ha : a ≡ c [MOD r]) (hh : short d p c = true) : selected p a := by
  refine ⟨read 8 d,hd.1,hd.2.1,0,0,?_⟩
  intro k
  rw [fold_column hd hr ha, common]
  unfold short at hh
  have hi := every_at hh (Nat.mod_lt k.val (by decide : 0 < 13))
  have hx : column d p c (k.val%13) % 8 = 4 := beq_iff_eq.mp hi
  exact (ZMod.natCast_eq_natCast_iff' _ 4 8).mpr hx

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry
