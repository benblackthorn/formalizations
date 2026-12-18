module

public import ConductorDescent.Applications.LowBins

/-!
# The opposite projection of a modular row

For each of nine lags use the three bins at zero, one and minus one.
Read each residue with three bits. In the opposite projection negate
the digit and subtract the residue from the required sum.
-/

public section

namespace ConductorDescent.Nineteen.Low.Check

open OddCatalog Nineteen.Columns SignedKeys

/-- A requested bin value in the forward or opposite projection. -/
@[expose]
def probe (b : Bank) (r : Bool) (t d s : ℕ) :=
  if r then hit b ((5-d)%5) t (((if d = 0 then 8 else 5)-s)%5) else hit b d t s

/-- Eighty-one bits of the projection. -/
@[expose]
def sample (b : Bank) (r : Bool) (j : ℕ) : ℕ :=
  let d := if j < 27 then 0 else if j < 54 then 1 else 4
  let f := probe b r (1+(j%27)/3) d
  if j%3 == 0 then f 1 ||| f 3 else if j%3 == 1 then f 2 ||| f 3 else f 4

variable {b : Bank} {i k d s : ℕ}

private theorem paired_values : ∀ d s : Fin 5, ∀ x y : ZMod 5,
    x+y+(if (d.val : ZMod 5) = 0 then 2 else 0) = 0 →
      (x = (s.val : ZMod 5) ↔ y = ↑(((if d.val = 0 then 8 else 5)-s.val)%5)) := by
  decide +kernel

private theorem paired_probe (h : Valid b i) (h' : Valid b k)
    (hp : Coupled (row b i) (row b k)) {t : ℕ} (ht : (t : ZMod 19) ≠ 0)
    (hd : d < 5) (hs : s < 5) :
    (probe b false t d s).testBit i = (probe b true t d s).testBit k := by
  have he := hp _ ht d
  rw [hist_neg] at he
  apply Bool.eq_iff_iff.mpr
  simp only [probe, ite_true, Bool.false_eq_true, ite_false]
  rw [hit_bit h _ _ hs, hit_bit h' _ _ (by omega), negative hd]
  exact paired_values ⟨d, hd⟩ ⟨s, hs⟩ _ _ he

private theorem equal_probe (h : Valid b i) (h' : Valid b k)
    (hp : row b i = row b k) (r : Bool) (t d : ℕ) (hs : s < 5) :
    (probe b r t d s).testBit i = (probe b r t d s).testBit k := by
  apply Bool.eq_iff_iff.mpr
  rw [probe]
  split
  · rw [hit_bit h _ _ (by omega), hit_bit h' _ _ (by omega), hp]
  rw [hit_bit h _ _ hs, hit_bit h' _ _ hs, hp]

theorem equal_sample (h : Valid b i) (h' : Valid b k)
    (hp : row b i = row b k) (r : Bool) (j : ℕ) :
    (sample b r j).testBit i = (sample b r j).testBit k := by
  have he {s : ℕ} := equal_probe (s := s) h h' hp r
  simp only [sample, apply_ite (Nat.testBit · i), apply_ite (Nat.testBit · k),
    Nat.testBit_or, he _ _ (by decide : 1 < 5), he _ _ (by decide : 2 < 5),
    he _ _ (by decide : 3 < 5), he _ _ (by decide : 4 < 5)]

theorem paired_sample (h : Valid b i) (h' : Valid b k)
    (hp : Coupled (row b i) (row b k)) (j : ℕ) :
    (sample b false j).testBit i = (sample b true j).testBit k := by
  have ht : (↑(1+(j%27)/3) : ZMod 19) ≠ 0 := by
    intro hz
    have he := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at he
    omega
  have hd : (if j < 27 then 0 else if j < 54 then 1 else 4 : ℕ) < 5 := by
    split
    · decide
    split <;> decide
  have he {s : ℕ} := paired_probe (s := s) h h' hp ht hd
  simp only [sample, apply_ite (Nat.testBit · i), apply_ite (Nat.testBit · k),
    Nat.testBit_or, he (by decide : 1 < 5), he (by decide : 2 < 5),
    he (by decide : 3 < 5), he (by decide : 4 < 5)]

end ConductorDescent.Nineteen.Low.Check
