module

public import RFT31P17Literal
public import RFT31RigidHistogram

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.CyclicFibre

open P17

/-- True is the equal-height cell, including two raised entries. -/
abbrev slot (h j : Time) : Bool × Fin 3 :=
  (raised (j + h) == raised j,
    ⟨(digit (j + h) + 2 * digit j) % 3, Nat.mod_lt _ (by decide)⟩)

/-- Number of positions carrying a given lag label. -/
noncomputable abbrev count (h : Time) (r : Bool × Fin 3) : ℤ :=
  RigidTrace.accumulate (fun j => if slot h j = r then 1 else 0) 26

/-- Required six multiplicities for an ordinary lag. -/
abbrev ordinary (h : Time) : Prop :=
  count h (true, 0) = 4 ∧ count h (true, 1) = 5 ∧ count h (true, 2) = 5 ∧
  count h (false, 0) = 4 ∧ count h (false, 1) = 4 ∧ count h (false, 2) = 4

theorem regroup (h : Time) (g : Bool × Fin 3 → ℂ) :
    (∑ j, g (slot h j)) = ∑ r, (count h r : ℂ) * g r := by
  have hc (r : Bool × Fin 3) : count h r =
      ∑ j : Time, if slot h j = r then (1 : ℤ) else 0 :=
    RigidTrace.on_times fun j => if slot h j = r then 1 else 0
  have hs (f : Time → ℤ) : ((∑ j, f j : ℤ) : ℂ) = ∑ j, (f j : ℂ) :=
    map_sum (Int.castRingHom ℂ) f Finset.univ
  have he (a b : Bool × Fin 3) :
      ((if a = b then 1 else 0 : ℤ) : ℂ) = if a = b then (1 : ℂ) else 0 := by
    split <;> simp
  simp only [hc, hs, he, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.CyclicFibre
