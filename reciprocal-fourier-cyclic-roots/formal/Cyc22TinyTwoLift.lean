module

public import Cyc22TinyTwoMask

public section

noncomputable section
namespace Cyc22Tiny11.TwoHits
open scoped BigOperators Classical

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact
variable {K L : Type} [Field K] [Field L] {p : F → Bool} {x y : F} {w : L}
  {e : ℤ →+* L} {r : ℤ →+* K}

private theorem read_value (per : w^11 = 1) (T : Integral.Transfer e r (power w))
    (p : F → Bool) (x h : F) : T.Reads (power w h * value w p x) (roll p T.Y x h) := by
  unfold value roll
  rw [Finset.mul_sum]
  refine T.total _ _ fun j => ?_
  cases u : p j with
  | false => simpa using T.origin
  | true => simpa [Orbit.plus w per] using T.atom (h+x*j)

/-- Lift only integer relations between cyclic translates of the same source
    root. No claim that the characteristic-two shadow is a ring image of L. -/
theorem source_mask (P : Place K) (e : ℤ →+* L) (inj : Function.Injective e)
    (r : ℤ →+* K) (per : w^11 = 1) (live : w ≠ 1) (hx : x ≠ 0) (hy : y ≠ 0)
    (eq : value w p x = value w p y) (j : F) : p (x*j) = p (y*j) := by
  have nx : power w ≠ 0 := by
    intro dead
    have at0 : power w 0 = 0 := congrFun dead 0
    rw [power,show (0 : F).val = 0 by decide,pow_zero] at at0
    exact one_ne_zero at0
  obtain ⟨T⟩ := Integral.extract e inj r P.two (power w) nx
  have mean : (∑ h : F, T.Y h) = 0 :=
    T.equal_zero (T.total (power w) T.Y T.atom) (Orbit.mean w per live)
  have same : roll p T.Y x = roll p T.Y y := by
    funext h
    have both := T.plus (read_value per T p x h) (T.sign P.two (read_value per T p y h))
    have z := T.equal_zero both (by rw [eq,add_neg_cancel])
    exact add_right_cancel (z.trans (P.cancel (roll p T.Y y h)).symm)
  by_contra bad
  have zero : transform P.z T.Y = 0 := by
    funext m
    change transform P.z T.Y m = 0
    by_cases hm : m = 0
    · subst m
      simp only [transform,entry,zero_mul,P.zero,one_mul,mean]
    by_contra nz
    apply bad
    refine same_mask (Orbit.mode P m hm) hx hy ?_ j
    apply mul_right_cancel₀ nz
    rw [← read_roll P T.Y x m hm,← read_roll P T.Y y m hm,same]
  apply T.live
  funext t
  change T.Y t = 0
  rw [← P.inverse T.Y t,zero,transform_zero]

theorem mask_value (w : L) (hx : x ≠ 0) (hy : y ≠ 0)
    (same : ∀ j, p (x*j) = p (y*j)) : value w p x = value w p y := by
  unfold value
  rw [← Equiv.sum_comp (stretch y hy) (fun j => if p j then power w (x*j) else 0),
    ← Equiv.sum_comp (stretch x hx) (fun j => if p j then power w (y*j) else 0)]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (if p (y*j) then power w (x*(y*j)) else 0) =
    (if p (x*j) then power w (y*(x*j)) else 0)
  rw [same j,show x*(y*j) = y*(x*j) by ring]

end Cyc22Tiny11.TwoHits
end
