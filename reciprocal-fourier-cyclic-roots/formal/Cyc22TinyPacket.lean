module

public import Cyc22TinyOrbit

public section

noncomputable section
namespace Cyc22Tiny11.Orbit

open scoped BigOperators Classical

variable {L K : Type} [Field L] [Field K]

/-- Nonzero supported array with zero means and vanishing shifted row sums. -/
structure Packet (V A : Layers) (Y : Index → K) : Prop where
  live : Y ≠ 0
  off : ∀ b t, ¬ V b t → ∀ h : F, Y (b,t,h) = 0
  mean_zero : ∀ b t, (∑ h : F, Y (b,t,h)) = 0
  rows : ∀ b a, A b a → ∀ h, (∑ t : F, shifted V Y b a t h) = 0

private theorem shift_read {e : ℤ →+* L} {r : ℤ →+* K}
    (w : L) (period : w^11 = 1) (two : (2 : K) = 0)
    (V : Layers) (x : Bool → F → L) (T : Integral.Transfer e r (orbit w V x))
    (b : Bool) (a t h : F) :
    T.Reads (power w h * piece w x b a t) (shifted V T.Y b a t h) := by
  have r0 : T.Reads (power w (h+a*t) * tune V x false t) (T.Y (false,t,h+a*t)) :=
    T.atom (false,t,h+a*t)
  have r1 : T.Reads (power w (h+a*t) * tune V x true t) (T.Y (true,t,h+a*t)) :=
    T.atom (true,t,h+a*t)
  by_cases ht : V false t
  · cases b with
    | false =>
      have eq : power w h * piece w x false a t = power w (h+a*t) * tune V x false t := by
        simp [piece,entry,tune,ht,plus w period]; ring
      rw [eq]
      simpa [shifted,ht] using r0
    | true =>
      have eq : power w h * piece w x true a t =
          power w (h+a*t) * tune V x false t + power w (h+a*t) * tune V x true t := by
        simp [piece,entry,tune,ht,plus w period]; ring
      rw [eq]
      simpa [shifted,ht] using T.plus r0 r1
  · cases b with
    | false =>
      have eq : power w h * piece w x false a t =
          power w (h+a*t) * tune V x false t + power w (h+a*t) * tune V x true t := by
        simp [piece,entry,tune,ht,plus w period]; ring
      rw [eq]
      simpa [shifted,ht] using T.plus r0 r1
    | true =>
      have eq : power w h * piece w x true a t =
          power w (h+a*t) * tune V x false t + -(power w (h+a*t) * tune V x true t) := by
        simp [piece,entry,tune,ht,plus w period]; ring
      rw [eq]
      simpa [shifted,ht] using T.plus r0 (T.sign two r1)

/-- A single transfer for the entire orbit: no separate choice by row or frequency. -/
theorem packet (e : ℤ →+* L) (inj : Function.Injective e) (r : ℤ →+* K)
    (two : (2 : K) = 0) (w : L) (period : w^11 = 1) (live : w ≠ 1)
    (V A : Layers) (x : Bool → F → L) (nx : x ≠ 0)
    (off : ∀ b t, ¬ V b t → x b t = 0)
    (rows : ∀ b a, A b a → (∑ t : F, piece w x b a t) = 0) :
    ∃ Y : Index → K, Packet V A Y := by
  obtain ⟨T⟩ := Integral.extract e inj r two _ (orbit_live e inj w V x nx)
  refine ⟨T.Y,T.live,?_,?_,?_⟩
  · intro b t ht h
    apply T.equal_zero (T.atom (b,t,h))
    change power w h * tune V x b t = 0
    rw [tune_off V x off b t ht,mul_zero]
  · intro b t
    apply T.equal_zero (T.total (fun h : F => power w h * tune V x b t)
      (fun h => T.Y (b,t,h)) (fun h => T.atom (b,t,h)))
    rw [← Finset.sum_mul,mean w period live,zero_mul]
  · intro b a ha h
    apply T.equal_zero (T.total (fun t : F => power w h * piece w x b a t)
      (fun t => shifted V T.Y b a t h)
      (fun t => shift_read w period two V x T b a t h))
    rw [← Finset.mul_sum,rows b a ha,mul_zero]

end Cyc22Tiny11.Orbit
end
