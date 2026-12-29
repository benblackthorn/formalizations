module

public import Order25GapPairDescent
import Order25GapPairPhysical
import Mathlib.Algebra.Field.ZMod

public section

/- Actual ordered arrows, indexed by their two physical key pairs.
   On the pure axes the charge is zero. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair

open LegendrePairs.Order25.Lines (tone tone_zero)

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- Each pair of blocks relates two Fourier modes by its rectangle phase. -/
@[expose]
def Edges (b : Bool) (u : F) (x : Modes) : Prop :=
  ∀ a c : Axis, x a (outFreq u a c) =
    tone (-(u*tilt b*cost a c)) * x c (inFreq u a c)

theorem edge_iff (b : Bool) (u : F) (hu : u ≠ 0) (x : Modes) :
    packed b u x = x ↔ Edges b u x := by
  constructor
  · intro h a c
    have e := congrFun (congrFun h a) (outFreq u a c)
    simp only [packed,dest_out u hu] at e
    exact e.symm
  · intro h
    funext a p
    have e := h a (dest u a p)
    rw [out_dest u hu] at e
    exact e.symm

theorem one_edges (b : Bool) (x : Modes) : x ∈ oneClock b ↔ Edges b 1 x :=
  (one_iff b x).trans (edge_iff b 1 one_ne_zero x)

theorem every_edges (b : Bool) (x : Modes) :
    x ∈ allClocks b ↔ ∀ u : F, u ≠ 0 → Edges b u x := by
  rw [every_iff]
  exact ⟨fun h u hu => (edge_iff b u hu x).mp (h u hu),
    fun h u hu => (edge_iff b u hu x).mpr (h u hu)⟩

theorem port_ne {t s : F} (k : F) (ne : t ≠ s) : port k t ≠ port k s := by
  intro h
  have e := congrArg (port k) h
  rw [port_involution,port_involution] at e
  exact ne e

theorem constant_step {d : F} (hd : d ≠ 0) (f : F → ℂ)
    (step : ∀ t, f t = f (t+d)) (a c : F) : f a = f c := by
  have walk (n : ℕ) : f (a + (n:F)*d) = f a := by
    induction n with
    | zero => rw [Nat.cast_zero,zero_mul,add_zero]
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,← step,ih]
  have cast : ∀ x : F, (x.val:F)=x := by decide
  have e := walk ((c-a)/d).val
  rw [cast,div_mul_cancel₀ _ hd,show a+(c-a)=c by ring] at e
  exact e.symm

theorem pure_column {b : Bool} {x : Modes} (h : Edges b 1 x)
    (s k r : F) (hr : r ≠ 0) : x (s,k) (0,r) = x (0,k) (0,r) := by
  let f := fun t => x (port k t,k) (0,r)
  have move (t : F) : f t = f (t+r) := by
    have e := h (port k t,k) (port k (t+r),k)
    simp only [outFreq,inFreq,cost,port_involution,one_mul,sub_self,
      show t+r-t=r by ring,mul_zero,neg_zero,tone_zero] at e
    exact e
  have e := constant_step hr f move (port k s) (port k 0)
  simp only [f,port_involution] at e
  exact e

theorem pure_row {b : Bool} {x : Modes} (h : Edges b 1 x)
    (s k p : F) (hp : p ≠ 0) : x (s,k) (p,0) = x (s,0) (p,0) := by
  let f := fun t => x (s,t) (p,0)
  have move (t : F) : f t = f (t+p) := by
    have e := h (s,t) (s,t+p)
    simp only [outFreq,inFreq,cost,one_mul,sub_self,show t+p-t=p by ring,
      mul_zero,neg_zero,tone_zero] at e
    exact e
  exact constant_step hp f move k 0

end LegendrePairs.Order25.FifthCensus.GapPair
end
