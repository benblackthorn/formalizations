module

public import Order25SpectrumLocalPivots
import Mathlib.Algebra.Field.ZMod

public section

/- For every unit u, the only reindexing scales the two secondary coordinates by
   u. On input modes this changes p to u*p on the SAME vector. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.LocalPacket

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open LegendrePairs.Order25.Lines (tone)
open General (letter basic digit_at Paths ordered_test startRay endRay toll)

/-- Multiply both frequency coordinates by the same field element. -/
@[expose]
def multiply (u : F) (a : Axis) : Axis := (u*a.1,u*a.2)
/-- A nonzero common scale permutes the frequency pairs with inverse reciprocal scaling. -/
def freqIso (u : F) (hu : u≠0) : Equiv.Perm Axis where
  toFun := multiply u
  invFun := multiply u⁻¹
  left_inv a := by simp [multiply,hu]
  right_inv a := by simp [multiply,hu]

/-- Scale only the second coordinate by a nonzero multiplier. -/
def secondary (u : F) (hu : u≠0) : Equiv.Perm Axis where
  toFun a := (a.1,u*a.2)
  invFun a := (a.1,u⁻¹*a.2)
  left_inv a := by simp [hu]
  right_inv a := by simp [hu]

/-- Multiply the phase offsets by u for the corresponding change of root. -/
def raiseTable (T : PhaseTable) (u : F) : PhaseTable := fun a => u*T a

theorem scale_read (T : PhaseTable) (u : F) (hu : u≠0) :
    Read (letter basic (raiseTable T u)) (fun i j => u*letter basic T i j)
      (secondary u hu) (secondary u hu) (fun _ => 0) (fun _ => 0) := by
  intro i j
  change u*(i.2*j.1+T (i.1,j.1)+j.2*i.1) =
    (u*i.2)*j.1+u*T (i.1,j.1)+(u*j.2)*i.1 + 0 + 0
  ring

theorem scale_test (T : PhaseTable) (u : F) (hu : u≠0) (X : V) :
    X ∈ eqs (RingHom.id ℂ) (play (letter basic T) u) ↔
    relabel (secondary u hu).symm (secondary u hu).symm X ∈
      eqs (RingHom.id ℂ) (General.H basic (raiseTable T u)) := by
  have h := scale_read T u hu
  constructor
  · intro e
    exact tangent_map (read_back h) (RingHom.id ℂ) (X:=X) e
  · intro e
    have m := tangent_map h (RingHom.id ℂ)
      (X:=relabel (secondary u hu).symm (secondary u hu).symm X) e
    have back : relabel (secondary u hu) (secondary u hu)
        (relabel (secondary u hu).symm (secondary u hu).symm X) = X :=
      relabel_back (secondary u hu).symm (secondary u hu).symm X
    rw [back] at m
    exact m

theorem pack_scaled (u : F) (hu : u≠0) (X : V) (a p : Axis) :
    pack (relabel (secondary u hu).symm (secondary u hu).symm X) a p =
    pack X a (multiply u p) := by
  let f : Axis → ℂ := fun z => tone (-(dot p z)) * X (a.1,u⁻¹*z.1) (a.2,u⁻¹*z.2)
  simp only [pack_at,relabel_at]
  change (∑ z, f z) * (25:ℂ)⁻¹ = _
  rw [← Equiv.sum_comp (freqIso u hu) f]
  unfold analyse
  apply congrArg (fun x : ℂ => x * (25:ℂ)⁻¹)
  refine Finset.sum_congr rfl fun z _ => ?_
  have e : dot p (multiply u z) = dot (multiply u p) z := by
    simp only [dot,multiply]; ring
  change tone (-(dot p (multiply u z))) *
      X (a.1,u⁻¹*(u*z.1)) (a.2,u⁻¹*(u*z.2)) = _
  have cancel (t : F) : u⁻¹*(u*t) = t := by rw [← mul_assoc,inv_mul_cancel₀ hu,one_mul]
  rw [e,cancel,cancel]

/-- The weighted recurrence on a constant profile after scaling both frequencies by u. -/
@[expose]
def unitLaw (T : PhaseTable) (u : F) (x : Modes) : Prop :=
  ∀ a c, x a (multiply u (startRay basic a c)) =
    tone (-(u*toll T a c)) * x c (multiply u (startRay basic a c))

theorem at_unit (T : PhaseTable) (u : F) (hu : u≠0) (x : Modes) :
    unpack x ∈ eqs (RingHom.id ℂ) (play (letter basic T) u) ↔ unitLaw T u x := by
  rw [scale_test T u hu]
  let Y := relabel (secondary u hu).symm (secondary u hu).symm (unpack x)
  have read := ordered_test basic (raiseTable T u) (fun i j => Y i j)
  change Y ∈ eqs (RingHom.id ℂ) (General.H basic (raiseTable T u)) ↔
    Paths basic (raiseTable T u) (pack Y) at read
  have e (a c : Axis) : toll (raiseTable T u) a c = u*toll T a c := by
    simp only [toll,raiseTable]; ring
  have d (a c : Axis) : endRay basic a c = startRay basic a c := rfl
  rw [read]
  simp only [Paths,unitLaw,Y,pack_scaled,pack_unpack,e,d]

/-- Impose the weighted recurrence for all four nonzero multipliers in common coordinates. -/
@[expose]
def together (T : PhaseTable) (x : Modes) := ∀ u : F, u≠0 → unitLaw T u x

theorem all_read (T : PhaseTable) (x : Modes) :
    x ∈ packet (allRows (letter basic T)) ↔ together T x := by
  change unpack x ∈ system ℂ (letter basic T) Finset.univ ↔ _
  rw [system_iff,shared]
  exact ⟨fun h u hu => (at_unit T u hu x).mp (h u hu),
    fun h u hu => (at_unit T u hu x).mpr (h u hu)⟩

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.LocalPacket
end
