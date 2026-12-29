module

public import Order25GapPairFourier
import Order25GapPairPhysical
import Order25LinesEntries
import Mathlib.Algebra.Field.ZMod

public section

/- The physical pull is read before returning to frequencies.
   a=(s,k), z=(z,y); c=(s′,k′), w=(z′,y′). -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair

open scoped ComplexConjugate
open LegendrePairs.Order25.Lines (tone tone_add tone_sub)

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- The row site takes the first coordinates of the outer and inner pairs. -/
@[expose]
def leftSite (a z : Axis) : Axis := (a.1,z.1)
/-- The column site takes the second coordinates of the outer and inner pairs. -/
@[expose]
def rightSite (a z : Axis) : Axis := (a.2,z.2)

/-- Sum the rectangle kernel against a velocity matrix at every output site. -/
@[expose]
def actOn (H : Square) (X : V) : V :=
  Matrix.of fun i j => ∑ l, ∑ m, rectangle H i j l m * X l m

/-- The part of the rectangle sum from the inner coordinates of one source block. -/
@[expose]
def fibre (H : Square) (X : V) (a z c : Axis) : ℂ :=
  ∑ w : Axis, rectangle H (leftSite a z) (rightSite a z) (leftSite c w) (rightSite c w) *
    X (leftSite c w) (rightSite c w)

theorem regroup (H : Square) (X : V) (a z : Axis) :
    actOn H X (leftSite a z) (rightSite a z) = ∑ c, fibre H X a z c := by
  change (∑ l : Axis, ∑ m : Axis, rectangle H (leftSite a z) (rightSite a z) l m * X l m)
    = ∑ c, fibre H X a z c
  simp only [fibre,Fintype.sum_prod_type,leftSite,rightSite]
  refine Finset.sum_congr rfl fun _ _ => ?_
  exact Finset.sum_comm

/-- The output frequencies use the slope difference in the output fibre. -/
@[expose]
def outFreq (u : F) (a c : Axis) : Axis :=
  (u*(c.2-a.2),u*(port a.2 c.1-port a.2 a.1))

/-- The input frequencies use the slope difference in the source fibre. -/
@[expose]
def inFreq (u : F) (a c : Axis) : Axis :=
  (u*(c.2-a.2),u*(port c.2 c.1-port c.2 a.1))

/-- The mixed difference of the phase offsets at the four corners determined by a and c. -/
@[expose]
def cost (a c : Axis) : F :=
  (offset c.1 c.2 - offset a.1 c.2) - (offset c.1 a.2 - offset a.1 a.2)

/-- For u ≠ 0 the output block and frequency pair determine the source block. -/
@[expose]
def dest (u : F) (a p : Axis) : Axis :=
  (port a.2 (port a.2 a.1+u⁻¹*p.2),a.2+u⁻¹*p.1)

theorem dest_out (u : F) (hu : u ≠ 0) (a c : Axis) :
    dest u a (outFreq u a c) = c := by
  have step (x y : F) : x+u⁻¹*(u*(y-x))=y := by
    rw [← mul_assoc,inv_mul_cancel₀ hu,one_mul]
    ring
  simp only [dest,outFreq,step,port_involution]

theorem out_dest (u : F) (hu : u ≠ 0) (a p : Axis) :
    outFreq u a (dest u a p) = p := by
  have step (x y : F) : u*(x+u⁻¹*y-x)=y := by
    rw [show x+u⁻¹*y-x=u⁻¹*y by ring,← mul_assoc,mul_inv_cancel₀ hu,one_mul]
  simp only [dest,outFreq,port_involution,step]

/-- For a nonzero exponent multiplier the source blocks biject with the frequency pairs. -/
@[expose]
def frequency (u : F) (hu : u ≠ 0) (a : Axis) : Equiv.Perm Axis where
  toFun := outFreq u a
  invFun := dest u a
  left_inv := dest_out u hu a
  right_inv := out_dest u hu a

theorem signed_entry (b : Bool) (u : F) (a z c w : Axis) :
    rectangle (board b u) (leftSite a z) (rightSite a z)
      (leftSite c w) (rightSite c w) =
      tone (dot (outFreq u a c) z) * tone (-(u*tilt b*cost a c)) *
        tone (-(dot (inFreq u a c) w)) / 25 := by
  have ratio (x y t v : F) : tone x * tone y * conj (tone t * tone v) =
      tone (x+y-(t+v)) := by rw [tone_sub,tone_add,tone_add]
  let E := fun i j => u * digit b i j
  change tone (E (leftSite a z) (rightSite c w)) * tone (E (leftSite c w) (rightSite a z)) *
    conj (tone (E (leftSite a z) (rightSite a z)) * tone (E (leftSite c w) (rightSite c w))) /
    25 = _
  rw [ratio,← tone_add,← tone_add]
  apply congrArg (fun v : F => tone v / 25)
  simp only [E,digit,leftSite,rightSite,dot,outFreq,inFreq,cost]
  ring

theorem fibre_read (b : Bool) (u : F) (x : Modes) (a z c : Axis) :
    fibre (board b u) (unpack x) a z c =
      tone (dot (outFreq u a c) z) *
        (tone (-(u*tilt b*cost a c)) * x c (inFreq u a c)) := by
  let g := tone (dot (outFreq u a c) z) * tone (-(u*tilt b*cost a c))
  calc
    _ = g * analyse (wave (x c)) (inFreq u a c) := by
      unfold analyse
      rw [← mul_assoc,Finset.mul_sum,Finset.sum_mul]
      unfold fibre
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [signed_entry]
      change g * tone (-(dot (inFreq u a c) w)) / 25 * wave (x c) w =
        g * (tone (-(dot (inFreq u a c) w)) * wave (x c) w) * (25:ℂ)⁻¹
      rw [div_eq_mul_inv]
      ring
    _ = _ := by rw [analyse_wave]; unfold g; ring

/-- For u ≠ 0 the Fourier action pulls back the source mode and multiplies it by its rectangle
phase. -/
@[expose]
def packed (b : Bool) (u : F) (x : Modes) : Modes := fun a p =>
  let c := dest u a p
  tone (-(u*tilt b*cost a c)) * x c (inFreq u a c)

theorem all_input (b : Bool) (u : F) (hu : u ≠ 0) (x : Modes) :
    actOn (board b u) (unpack x) = unpack (packed b u x) := by
  apply Matrix.ext
  rintro ⟨s,z⟩ ⟨k,y⟩
  let a : Axis := (s,k)
  let t : Axis := (z,y)
  let f := fun p => tone (dot p t) * packed b u x a p
  change actOn (board b u) (unpack x) (leftSite a t) (rightSite a t) = ∑ p, f p
  rw [regroup,← Equiv.sum_comp (frequency u hu a) f]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [fibre_read]
  change _ = tone (dot (outFreq u a c) t) * packed b u x a (outFreq u a c)
  simp only [packed,dest_out u hu]

theorem packed_read (b : Bool) (u : F) (hu : u ≠ 0) (X : V) :
    pack (actOn (board b u) X) = packed b u (pack X) := by
  have h := all_input b u hu (pack X)
  rw [unpack_pack] at h
  rw [h,pack_unpack]

end LegendrePairs.Order25.FifthCensus.GapPair
end
