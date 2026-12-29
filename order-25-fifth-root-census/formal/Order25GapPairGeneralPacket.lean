module

public import Order25GapPairCoverage
public import Order25LinesConfig
import Order25LinesChartGram

public section

/- Arbitrary five directions; offsets are stored at the original (s,k). No
   common colour hypothesis. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.General

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open LegendrePairs.Order25.Lines (A tone tone_add tone_sub gram_bands chart_rows chart_cols)
open scoped ComplexConjugate

/-- The five permutations of the row labels, one on each fibre. -/
abbrev Rays := LegendrePairs.Order25.Lines.Orbit.Profile

/-- The exponent table of the block normal form with profile P and offset T. -/
@[expose]
def letter (P : Rays) (T : PhaseTable) : EMatrix :=
  A ⟨P,fun k s => T (s,k)⟩

theorem digit_at (P : Rays) (T : PhaseTable) (i j : Axis) :
    letter P T i j = i.2*j.1 + T (i.1,j.1) + j.2*P j.1 i.1 := rfl

/-- The complex matrix obtained by evaluating the block exponents at the primary root. -/
@[expose]
def H (P : Rays) (T : PhaseTable) : Square := entries phase (letter P T)

theorem sound (P : Rays) (T : PhaseTable) : Complete (letter P T) :=
  ⟨(gram_bands (letter P T)).mpr (chart_rows ⟨P,fun k s => T (s,k)⟩),
    (gram_bands (transposed (letter P T))).mpr (chart_cols ⟨P,fun k s => T (s,k)⟩)⟩

/-- The fibre increment and the difference of row labels in the initial permutation. -/
@[expose]
def startRay (P : Rays) (a c : Axis) : Axis :=
  (c.2-a.2,P a.2 c.1 - P a.2 a.1)

/-- The same fibre increment with the row difference measured in the final permutation. -/
@[expose]
def endRay (P : Rays) (a c : Axis) : Axis :=
  (c.2-a.2,P c.2 c.1 - P c.2 a.1)

/-- The mixed difference of T between the two diagonally opposite block labels. -/
@[expose]
def toll (T : PhaseTable) (a c : Axis) : F :=
  (T c - T (a.1,c.2)) - (T (c.1,a.2)-T a)

/-- Add the first frequency to the fibre and the second to the permuted row label. -/
def advance (P : Rays) (a p : Axis) : Axis :=
  ((P a.2).symm (P a.2 a.1 + p.2),a.2+p.1)

theorem next_start (P : Rays) (a c : Axis) : advance P a (startRay P a c) = c := by
  have cancel (x y : F) : x+(y-x)=y := by ring
  simp only [advance,startRay,cancel,Equiv.symm_apply_apply]

theorem start_next (P : Rays) (a p : Axis) : startRay P a (advance P a p) = p := by
  have cancel (x y : F) : x+y-x=y := by ring
  simp only [advance,startRay,Equiv.apply_symm_apply,cancel]

/-- For a fixed initial block the terminal block determines the frequency pair and conversely. -/
def freq (P : Rays) (a : Axis) : Equiv.Perm Axis where
  toFun := startRay P a
  invFun := advance P a
  left_inv := next_start P a
  right_inv := start_next P a

theorem charged (P : Rays) (T : PhaseTable) (a z c w : Axis) :
    rectangle (H P T) (leftSite a z) (rightSite a z) (leftSite c w) (rightSite c w) =
      tone (dot (startRay P a c) z) * tone (-(toll T a c)) *
        tone (-(dot (endRay P a c) w)) / 25 := by
  have ratio (x y t v : F) : tone x * tone y * conj (tone t * tone v) =
      tone (x+y-(t+v)) := by rw [tone_sub,tone_add,tone_add]
  let E := letter P T
  change tone (E (leftSite a z) (rightSite c w)) * tone (E (leftSite c w) (rightSite a z)) *
    conj (tone (E (leftSite a z) (rightSite a z)) * tone (E (leftSite c w) (rightSite c w))) /
    25 = _
  rw [ratio,← tone_add,← tone_add]
  apply congrArg (fun v : F => tone v / 25)
  simp only [E,digit_at,leftSite,rightSite,dot,startRay,endRay,toll]
  ring

theorem beam (P : Rays) (T : PhaseTable) (x : Modes) (a z c : Axis) :
    fibre (H P T) (unpack x) a z c =
      tone (dot (startRay P a c) z) * (tone (-(toll T a c)) * x c (endRay P a c)) := by
  let g := tone (dot (startRay P a c) z) * tone (-(toll T a c))
  calc
    _ = g * analyse (wave (x c)) (endRay P a c) := by
      unfold analyse
      rw [← mul_assoc,Finset.mul_sum,Finset.sum_mul]
      unfold fibre
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [charged]
      change g * tone (-(dot (endRay P a c) w)) / 25 * wave (x c) w =
        g * (tone (-(dot (endRay P a c) w)) * wave (x c) w) * (25:ℂ)⁻¹
      rw [div_eq_mul_inv]
      ring
    _ = _ := by rw [analyse_wave]; unfold g; ring

/-- The primary Berezin action pulls the terminal mode back with its rectangle phase. -/
def step (P : Rays) (T : PhaseTable) (x : Modes) : Modes := fun a p =>
  let c := advance P a p
  tone (-(toll T a c)) * x c (endRay P a c)

theorem step_on_ray (P : Rays) (T : PhaseTable) (x : Modes) (a c : Axis) :
    step P T x a (startRay P a c) =
      tone (-(toll T a c)) * x c (endRay P a c) := by
  simp only [step,next_start]

theorem ordered (P : Rays) (T : PhaseTable) (x : Modes) :
    actOn (H P T) (unpack x) = unpack (step P T x) := by
  apply Matrix.ext
  rintro ⟨s,z⟩ ⟨k,y⟩
  let a : Axis := (s,k)
  let t : Axis := (z,y)
  let f := fun p => tone (dot p t) * step P T x a p
  change actOn (H P T) (unpack x) (leftSite a t) (rightSite a t) = ∑ p, f p
  rw [regroup,← Equiv.sum_comp (freq P a) f]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [beam]
  change _ = tone (dot (startRay P a c) t) * step P T x a (startRay P a c)
  simp only [step,next_start]

/-- The mode at each initial block equals the weighted mode at the terminal block. -/
@[expose]
def Paths (P : Rays) (T : PhaseTable) (x : Modes) : Prop :=
  ∀ a c, x a (startRay P a c) = tone (-(toll T a c)) * x c (endRay P a c)

theorem steady (P : Rays) (T : PhaseTable) (x : Modes) :
    step P T x = x ↔ Paths P T x := by
  constructor
  · intro e a c
    have h := congrFun (congrFun e a) (startRay P a c)
    simp only [step,next_start] at h
    exact h.symm
  · intro h
    funext a p
    have e := h a (advance P a p)
    rw [start_next] at e
    exact e.symm

theorem actual (P : Rays) (T : PhaseTable) (X : V) :
    actOn (H P T) X = X ↔ Paths P T (pack X) := by
  have e := ordered P T (pack X)
  rw [unpack_pack] at e
  rw [← steady,e]
  constructor
  · intro h
    have k := congrArg pack h
    rw [pack_unpack] at k
    exact k
  · intro h
    rw [h,unpack_pack]

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.General
end
