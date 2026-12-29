module

public import Order25GapPairDomain
import Order25LinesEntries

public section

/- The displayed ordinary equivalence has the specified witness as its target. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected

open LegendrePairs.Order25.Lines (tone tone_add tone_unit)

export LegendrePairs.Order25.FifthCensus.GapData (Params shifted)

/-- The shift of row positions that carries the centered triple (4,2,2) to the witness. -/
def h (s : F) : F := 4*((s-1)^2+(s-1)^3)
/-- The corresponding shift of inner column positions for the triple (4,2,2). -/
def j (k : F) : F := 1+2*(k-4)^2+2*(k-4)^3

/-- Translate the second coordinate by a function of the first, preserving every fibre. -/
@[expose]
def slide (f : F → F) : Equiv.Perm Axis where
  toFun i := (i.1,i.2+f i.1)
  invFun i := (i.1,i.2-f i.1)
  left_inv i := by change (i.1,i.2+f i.1-f i.1)=i; simp
  right_inv i := by change (i.1,i.2-f i.1+f i.1)=i; simp

/-- The additive row phase left after the two position shifts for the witness. -/
def rowGain (s : F) : F := 4*(s-1)^3-4*h s
/-- The additive column phase cancels the inner column shift in the witness identity. -/
def colGain (k : F) : F := -j k

theorem base_keys : ∀ s k : F,
    witness (s,0) (k,0) =
      shifted (4,2,2) (s,h s) (k,j k) + rowGain s + colGain k := by decide

theorem ordered_move (a b : Axis) :
    witness a b =
      shifted (4,2,2) (slide h a) (slide j b) + rowGain a.1 + colGain b.1 := by
  rcases a with ⟨s,z⟩
  rcases b with ⟨k,y⟩
  have l : witness (s,z) (k,y) =
      witness (s,0) (k,0) + z*k + specialLabel s k*y := by
    simp only [witness,chart]
    ring
  have r : shifted (4,2,2) (slide h (s,z)) (slide j (k,y)) =
      shifted (4,2,2) (s,h s) (k,j k) + z*k + specialLabel s k*y := by
    change shifted (4,2,2) (s,z+h s) (k,y+j k) = _
    simp only [shifted,chart]
    ring
  rw [l,r,base_keys]
  ring

theorem witness_shift :
    ((4,2,2) : Params) ≠ (0,0,0) ∧
    LegendrePairs.Order25.FifthCensus.ordinary
      (entries phase (shifted (4,2,2))) (entries phase witness) := by
  refine ⟨by decide,slide h,slide j,fun a => tone (rowGain a.1),fun b => tone (colGain b.1),
    fun _ => tone_unit _,fun _ => tone_unit _,?_⟩
  intro a b
  change tone (witness a b) = tone (shifted (4,2,2) (slide h a) (slide j b)) *
    tone (rowGain a.1) * tone (colGain b.1)
  rw [ordered_move,tone_add,tone_add]

/-- Give the first alternative with the witness first. -/
theorem in_shift_order :
    LegendrePairs.Order25.FifthCensus.ordinary
      (entries phase witness) (entries phase (shifted (4,2,2))) := by
  refine ⟨(slide h).symm,(slide j).symm,
    fun a => tone (-(rowGain a.1)),fun b => tone (-(colGain b.1)),
    fun _ => tone_unit _,fun _ => tone_unit _,?_⟩
  intro a b
  have e := ordered_move ((slide h).symm a) ((slide j).symm b)
  rw [(slide h).apply_symm_apply,(slide j).apply_symm_apply] at e
  change witness ((slide h).symm a) ((slide j).symm b) =
    shifted (4,2,2) a b + rowGain a.1 + colGain b.1 at e
  change tone (shifted (4,2,2) a b) =
    tone (witness ((slide h).symm a) ((slide j).symm b)) *
      tone (-(rowGain a.1)) * tone (-(colGain b.1))
  rw [e,← tone_add,← tone_add]
  exact congrArg tone (by ring)

end LegendrePairs.Order25.FifthCensus.GapPair.Projected
end
