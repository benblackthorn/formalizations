module

public import Order25LinesBothIndex
public import Order25UnionTranspose

/-! Describe transposition on ordinary classes and characterize its fixed points. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit.Compare

open LegendrePairs.QuinticTranslation.LabelGuard (Table)
open LegendrePairs.QuinticTranslation.LabelGuard.TransposeJoin (T)
open LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale
open scoped Classical ComplexConjugate

open Order25.RowIncidence.Physical (both_tag butson_flip ordinary_flip)

/-- Transpose the complex matrix, exchanging its two projective kernels. -/
noncomputable abbrev rot := _root_.Order25.RowIncidence.Physical.flip

/-- Regard the transpose as a row-translation matrix when the original has a column translation. -/
@[expose]
noncomputable def opposite (H : Deck) (h : RowArm (rot H.val)) : Deck :=
  ⟨rot H.val,butson_flip H.property.1,h⟩

/-- A row class with a column translation belongs to the two-sided translation family. -/
noncomputable def pair (H : Deck) (h : RowArm (rot H.val)) : TwoArm :=
  ⟨tag H,(both_tag H).mpr h⟩

/-- Turn a physical representative, not a chart or class-number table. -/
theorem turn_exists (x : TwoArm) :
    ∃ y : TwoArm, ∀ (H : Deck), tag H = x.val →
      ∀ h : RowArm (rot H.val), y.val = tag (opposite H h) := by
  obtain ⟨G,e,g⟩ := x.property
  refine ⟨pair (opposite G g) G.property.2,?_⟩
  intro H f h
  apply (tag_eq (opposite G g) (opposite H h)).mpr
  exact ordinary_flip ((tag_eq G H).mp (e.trans f.symm))

/-- The ordinary class of a transpose within the two-sided translation family. -/
noncomputable def turn (x : TwoArm) : TwoArm := Classical.choose (turn_exists x)

theorem turn_read (x : TwoArm) (H : Deck) (e : tag H = x.val)
    (h : RowArm (rot H.val)) : (turn x).val = tag (opposite H h) :=
  Classical.choose_spec (turn_exists x) H e h

theorem turn_pair (H : Deck) (h : RowArm (rot H.val)) :
    turn (pair H h) = pair (opposite H h) H.property.2 :=
  Subtype.ext (turn_read (pair H h) H rfl h)

theorem turn_twice (x : TwoArm) : turn (turn x) = x := by
  obtain ⟨H,e,h⟩ := x.property
  change RowArm (rot H.val) at h
  have a : pair H h = x := Subtype.ext e
  rw [← a,turn_pair]
  exact turn_pair (opposite H h) H.property.2

/-- For any exponent table representing x, its transpose represents turn x. -/
theorem original_turn (x : TwoArm) (A : Table) (e : restore x.val = Affine.tag A) :
    restore (turn x).val = Affine.tag (T A) := by
  obtain ⟨H,t,h⟩ := x.property
  have q : Affine.tag (digits H) = Affine.tag A :=
    (congrArg restore t).trans e
  have s : table (T (digits H)) = (opposite H h).val :=
    congrArg rot (read_back H)
  rw [turn_read x H t h,restore_read _ _ s]
  exact (ordinary_table (T (digits H)) (T A)).mp
    (ordinary_flip ((ordinary_table (digits H) A).mpr q))

theorem original_fixed_iff (x : TwoArm) :
    turn x = x ↔ Affine.FixedByT (twoEquiv x).val := by
  obtain ⟨H,t,h⟩ := x.property
  have e : restore x.val = Affine.tag (digits H) := (congrArg restore t).symm
  rw [two_read,e,Affine.fixed_at,← Affine.tag_eq,← original_turn x _ e,← e]
  exact ⟨fun h => congrArg (fun z : TwoArm => restore z.val) h,
    fun k => Subtype.ext (restore_injective k)⟩

end LegendrePairs.Order25.Lines.Orbit.Compare
