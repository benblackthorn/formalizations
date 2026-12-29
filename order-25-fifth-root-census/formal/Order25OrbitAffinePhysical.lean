module

public import Order25OrbitAffineClasses
import Order25OrbitActorTransport
import Order25OrbitAffineReverse
import Order25OrbitAffineIncidence

public section

/- Original ordinary classes of all 25×25 exponent tables. The only
   support restriction below is REPRESENTABILITY in the mixed chart,
   not a prechosen sample or a second equivalence on the chart. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
open TransposeJoin

/-- Monomial equivalence on exponent tables by site permutations and additive phases. -/
def originalRel : Setoid Table where
  r := Ordinary
  iseqv := ordinary_equivalence

/-- All exponent tables modulo the ordinary monomial operations. -/
abbrev OriginalClasses := Quotient originalRel
/-- The ordinary monomial class represented by a given exponent table. -/
def tag (A : Table) : OriginalClasses := Quotient.mk originalRel A

theorem tag_eq (A B : Table) : tag A=tag B ↔ Ordinary A B :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

/-- The class has a representative from the nine-coefficient constant profile. -/
@[expose]
def Covered (q : OriginalClasses) : Prop := ∃ b : Grid, tag (array b)=q
/-- Some exponent table representing the class is ordinarily equivalent to its transpose. -/
@[expose]
def FixedByT (q : OriginalClasses) : Prop :=
  ∃ A : Table, tag A=q ∧ Ordinary (T A) A

theorem covered_at (A : Table) : Covered (tag A) ↔ ∃ b : Grid, Ordinary (array b) A := by
  simp only [Covered,tag_eq]

/-- Independence of the choice of representative, on all original
    classes and not just those represented by a grid. -/
theorem fixed_at (A : Table) : FixedByT (tag A) ↔ Ordinary (T A) A := by
  constructor
  · rintro ⟨B,e,u⟩
    have v := (tag_eq B A).mp e
    exact TransposeJoin.append (exchange (undo v)) (TransposeJoin.append u v)
  · exact fun h => ⟨A,rfl,h⟩

theorem grid_tag (b c : Grid) :
    tag (array b) = tag (array c) ↔ cl b = cl c :=
  (tag_eq _ _).trans (ordinary_iff b c)

theorem stable_at (b : Grid) :
    FixedByT (tag (array b)) ↔ turnClass (cl b)=cl b := by
  rw [fixed_at,transposed,ordinary_iff,turn_cl]

/-- Including arbitrary permutations and gauges, a word using transpose
    reaches one of the two displayed classes, possibly coincident. -/
theorem word_at (b c : Grid) :
    TransposeJoin.Word (array b) (array c) ↔ cl b=cl c ∨ turnClass (cl b)=cl c := by
  rw [TransposeJoin.normal,transposed,ordinary_iff,ordinary_iff,turn_cl]

theorem separates (b : Grid) : Function.Injective (fun i => cls (array b i)) := by
  intro i j h
  have e (k : Site) : array b i k = array b j k := by
    have d := (class_at (array b i) (array b j) origin).mp h k
    simpa [origin,array,zero_k] using d
  have fst : i.1=j.1 := by simpa [array,zero_k] using e (0,1)
  refine Prod.ext fst ?_
  simpa [array,fst] using e (1,0)

theorem grid_live (b : Grid) : HasTranslation (array b) := by
  apply (intrinsic origin origin (separates b)).mp
  exact congrArg Prod.fst (both b origin origin).1

theorem live_of_covered (A : Table) (represents : Covered (tag A)) :
    HasTranslation A ∧ HasColumn A := by
  obtain ⟨b,h⟩ := (covered_at A).mp represents
  have opp := exchange h
  rw [transposed] at opp
  exact ⟨(ordinary_translation h (separates b)).mp (grid_live b),
    (ordinary_translation opp (separates (tr b))).mp (grid_live (tr b))⟩

/-- This direction is independent of the grid chart. Physical Gram
    supplies sep; having both arms does not itself supply Covered. -/
theorem fixed_arms (A : Table) (sep : Function.Injective (fun i => cls (A i)))
    (fixed : FixedByT (tag A)) (one : HasTranslation A ∨ HasColumn A) :
    HasTranslation A ∧ HasColumn A := by
  have e : HasTranslation A ↔ HasColumn A :=
    ordinary_translation (undo ((fixed_at A).mp fixed)) sep
  rcases one with h|h
  · exact ⟨h,e.mp h⟩
  · exact ⟨e.mpr h,h⟩

/-- Ordinary exponent classes represented by the constant-profile coefficient grids. -/
abbrev Physical := {q : OriginalClasses // Covered q}
/-- Transpose-stable ordinary classes among those represented by the coefficient grids. -/
abbrev PhysicalFixed := {q : OriginalClasses // Covered q ∧ FixedByT q}

/-- Choose a coefficient grid whose exponent table represents the given class. -/
noncomputable def gridOf (q : Physical) : Grid := Classical.choose q.property

theorem gridOf_tag (q : Physical) : tag (array (gridOf q)) = q.val :=
  Classical.choose_spec q.property

/-- Evaluate a representative grid and take the ordinary class of its exponent table. -/
noncomputable def forward (q : Classes) : Physical :=
  ⟨tag (array (rep q)),rep q,rfl⟩

/-- Choose a representing grid and pass to its affine orbit. -/
noncomputable def backward (q : Physical) : Classes := cl (gridOf q)

theorem back_forward (q : Classes) : backward (forward q) = q :=
  ((grid_tag (gridOf (forward q)) (rep q)).mp (gridOf_tag (forward q))).trans (rep_cl q)

theorem forward_back (q : Physical) : forward (backward q) = q := by
  apply Subtype.ext
  exact ((grid_tag (rep (backward q)) (gridOf q)).mpr
    (rep_cl (backward q))).trans (gridOf_tag q)

/-- Affine grid orbits parametrize the ordinary classes represented by the grids. -/
noncomputable def chartClasses : Classes ≃ Physical :=
  ⟨forward,backward,back_forward,forward_back⟩

theorem forward_fixed (q : Classes) : FixedByT (forward q).val ↔ turnClass q=q := by
  change FixedByT (tag (array (rep q))) ↔ turnClass q=q
  rw [stable_at,rep_cl]

/-- Retain the grid representation and forget the transpose condition. -/
def forget (q : PhysicalFixed) : Physical := ⟨q.val,q.property.1⟩

/-- Transpose-stable affine orbits correspond to transpose-stable classes of represented tables. -/
noncomputable def realization : StableClasses ≃ PhysicalFixed where
  toFun q := ⟨(forward q.val).val,(forward q.val).property,
    (forward_fixed q.val).mpr q.property⟩
  invFun q := ⟨backward (forget q),(forward_fixed (backward (forget q))).mp (by
    rw [forward_back]; exact q.property.2)⟩
  left_inv q := Subtype.ext (back_forward q.val)
  right_inv q := by
    have hv := congrArg Subtype.val (forward_back (forget q))
    exact Subtype.ext hv

/-- Enumerate the represented transpose-stable classes via their affine orbits. -/
@[instance_reducible] noncomputable def physicalTable : Fintype PhysicalFixed := by
  letI : Fintype StableClasses := stableTable
  exact Fintype.ofEquiv StableClasses realization

/-- Only ordinary classes represented by a grid, fixed by genuine
    transpose. No claim of native coverage of arbitrary BH tables. -/
theorem physical_count : @Fintype.card PhysicalFixed physicalTable = 820 := by
  let : Fintype StableClasses := stableTable
  let : Fintype PhysicalFixed := physicalTable
  exact (Fintype.card_congr realization.symm).trans fixed_classes

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
