module

public import BHT4TowerProfiles
public import BHT4TowerBalance
public import BHP3SquareFixed
public import BHC5WordFixed
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Instances.Matrix

public section

/- Pull an array through zip, with the very same unit u on every copy.
   Both fixed subspaces below are transported by linear equivalence. -/
namespace BHT4Block.Tower

open BHP3Rect (F Site)
open BHP3Rect.Paired (phase)
open BHP3Rect.Square (operator action original_eq)
open BHP3Rect.Full (original still stillAll still_iff stillAll_iff)
open BHT4Block.Physical
open Butson.SheetMeasure.Moments (fixed tensor letters_iff)

/-- Convert a function of two words into a function of words of sites. -/
noncomputable def pack (r : ℕ) :
    (Word r × Word r → ℂ) ≃ₗ[ℂ] ((Fin r → Site) → ℂ) where
  toFun v t := v ((zip r).symm t)
  invFun w a := w (zip r a)
  left_inv v := by funext a; exact congrArg v ((zip r).symm_apply_apply a)
  right_inv w := by funext t; exact congrArg w ((zip r).apply_symm_apply t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pack_zip (r : ℕ) (v : Word r × Word r → ℂ) (a : Word r × Word r) :
    pack r v (zip r a) = v a :=
  congrArg v ((zip r).symm_apply_apply a)

theorem phase_continuous (i j : Site) : Continuous fun x : Full => phaseRep x i j := by
  have h : Continuous (fun x : Full => view x) := continuous_subtypeVal
  exact h.matrix_elem i j

/-- Fixed vectors for the diagonal tensor action of the given subgroup. -/
@[expose] noncomputable def represented (H : Subgroup Full) (r : ℕ) :=
  fixed ((tensor r).comp (phaseRep.comp H.subtype))

variable (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) (r : ℕ)

theorem word_operator (u : Fˣ) (a b : Word r × Word r) :
    operator (phase ζ hζ) (exponent r) (u : F) a b =
      tensor r (phaseRep (gen ζ hζ u)) (zip r a) (zip r b) := by
  have read : phaseRep (gen ζ hζ u) = original ζ hζ (u : F) := by
    apply Matrix.ext
    intro i j
    exact gen_val ζ hζ u i j
  rw [operator_product, read]
  change _ = ∏ k, original ζ hζ (u : F) (zip r a k) (zip r b k)
  simp only [original_eq]

theorem intertwines (u : Fˣ) (v : Word r × Word r → ℂ) :
    pack r (action (phase ζ hζ) (exponent r) (u : F) v) =
      (tensor r (phaseRep (gen ζ hζ u))).mulVec (pack r v) := by
  funext t
  obtain ⟨a,rfl⟩ := (zip r).surjective t
  rw [pack_zip, action, Matrix.toLin'_apply', Matrix.mulVecLin_apply]
  let f : (Fin r → Site) → ℂ := fun b =>
    tensor r (phaseRep (gen ζ hζ u)) (zip r a) b * pack r v b
  change (∑ b, operator (phase ζ hζ) (exponent r) (u : F) a b * v b) = ∑ b, f b
  rw [← (zip r).sum_comp f]
  apply Finset.sum_congr rfl
  intro b _
  unfold f
  rw [word_operator, pack_zip]

theorem letter_iff (u : Fˣ) (v : Word r × Word r → ℂ) :
    action (phase ζ hζ) (exponent r) (u : F) v = v ↔
      (tensor r (phaseRep (gen ζ hζ u))).mulVec (pack r v) = pack r v := by
  rw [← intertwines]
  exact ⟨congrArg (pack r),fun h => (pack r).injective h⟩

theorem cyclic_iff (v : Word r × Word r → ℂ) :
    v ∈ still (action (phase ζ hζ) (exponent r) 1) ↔
      pack r v ∈ represented (C ζ hζ) r := by
  rw [still_iff]
  have test := letters_iff phaseRep phase_continuous {gen ζ hζ 1} r (pack r v)
  constructor
  · intro h
    refine test.mpr ?_
    intro g hg
    have e : g = gen ζ hζ 1 := Set.mem_singleton_iff.mp hg
    rw [e]
    exact (letter_iff ζ hζ r 1 v).mp h
  · intro h
    exact (letter_iff ζ hζ r 1 v).mpr (test.mp h _ (Set.mem_singleton _))

theorem joint_iff (v : Word r × Word r → ℂ) :
    v ∈ stillAll (action (phase ζ hζ) (exponent r)) ↔
      pack r v ∈ represented (G ζ hζ) r := by
  rw [stillAll_iff]
  have test := letters_iff phaseRep phase_continuous (Set.range (gen ζ hζ)) r (pack r v)
  constructor
  · intro h
    refine test.mpr ?_
    rintro _ ⟨u,rfl⟩
    have : Nontrivial F := ⟨0, 1, by decide⟩
    exact (letter_iff ζ hζ r u v).mp (h u u.ne_zero)
  · intro h u hu
    have inv : ∀ a : F, a ≠ 0 → ∃ b, a * b = 1 := by decide
    obtain ⟨b,hb⟩ := inv u hu
    let w : Fˣ := ⟨u,b,hb,(mul_comm b u).trans hb⟩
    exact (letter_iff ζ hζ r w v).mpr (test.mp h _ ⟨w,rfl⟩)

/-- Restrict the word reindexing to the two matching subspaces. -/
noncomputable def transfer
    (U : Submodule ℂ (Word r × Word r → ℂ))
    (V : Submodule ℂ ((Fin r → Site) → ℂ))
    (match_mem : ∀ x, x ∈ U ↔ pack r x ∈ V) : U ≃ₗ[ℂ] V where
  toFun x := ⟨pack r x.val,(match_mem x.val).mp x.property⟩
  invFun y := ⟨(pack r).symm y.val, (match_mem ((pack r).symm y.val)).mpr (by
    rw [(pack r).apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext ((pack r).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((pack r).apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add (pack r) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (pack r) c x.val)

end BHT4Block.Tower
