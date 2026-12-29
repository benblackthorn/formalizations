module

public import BHT1TensorStatement
public import BHP3LiteralSeed
import BHT1TensorSolution
import BHT4JointDimension
import BHC5CompactSeed
import BHP3LevelActual
import BHT1LiteralGram
import BHT4EmbeddedPatch

public section

noncomputable section
namespace BHT1Seed
open BHT1TensorStatement BHP3Rect
open BHP3Rect.Numbered (printed fifthRoot printed_primitive)
open Butson.SheetMeasure
open scoped Matrix.Norms.Operator Topology


open BHT4Block.Physical (germs mem_germs carrier axes Full Space Jet view gen)
open BHT4Block.Physical (G C)
open BHP3Rect.Gauss (Axis)

private abbrev H := printed fifthRoot
private abbrev jointSeed := G fifthRoot printed_primitive
private abbrev cyclicSeed := C fifthRoot printed_primitive
private abbrev letter := gen fifthRoot printed_primitive

private theorem action (u : (ZMod 5)ˣ) :
    direction H u = (letter u).val := by
  have a : Cyclo.twist H u = seedInput (SeedLetters.powered
      (Integral.powers fifthRoot printed_primitive.pow_eq_one) (u : F)) := by
    apply Matrix.ext
    intro i j
    change (fifthRoot ^ (Transport.cell i j).val) ^ (u : F).val =
      fifthRoot ^ ((u : F) * Transport.cell i j).val
    rw [← pow_mul, mul_comm]
    rw [show ((u : F) * Transport.cell i j).val =
      ((u : F).val * (Transport.cell i j).val) % 5 from
      ZMod.val_mul _ _]
    exact (pow_mod_orderOf _ _).symm.trans (by rw [← printed_primitive.eq_orderOf])
  have b : direction H u = rectangle (Cyclo.twist H u) := by
    unfold direction rectangle Cyclo.twist
    rfl
  rw [b, a, ← SeedLetters.physical]
  apply Matrix.ext
  intro i j
  rw [show letter u = gen fifthRoot printed_primitive u from rfl, BHT4Block.Physical.gen_val]
  rfl

private theorem same : joint 5 H = jointSeed := by
  have e : generators 5 H = Set.range letter := by
    ext x
    constructor
    · rintro ⟨u, h⟩
      exact ⟨u, Subtype.ext ((action u).symm.trans h.symm)⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u, (action u).symm⟩
  rw [joint, e]
  rfl

private theorem as_full :
    Set.range (fun x : cyclic 5 H jointSeed => x.val.val.val) = carrier cyclicSeed := by
  have h : IsClosed (jointSeed : Set Full) :=
    (Subgroup.closure (Set.range letter)).isClosed_topologicalClosure
  let f : jointSeed →* Full := jointSeed.subtype
  have e : f '' (firstSet 5 H jointSeed) = {letter 1} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact Subtype.ext ((show y.val.val = direction H (1 : (ZMod 5)ˣ) from hy).trans (action 1))
    · rintro (rfl : x = letter 1)
      have mem : letter 1 ∈ jointSeed :=
        (Subgroup.closure _).le_topologicalClosure (Subgroup.subset_closure (Set.mem_range_self _))
      exact ⟨⟨_, mem⟩, (action 1).symm, rfl⟩
  have img : f '' ((cyclic 5 H jointSeed) : Set jointSeed) = (cyclicSeed : Set Full) := by
    change f '' closure (↑(Subgroup.closure (firstSet 5 H jointSeed)) : Set jointSeed) = _
    have closed : Topology.IsClosedEmbedding (⇑f) := h.isClosedEmbedding_subtypeVal
    rw [← closed.closure_image_eq, ← Subgroup.coe_map,
      MonoidHom.map_closure, e]
    rfl
  rw [carrier, ← img, Set.image_image]
  ext z
  exact ⟨fun ⟨x,hx⟩ => ⟨x.val, x.property, hx⟩,fun ⟨x,hx,w⟩ => ⟨⟨x,hx⟩,w⟩⟩


private theorem dim (K : Subgroup Full) (h : BHT4Block.Physical.axes K = germs K) :
    dimension (carrier K) = Module.finrank ℝ (axes K) := by
  let : FiniteDimensional ℝ Space := FiniteDimensional.trans ℝ ℂ Space
  let L : Space ≃ₗ[ℝ] BHT4Block.Physical.Entries :=
    { toFun := BHT4Block.Physical.flat
      invFun := Matrix.of
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let e := L.toContinuousLinearEquiv
  have v : velocities (carrier K) = ↑(germs K) := by
    ext X
    rw [SetLike.mem_coe, mem_germs]
    constructor
    · rintro ⟨f, h0, localmem, d⟩
      exact ⟨f, h0, localmem, e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 d⟩
    · rintro ⟨f, h0, localmem, d⟩
      have a : HasDerivAt (fun t => e (f t)) (e X) 0 := d
      exact ⟨f, h0, localmem, e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 a⟩
  unfold dimension
  rw [v, Submodule.span_eq, h]

private theorem gram :
    H * H.conjTranspose = (Fintype.card Axis : ℂ) • (1 : Matrix Axis Axis ℂ) := by
  have h := (Level.seed_result fifthRoot printed_primitive).1.2.1
  rw [Numbered.read_seed] at h
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [Matrix.conjTranspose_apply, Complex.star_def]
  rw [h]
  split <;> simp

/-- The order-ten example meets both inner hypotheses. The paired and ordinary
sharp estimates apply simultaneously to the two actions on its literal entries. -/
theorem sharp_ten :
    let M := printed fifthRoot
    let J := joint 5 M
    let D := cyclic 5 M J
    let c := dimension (Set.range fun x : D => x.val.val.val)
    let g := dimension (Set.range fun x : J => x.val.val)
    c < g ∧ (Set.range fun x : J => x.val.val.det).Finite ∧
      (∃ b : ℝ, 0 < b ∧ ∀ a, Sharp (pair M) a c g b) ∧
      (∃ b : ℝ, 0 < b ∧ ∀ a, Sharp M a c g b) := by
  have power := (Level.seed_result fifthRoot printed_primitive).1.2.2
  rw [Numbered.read_seed] at power
  have n : 2 ≤ Fintype.card Axis := by decide
  have paired := Solution.printed_claim Axis 5 H (by decide) n power gram
  have ordinary := Solution.answer Axis 5 H (by decide) n power gram
  change atGroup 5 H (joint 5 H) at ordinary
  dsimp only
  rw [show joint 5 (printed fifthRoot) = jointSeed from same]
  rw [same] at paired ordinary
  have finite : (Set.range fun x : jointSeed => x.val.val.det).Finite := by
    refine (Set.finite_singleton (-1 : ℂ)).insert 1 |>.subset ?_
    rintro _ ⟨x,rfl⟩
    exact (LocalVolume.Hilbert.regular_G fifthRoot printed_primitive x.val x.property).2.2
  have lt : dimension (Set.range fun x : cyclic 5 H jointSeed => x.val.val.val) <
      dimension (Set.range fun x : jointSeed => x.val.val) := by
    have r : (Set.range fun x : jointSeed => x.val.val) = carrier jointSeed := by
      ext y
      exact ⟨fun ⟨x,e⟩ => ⟨x.val, x.property, e⟩, fun ⟨x,hx,e⟩ => ⟨⟨x,hx⟩, e⟩⟩
    obtain ⟨eg,ec⟩ := BHT4Block.Physical.physical_axes fifthRoot printed_primitive
    obtain ⟨c,g⟩ := BHT4Block.Physical.physical_dimensions fifthRoot printed_primitive
    rw [as_full, r, dim _ ec, dim _ eg, c]
    exact lt_of_lt_of_le (by decide : 4 < 6) g
  exact ⟨lt, finite, paired.1.2 lt, (ordinary.2 finite).2 lt⟩

end BHT1Seed
end
