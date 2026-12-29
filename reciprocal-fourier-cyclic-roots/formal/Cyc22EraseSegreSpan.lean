module

public import Cyc22EraseSegreLetters

public section

/- The interior is compared over commutative ℂ-algebras, not only points. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
open scoped BigOperators Classical

variable {q : ℂ}

/-- Grid exponent vectors with every exponent at most B. -/
abbrev Box (B : ℕ) := Index → Fin (B+1)
/-- Conversion of bounded exponents to natural exponents. -/
@[expose] def unpack {B : ℕ} (e : Box B) : Powers := fun z => (e z).val

/-- Linear combination map for the products in the bounded exponent box. -/
@[expose] def pool (q : ℂ) (B : ℕ) : (Box B → ℂ) →ₗ[ℂ] Critical q central where
  toFun f := ∑ e, algebraMap ℂ (Critical q central) (f e) * factorWord q (unpack e)
  map_add' f g := by
    simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' c f := by
    let E := algebraMap ℂ (Critical q central)
    change (∑ e : Box B, E (c * f e) * factorWord q (unpack e)) =
      c • (∑ e : Box B, E (f e) * factorWord q (unpack e))
    have scale (x : Critical q central) : c • x = E c * x := Algebra.smul_def c x
    rw [scale, Finset.mul_sum]
    simp only [E,map_mul,mul_assoc]

theorem in_pool {B : ℕ} {x : Critical q central} (hx : Degree q B x) :
    ∃ f : Box B → ℂ, pool q B f = x := by
  induction hx with
  | mono c e he =>
    have small (z : Index) : e z ≤ B := by
      apply le_trans _ he
      unfold weightSum
      exact Finset.single_le_sum (f := e) (fun i _ => Nat.zero_le (e i)) (Finset.mem_univ z)
    let k : Box B := fun z => ⟨e z,Nat.lt_succ_of_le (small z)⟩
    refine ⟨fun l => if l = k then c else 0,?_⟩
    let E := algebraMap ℂ (Critical q central)
    change (∑ l : Box B, E (if l = k then c else 0) * factorWord q (unpack l)) =
      E c * factorWord q e
    rw [Finset.sum_eq_single k]
    · rw [ite_eq_left rfl]; rfl
    · intro l _ ne
      rw [ite_eq_right ne,map_zero,zero_mul]
    · intro bad
      exact (bad (Finset.mem_univ _)).elim
  | add _ _ ha hb =>
    obtain ⟨f,hf⟩ := ha
    obtain ⟨g,hg⟩ := hb
    exact ⟨f+g,by rw [map_add,hf,hg]⟩

/-- Conditional on the original ordered transversality test, not on
    any finite support, generic rank, gross dimension or chart length. -/
theorem finite_critical (hq : IsPrimitiveRoot q 22) (rad : Transversality q)
    (k₀ : ↥(roster q)) : Module.Finite ℂ (Critical q central) := by
  let N : Powers := fun z => Classical.choose (drop_slot hq rad k₀ z)
  have drop (z : Index) : Degree q (N z) (Z q z ^ (N z+1)) :=
    Classical.choose_spec (drop_slot hq rad k₀ z)
  apply Module.Finite.of_surjective (pool q (weightSum N))
  intro x
  obtain ⟨n,h⟩ := all_letters hq x
  exact in_pool (bounded N drop n h)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
end
