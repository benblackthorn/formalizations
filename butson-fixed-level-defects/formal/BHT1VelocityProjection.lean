module

public import BHT1VelocityIndex
import BHT1UniformCurveRates
import BHT1ActualIndex

public section

/- Solution-side projection. No application of tensor_index_law, and no
   extra measure, dimension, anchor, or asymptotic data. -/
namespace Butson.TensorScale.Literal

theorem velocity_index_from_rates : VelocityIndexLaw := by
  unfold VelocityIndexLaw
  intro J fJ dJ k H hk hn ht gram
  let : Nonempty J := Fintype.card_pos_iff.mp (lt_of_lt_of_le (Nat.zero_lt_succ 1) hn)
  let : NeZero k := ⟨hk.ne'⟩
  let hz := Complex.isPrimitiveRoot_exp k hk.ne'
  let h := balance_of_bh H hk hn ht gram
  let A := action H hz ht h
  let C := cyclic H hz ht h
  let c := Curve.dimension (Set.range (A.comp C.subtype))
  let g := Curve.dimension (Set.range A)
  have pi : ∀ a : (∀ r : ℕ, Fin r → J × J), Indexed C (pair H) a :=
    fun a => paired_bh H hz ht h hn a
  have rates := uniform_curve_rates H hz ht h hn
  dsimp only at rates ⊢
  obtain ⟨b, hb, hp, ho⟩ := rates
  constructor
  · exact ⟨pi, fun _ => ⟨b, hb, hp⟩⟩
  · intro hdet
    have hd := ho hdet
    refine ⟨?_, fun _ => ⟨(2 : ℝ)^delta c g * b, mul_pos (by positivity) hb, hd⟩⟩
    intro d
    let a : ∀ r : ℕ, Fin r → J × J := fun r i => (d r i, d r i)
    exact ordinary_index H hz ht h hn a d hb (hp a) (hd d) (pi a)

end Butson.TensorScale.Literal
