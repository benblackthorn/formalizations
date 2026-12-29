module

public import Cyc22RadialExact
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

open scoped BigOperators

/- A bilinear, not Hermitian, identity. The Fourier coefficient is
   symmetric in its two positive-exponent labels. -/
namespace Cyc22.LengthInterface.Boundary.Flux

private theorem exchange_sum (q : ℂ) (u a : Vec) :
    (∑ j : G, u j * wave q a j) = ∑ i : G, wave q u i * a i := by
  simp only [wave,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  have e : coeff q j i = coeff q i j := by simp only [coeff,mul_comm]
  rw [e]
  ring

private theorem restrict {S : Finset G} {f : Vec} (hf : ExactSupport f S) (g : Vec) :
    (∑ i : G, f i * g i) = ∑ i ∈ S, f i * g i := by
  symm
  refine Finset.sum_subset (Finset.subset_univ S) ?_
  intro i _ hi
  have z : f i = 0 := by
    by_contra hn
    exact hi ((hf i).mp hn)
  rw [z,zero_mul]

variable {q : ℂ} {A V : Finset G} {h w a : Vec}

theorem balance (hq : IsPrimitiveRoot q 22) (live : Live q A V)
    (s : Lines q A V h w) (ha : ∀ i ∈ A, h i * a i = 1) :
    (∑ j ∈ freqZeros V, weightLine q h j * wave q a j) =
      ∑ _j ∈ freqZeros V, (-1 : ℂ) := by
  have moved : Live q (freqZeros V) Aᶜ := (turn_iff hq (A,V)).mp live
  have t := moving_lines hq s
  calc
    _ = ∑ j : G, weightLine q h j * wave q a j := (restrict t.1 (wave q a)).symm
    _ = ∑ i : G, wave q (weightLine q h) i * a i := exchange_sum q _ _
    _ = ∑ i : G, h i * (-a i) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [read_weight hq,neg_mul,mul_neg]
    _ = ∑ i ∈ A, h i * (-a i) := restrict s.1 _
    _ = ∑ _i ∈ A, (-1 : ℂ) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [mul_neg,ha i hi]
    _ = _ := by rw [Finset.sum_const,Finset.sum_const,live.1,moved.1]

theorem recover (hq : IsPrimitiveRoot q 22) (live : Live q A V)
    (s : Lines q A V h w) {j : G} (hj : j ∈ freqZeros V)
    (ha : ∀ i ∈ A, h i * a i = 1)
    (rest : ∀ k ∈ (freqZeros V).erase j, weightLine q h k * wave q a k = -1) :
    Direction q A V h a := by
  let f := fun k => weightLine q h k * wave q a k
  have total : (∑ k ∈ freqZeros V, f k) = ∑ _k ∈ freqZeros V, (-1 : ℂ) :=
    balance hq live s ha
  rw [← Finset.sum_erase_add _ f hj,
    ← Finset.sum_erase_add _ (fun _ => (-1 : ℂ)) hj] at total
  have er : (∑ k ∈ (freqZeros V).erase j, f k) =
      ∑ _k ∈ (freqZeros V).erase j, (-1 : ℂ) := Finset.sum_congr rfl rest
  rw [er] at total
  refine ⟨ha,?_⟩
  intro k hk
  by_cases hkj : k = j
  · subst k
    exact add_left_cancel total
  exact rest k (Finset.mem_erase.mpr ⟨hkj,hk⟩)

end Cyc22.LengthInterface.Boundary.Flux
