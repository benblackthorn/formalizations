module

public import RFT21DeletionTransferInterface
public import RFT21NegativeEnergyInterface
public import RFT21DeletionStageCarrier

public section

/- A single elementary descent works for both labelled factors.
   The complementary zero-charge set can never be heavy because it
   contains o. The one remaining exception is handled without division. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion
open Exponents
open scoped BigOperators Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A R : Type*} [CommRing A] [CommRing R]
variable [Algebra ℂ A] [Algebra ℂ R] [Algebra A R] [IsScalarTower ℂ A R]

variable {o e : ι} {w : ι → A}

theorem reduce (x d : ι → R) (unit : Usable o e w)
    (rows : ∀ i, x i * d i = algebraMap A R (w i))
    (ann : ∀ P : R →ₗ[ℂ] R, (∑ i, P (x i) * d i) = 0)
    (rel : relation e x) (origin : ∃ a : A, x o = algebraMap A R a)
    (W : Submodule A R)
    (base : ∀ b : ι → ℕ, (∀ i, b i ≤ Fintype.card ι) → letters x b ∈ W)
    (a : ι → ℕ) : letters x a ∈ W := by
  have go : ∀ n : ℕ, ∀ b : ι → ℕ, potential b < n → letters x b ∈ W := by
    intro n
    induction n with
    | zero =>
      intro b hb
      exact (Nat.not_lt_zero _ hb).elim
    | succ n ih =>
      intro b hb
      have prev (c : ι → ℕ) (hc : potential c < potential b) : letters x c ∈ W :=
        ih c (lt_of_lt_of_le hc (Nat.le_of_lt_succ hb))
      by_cases small : ∀ i, b i ≤ Fintype.card ι
      · exact base b small
      by_cases pos : 0 < b o
      · obtain ⟨r,hr⟩ := origin
        rw [letters_lower x b o pos,hr,mul_comm]
        simpa only [Algebra.smul_def] using
          W.smul_mem r (prev _ (potential_lower b o pos))
      have ho : b o = 0 := Nat.eq_zero_of_not_pos pos
      obtain ⟨t,pt,bt,miss⟩ := missing_level b o ho
      let H := Finset.univ.filter (fun i => t < b i)
      have member (i : ι) : i ∈ H ↔ t < b i := by simp [H]
      have any : H.Nonempty := by
        by_contra empty
        apply small
        intro i
        have no : ¬ t < b i := fun h => empty ⟨i,(member i).mpr h⟩
        exact le_trans (le_of_not_gt no) bt
      have away : o ∉ H := by
        rw [member, ho]
        exact Nat.not_lt_zero _
      have high (i : ι) (hi : i ∈ H) : 0 < b i := lt_trans pt ((member i).mp hi)
      have moved (i : ι) (hi : i ∈ H) (j : ι) (hj : j ∉ H) :
          letters x (lowerAt b i) * x j ∈ W := by
        have lo := mt (member j).mpr hj
        have top := (member i).mp hi
        have gap := miss j
        rw [← letters_raise]
        have low : b j < t := lt_of_le_of_ne (le_of_not_gt lo) gap
        exact prev _ (potential_move b i j (lt_of_le_of_lt (Nat.succ_le_of_lt low) top))
      by_cases exceptional : H = {e}
      · have he : e ∈ H := by simp [exceptional]
        rw [letters_lower x b e (high e he)]
        apply exceptional_step rel W
        exact fun j hj => moved e he j (by simp [exceptional,hj])
      refine heavy_step x d w rows ann W (letters x b) H ?_ (unit H any away exceptional)
      intro i hi j hj
      have h := W.smul_mem (w i) (moved i hi j hj)
      rw [Algebra.smul_def,← rows i] at h
      have eq : letters x b * d i * x j =
          x i * d i * (letters x (lowerAt b i) * x j) := by
        rw [letters_lower x b i (high i hi)]
        ring
      rw [eq]
      exact h
  exact go (potential a + 1) a (Nat.lt_succ_self _)

variable {V : Submodule ℂ (ι → ℂ)} {x d : ι → R}

theorem left_reduce (stage : Stage V o e w) (graph : Graph V o w x d)
    (W : Submodule A R) (base : ∀ b : ι → ℕ, (∀ i, b i ≤ Fintype.card ι) → letters x b ∈ W)
    (a : ι → ℕ) : letters x a ∈ W := by
  refine reduce x d stage.usable graph.rows ?_
    (exceptional graph.linear e stage.col stage.loop).1 ⟨1,?_⟩ W base a
  · intro P
    exact projected graph.linear P LinearMap.id
  · rw [graph.anchor,map_one]

theorem right_reduce (stage : Stage V o e w) (graph : Graph V o w x d)
    (W : Submodule A R) (base : ∀ b : ι → ℕ, (∀ i, b i ≤ Fintype.card ι) → letters d b ∈ W)
    (a : ι → ℕ) : letters d a ∈ W := by
  refine reduce d x stage.usable (fun i => (mul_comm _ _).trans (graph.rows i)) ?_
    (exceptional graph.linear e stage.col stage.loop).2 ⟨w o,?_⟩ W base a
  · intro P
    calc
      _ = ∑ i, x i * P (d i) := Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = 0 := projected graph.linear LinearMap.id P
  · have h := graph.rows o
    rw [graph.anchor,one_mul] at h
    exact h

end Deletion
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
