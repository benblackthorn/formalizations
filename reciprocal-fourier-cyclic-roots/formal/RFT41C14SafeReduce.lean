module

public import RFT41C14SafeMove

public section

/- The old bounded exponent potential with the new transfer step. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Support
open scoped Classical
open Minor

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Exponents
variable {A R : Type*} [CommRing A] [CommRing R]
variable [Algebra ℂ A] [Algebra ℂ R] [Algebra A R] [IsScalarTower ℂ A R]
variable {V : Submodule ℂ (ι → ℂ)} {o : ι} {w : ι → A} {x d : ι → R}

theorem reduce_all (ok : Safe V w) (lin : LinearRows V x d)
    (rows : ∀ i, x i * d i = algebraMap A R (w i))
    (origin : ∃ a : A, x o = algebraMap A R a)
    (W : Submodule A R)
    (base : ∀ b : ι → ℕ, (∀ i, b i ≤ Fintype.card ι) → letters x b ∈ W)
    (a : ι → ℕ) : letters x a ∈ W := by
  have go : ∀ n : ℕ, ∀ b : ι → ℕ, potential b < n → letters x b ∈ W := by
    intro n
    induction n with
    | zero =>
      intro b hb
      omega
    | succ n ih =>
      intro b hb
      have prev (c : ι → ℕ) (hc : potential c < potential b) : letters x c ∈ W :=
        ih c (by omega)
      by_cases small : ∀ i, b i ≤ Fintype.card ι
      · exact base b small
      by_cases pos : 0 < b o
      · obtain ⟨r,hr⟩ := origin
        rw [letters_lower x b o pos,hr,mul_comm]
        simpa only [Algebra.smul_def] using
          W.smul_mem r (prev _ (potential_lower b o pos))
      have ho : b o = 0 := by omega
      obtain ⟨t,pt,bt,miss⟩ := missing_level b o ho
      let H := Finset.univ.filter (fun i => t < b i)
      have member (i : ι) : i ∈ H ↔ t < b i := by simp [H]
      have any : H.Nonempty := by
        by_contra empty
        apply small
        intro i
        have no : ¬ t < b i := fun h => empty ⟨i,(member i).mpr h⟩
        omega
      have away : o ∉ H := by rw [member]; omega
      have high (i : ι) (hi : i ∈ H) : 0 < b i := lt_trans pt ((member i).mp hi)
      have moved (i : ι) (hi : i ∈ H) (j : ι) (hj : j ∉ H) :
          letters x (lowerAt b i) * x j ∈ W := by
        have lo := mt (member j).mpr hj
        have top := (member i).mp hi
        have gap := miss j
        rw [← letters_raise]
        exact prev _ (potential_move b i j (by omega))
      have proper : H ≠ Finset.univ := fun eq => away (eq.symm ▸ Finset.mem_univ _)
      exact transfer ok lin rows W _ H any proper (fun i => letters x (lowerAt b i))
        (fun i hi => letters_lower x b i (high i hi)) moved
  exact go (potential a + 1) a (Nat.lt_succ_self _)

end Deletion.Support
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
