module

public import PECopySymbolExample
public import PEExerciseHarvestArc
public import PEExerciseHarvestPrediction
public import PENumeralSeed
public import PEProofs
public import PEWalkQuestions

public section
noncomputable section

/-! # A genuine affine hyperplane at arbitrarily large dimensions -/

namespace PolylogExtractors.Sample
open Classical Finset Maximum

private theorem slice (n : ℕ) (hn : 1 ≤ n) :
    ∃ (s : Finset (Word n)) (V : Submodule (ZMod 2) (Word n)) (a : Word n),
      s.card = 2^(n-1) ∧ 0 ∉ s ∧ a ∈ s ∧ ∀ x, x ∈ s ↔ x-a ∈ V := by
  cases n with
  | zero => omega
  | succ k =>
    let e := Fin.consEquiv (fun _ : Fin (k+1) => ZMod 2)
    let s := univ.map ((Function.Embedding.sectR (1 : ZMod 2) (Word k)).trans e.toEmbedding)
    have mem (x : Word (k+1)) : x ∈ s ↔ x 0 = 1 := by
      obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective x
      simp [s, Function.Embedding.sectR,e]
      change (∃ c : Word k, (1:ZMod 2) = a ∧ c = b) ↔ a = 1
      constructor
      · rintro ⟨_,h,_⟩
        exact h.symm
      · exact fun h => ⟨b,h.symm,rfl⟩
    let V : Submodule (ZMod 2) (Word (k+1)) := LinearMap.ker (LinearMap.proj 0)
    refine ⟨s,V,1,?_,by simp [mem],by simp [mem],?_⟩
    · rw [show s.card = Fintype.card (Word k) by simp [s], TV.card,Nat.succ_sub_one]
    intro x
    rw [mem]
    change x 0 = 1 ↔ x 0-1 = 0
    exact sub_eq_zero.symm

theorem affine_applied :
    ∀ M : ℕ, ∃ (n : ℕ) (s : Finset (Word n)) (V : Submodule (ZMod 2) (Word n))
      (a : Word n), M ≤ n ∧ 4 ≤ n ∧ s.card = 2^(n-1) ∧ 0 ∉ s ∧ a ∈ s ∧
      (∀ x, x ∈ s ↔ x-a ∈ V) ∧ (∃ F : Word n → Word (n-1-2),
      ∀ T : Word (n-1-2) → ℝ, (∀ z, 0 ≤ T z ∧ T z ≤ 1) →
        (∑ x, flat s x * T (F x)) - avg T ≤ 1/4) := by
  intro M
  obtain ⟨A,C,_,_,F,h,_⟩ := Verified.affineSource
  obtain ⟨j,hj,u⟩ := large (budget A (2*C)) M
  have h₁ : 1 ≤ K j := by unfold K; omega
  have h₂ : 4 ≤ N j := by unfold N K; omega
  have p : (task j 1 1 0 2).standard A C .sum :=
    regular u .sum h₁ h₁ (by have := scale_pos j;omega)
  let i : Cases A C .sum := ⟨_,p⟩
  obtain ⟨s,V,a,c,z,e,r⟩ := slice (N j) (by omega)
  refine ⟨N j,s,V,a,by unfold N K;omega,h₂,c,z,e,r,(fun x => F i (x,0)),?_⟩
  exact (h i).2.2 s V a r c.symm.le c.symm.le (1/4) (by norm_num) (by
    change (2:ℝ)^(2+2:ℕ)*(1/4)^2 = 1
    norm_num)

end PolylogExtractors.Sample
