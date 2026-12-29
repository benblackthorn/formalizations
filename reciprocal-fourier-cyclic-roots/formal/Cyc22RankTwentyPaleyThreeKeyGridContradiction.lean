module

public import Cyc22R3ThreeTranslateSignPatternCount
public import Cyc22RankTwentyPaleyMinorDiagonals

public section

/-! Use the existing exact F_11 bound: at most two sites off any three distinct anchors have
unanimous characters. No site on the anchor triple is unanimous (one of its characters is zero
and another is nonzero). Thus three distinct tested rows cannot all be unanimous. The column
case uses the same bound on the other literal triple and the identity chi(-x)=-chi(x). The two
original triples are retained via orderings of their actual subtypes. The final receiver only
consumes a supplied two-dimensional annihilator of the exact 1+κχ rows. It does not construct
that plane, transform any mask, or assume the earlier single-vector sum-zero condition. No new
scalar scan, data, rank-twenty completion, or build. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

private theorem c22Rank20_chi_difference_ne_zero (u v : ZMod 11) (h : u ≠ v) :
    c22R3QuadraticSign (u-v) ≠ 0 := by
  rcases c22_r3_quadraticSign_values_of_ne_zero _ (sub_ne_zero.mpr h) with hs | hs <;> norm_num [hs]

private theorem c22Rank20_unanimous_at_off_anchors
    (i j k x : ZMod 11) (hij : i ≠ j) (hjk : j ≠ k)
    (h : c22R3UnanimousAt i j k x) : x ∉ c22R3W1HoleSet i j k := by
  intro hx
  have hCases : x=i ∨ x=j ∨ x=k := by
    simpa only [c22R3W1HoleSet,Finset.mem_insert,Finset.mem_singleton] using hx
  rcases hCases with hi | hj | hk <;> subst x
  · exact c22Rank20_chi_difference_ne_zero i j hij
      (by simpa only [sub_self,c22_r3_quadraticSign_zero] using h.1.symm)
  · exact c22Rank20_chi_difference_ne_zero j i hij.symm
      (by simpa only [sub_self,c22_r3_quadraticSign_zero] using h.1)
  · exact c22Rank20_chi_difference_ne_zero k j hjk.symm
      (by simpa only [sub_self,c22_r3_quadraticSign_zero] using h.2)

theorem c22Rank20_no_three_unanimous_sites
    (S : Finset (ZMod 11)) (hS : S.card = 3) (i j k : ZMod 11)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : ∀ x ∈ S, c22R3UnanimousAt i j k x) : False := by
  have hSub : S ⊆ c22R3UnanimousOffSites i j k := by
    intro x hx
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_compl.mpr (c22Rank20_unanimous_at_off_anchors i j k x hij hjk (h x hx)),h x hx⟩
  have hLe := (Finset.card_le_card hSub).trans
      (c22_r3_unanimous_off_sites_card_le_two i j k hij hik hjk)
  rw [hS] at hLe
  omega

private theorem c22Rank20_chi_reverse_difference (x y : ZMod 11) :
    c22R3QuadraticSign (x-y) = -c22R3QuadraticSign (y-x) := calc
  _ = c22R3QuadraticSign ((-1)*(y-x)) := by rw [neg_one_mul,neg_sub]
  _ = _ := by rw [c22_r3_quadraticSign_mul,c22_r3_quadraticSign_neg_one,neg_one_mul]

/-- No two triples of distinct original keys have a character grid
that is constant on each row, or one that is constant on each column. -/
theorem c22Rank20_no_constant_axis_of_actual_threeKey_grid
    (r b : Fin 3 ↪ ZMod 11)
    (h : (∀ a i j : Fin 3, c22R3QuadraticSign (r a-b i) = c22R3QuadraticSign (r a-b j)) ∨
      (∀ a a' j : Fin 3, c22R3QuadraticSign (r a-b j) = c22R3QuadraticSign (r a'-b j))) :
    False := by
  classical
  let S (f : Fin 3 ↪ ZMod 11) := (Finset.univ : Finset (Fin 3)).image f
  have hCard (f : Fin 3 ↪ ZMod 11) : (S f).card = 3 := by
    change ((Finset.univ : Finset (Fin 3)).image f).card = 3
    rw [Finset.card_image_of_injective _ f.injective,Finset.card_univ,Fintype.card_fin]
  have h01 (f : Fin 3 ↪ ZMod 11) : f 0 ≠ f 1 := fun h =>
    (by decide : (0 : Fin 3) ≠ 1) (f.injective h)
  have h02 (f : Fin 3 ↪ ZMod 11) : f 0 ≠ f 2 := fun h =>
    (by decide : (0 : Fin 3) ≠ 2) (f.injective h)
  have h12 (f : Fin 3 ↪ ZMod 11) : f 1 ≠ f 2 := fun h =>
    (by decide : (1 : Fin 3) ≠ 2) (f.injective h)
  rcases h with hRows | hColumns
  · apply c22Rank20_no_three_unanimous_sites (S r) (hCard r) (b 0) (b 1) (b 2)
      (h01 b) (h02 b) (h12 b)
    intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨hRows a 0 1,hRows a 1 2⟩
  · apply c22Rank20_no_three_unanimous_sites (S b) (hCard b) (r 0) (r 1) (r 2)
      (h01 r) (h02 r) (h12 r)
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    change c22R3QuadraticSign (b j-r 0) = c22R3QuadraticSign (b j-r 1) ∧
      c22R3QuadraticSign (b j-r 1) = c22R3QuadraticSign (b j-r 2)
    constructor
    · rw [c22Rank20_chi_reverse_difference (b j) (r 0),
        c22Rank20_chi_reverse_difference (b j) (r 1),hColumns 0 1 j]
    · rw [c22Rank20_chi_reverse_difference (b j) (r 1),
        c22Rank20_chi_reverse_difference (b j) (r 2),hColumns 1 2 j]

/-- Literal complement-support/three-minority-key receiver after
the actual same-root Fourier coefficients are shown to annihilate
the original two-plane. -/
theorem c22Rank20_no_Paley_twoPlane_on_literal_triples
    (C B : Finset (ZMod 11)) (rows : Fin 3 ≃ ↥C) (columns : Fin 3 ≃ ↥B)
    (kappa : ℂ) (hSquare : kappa^2 = -(11 : ℂ))
    (P : Submodule ℂ (Fin 3 → ℂ)) (hDim : 2 ≤ Module.finrank ℂ P)
    (hAnn : ∀ c ∈ P, ∀ i : Fin 3, (∑ j : Fin 3, c j *
      c22Rank20PaleyEntry kappa (c22R3QuadraticSign ((rows i).val-(columns j).val))) = 0) :
    False := by
  let r : Fin 3 ↪ ZMod 11 := ⟨fun i => (rows i).val,
    fun _ _ h => rows.injective (Subtype.ext h)⟩
  let b : Fin 3 ↪ ZMod 11 := ⟨fun j => (columns j).val,
    fun _ _ h => columns.injective (Subtype.ext h)⟩
  exact c22Rank20_no_constant_axis_of_actual_threeKey_grid r b
    (c22Rank20_paleyGrid_constant_axis_of_twoPlane
      (fun i j : Fin 3 => c22R3QuadraticSign ((rows i).val-(columns j).val))
      kappa hSquare P hDim hAnn)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
