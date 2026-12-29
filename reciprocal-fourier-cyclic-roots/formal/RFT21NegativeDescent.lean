module

public import RFT21NegativeEnergyInterface
public import RFT21NegativeHeavy

public section

/- Descent in the full quotient. The weight-zero case uses expansion
   of a forward row, with no division by a mark or a quotient element. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open Exponents
open scoped Classical

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] {r : ℝ}

private theorem frequency_step (W : Submodule ℂ (Graph G r))
    (a : Label G → ℕ) (χ : AddChar G ℂ) (pos : 0 < a (.inr χ))
    (times : ∀ g : G, letters (forms G (source G r))
      (raiseAt (lowerAt a (.inr χ)) (.inl g)) ∈ W) :
    letters (forms G (source G r)) a ∈ W := by
  let b := lowerAt a (.inr χ)
  let L := forms G (source G r)
  rw [letters_lower _ a (.inr χ) pos]
  change letters L b * mode G (forward G) (source G r) χ ∈ W
  rw [mode,Finset.mul_sum]
  apply W.sum_mem
  intro g _
  have z := W.smul_mem (forward G χ g) (times g)
  rw [letters_raise, Algebra.smul_def (forward G χ g) (letters L b * L (.inl g))] at z
  rw [mul_left_comm]
  exact z

private theorem heavy_step (W : Submodule ℂ (Graph G r))
    (a : Label G → ℕ) (i j : Label G) (pos : 0 < a i)
    (moved : letters (forms G (source G r)) (raiseAt (lowerAt a i) j) ∈ W) :
    letters (forms G (source G r)) a * against G (reciprocal G r) i *
      forms G (source G r) j ∈ W := by
  have z := W.smul_mem (charges G r i) moved
  rw [letters_raise, Algebra.smul_def (charges G r i)
    (letters (forms G (source G r)) (lowerAt a i) * forms G (source G r) j),
    ← marked_row G r i] at z
  let L := forms G (source G r)
  let D := against G (reciprocal G r)
  have eq : letters L a * D i * L j = L i * D i * (letters L (lowerAt a i) * L j) := by
    rw [letters_lower L a i pos]
    ring
  change letters L a * D i * L j ∈ W
  rw [eq]
  exact z

theorem reduce_letters
    (h : 0 < r ∧ ((Fintype.card G : ℝ) - 1) * r ≤ Fintype.card G)
    (W : Submodule ℂ (Graph G r))
    (base : ∀ b : Label G → ℕ, (∀ i, b i ≤ Fintype.card (Label G)) →
      letters (forms G (source G r)) b ∈ W) (a : Label G → ℕ) :
    letters (forms G (source G r)) a ∈ W := by
  let L := forms G (source G r)
  have go : ∀ n : ℕ, ∀ b : Label G → ℕ, potential b < n → letters L b ∈ W := by
    intro n
    induction n with
    | zero =>
      intro b hb
      omega
    | succ n ih =>
      intro b hb
      have prev (c : Label G → ℕ) (hc : potential c < potential b) : letters L c ∈ W :=
        ih c (by omega)
      by_cases small : ∀ i, b i ≤ Fintype.card (Label G)
      · exact base b small
      by_cases pos : 0 < b (.inl 0)
      · have eq : L (.inl 0) = 1 := anchor G r
        rw [letters_lower L b (.inl 0) pos,eq,mul_one]
        exact prev _ (potential_lower b _ pos)
      have ho : b (.inl 0) = 0 := by omega
      obtain ⟨t,pt,bt,missing⟩ := missing_level b (.inl 0) ho
      let H := Finset.univ.filter (fun i => t < b i)
      have inH (i : Label G) : i ∈ H ↔ t < b i := by simp [H]
      have any : H.Nonempty := by
        by_contra empty
        apply small
        intro i
        have no : ¬ t < b i := fun e => empty ⟨i,(inH i).mpr e⟩
        omega
      have away : Sum.inl (0 : G) ∉ H := by rw [inH]; omega
      have high (i : Label G) (hi : i ∈ H) : 0 < b i := lt_trans pt ((inH i).mp hi)
      have move (i : Label G) (hi : i ∈ H) (j : Label G) (hj : j ∉ H) :
          letters L (raiseAt (lowerAt b i) j) ∈ W := by
        have u := (inH i).mp hi
        have v := mt (inH j).mpr hj
        have w := missing j
        exact prev _ (potential_move b i j (by omega))
      by_cases hit : ∃ g : G, Sum.inl g ∈ H
      · refine weighted_step G r W (letters L b) H ?_ (heavy_nonzero G h H hit away)
        intro i hi j hj
        exact heavy_step G W b i j (high i hi) (move i hi j hj)
      · obtain ⟨i,hi⟩ := any
        cases i with
        | inl g => exact (hit ⟨g,hi⟩).elim
        | inr χ =>
          apply frequency_step G W b χ (high _ hi)
          intro g
          exact move _ hi _ (fun hg => hit ⟨g,hg⟩)
  exact go (potential a + 1) a (by omega)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
