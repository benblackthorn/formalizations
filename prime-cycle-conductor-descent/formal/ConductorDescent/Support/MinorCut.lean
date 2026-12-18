module

public import ConductorDescent.Support.MinorRows

/-!
# The Laplace factors for a selected square

Reindex the columns by the side from which they were chosen. Permuting
the rows in the same way leaves the determinant unchanged.
-/

public section

namespace ConductorDescent.Comparison

open Further.Minors Matrix Finset
open scoped Classical

variable {h t : ℕ} [NeZero h] {ι : Type} [Fintype ι] {M : Comparisons h t}
  {J : Fin t ↪ Bool × Fin h}

private theorem slots_bound (b : Bool) (K : ι ↪ Bool × Fin h)
    (block : ∀ j, (K j).1 = b) (free : ∀ j, (K j).2 ≠ 0) :
    Fintype.card ι ≤ h - 1 := by
  have inj : Function.Injective (fun j => (K j).2) :=
    fun a c e => K.injective (Prod.ext ((block a).trans (block c).symm) e)
  have bound := card_le_card_of_injOn (s := (univ : Finset ι))
    (t := univ.erase (0 : Fin h)) (fun j => (K j).2)
    (fun j _ => mem_erase.mpr ⟨free j, mem_univ _⟩) inj.injOn
  rwa [card_univ, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at bound

private theorem transfer (e : ι ≃ Fin t) (P : Fin t → Prop) [DecidablePred P] :
    (univ.filter fun i => P (e i)).card = (univ.filter P).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (e.subtypeEquiv fun _ => Iff.rfl)

private theorem live (free : ∀ j, (J j).2 ≠ 0) (nz : minor M J ≠ 0)
    (i : Fin t) : Uses (M i) false ∨ Uses (M i) true := by
  by_contra missing
  apply nz
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  by_contra ne
  have u : Uses (M i) (J j).1 := ⟨_, free j, ne⟩
  cases eq : (J j).1 <;> rw [eq] at u <;> tauto

theorem cut_minor (free : ∀ j, (J j).2 ≠ 0) (nz : minor M J ≠ 0) :
    let u := (univ.filter fun i => (J i).1 = false).card
    let a := pureRows M false
    let b := pureRows M true
    let c := crossRows M
    u ≤ h - 1 ∧ t - u ≤ h - 1 ∧
      ∃ i j, a + i = u ∧ b + j + u = t ∧ i + j = c ∧
        Factors (minor M J) (c.choose i) a b := by
  intro u a b c
  let P (j : Fin t) := (J j).1 = false
  let L := {j // P j}
  let R := {j // ¬ P j}
  let e : L ⊕ R ≃ Fin t := Equiv.sumCompl P
  let left : L ↪ Bool × Fin h := ⟨fun j => J j, J.injective.comp Subtype.val_injective⟩
  let right : R ↪ Bool × Fin h := ⟨fun j => J j, J.injective.comp Subtype.val_injective⟩
  have fl (j : L) : (left j).1 = false := j.property
  have fr (j : R) : (right j).1 = true := Bool.eq_true_of_not_eq_false j.property
  have l : Fintype.card L = u := Fintype.card_subtype P
  have r : Fintype.card R + u = t := by
    have eq := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_fin, l, add_comm] at eq
    exact eq
  let D := Matrix.of fun i j => entry (M i) (J j)
  let A := D.submatrix e e
  have det : A.det = minor M J := Matrix.det_submatrix_equiv_self e D
  let s := univ.filter fun i => Uses (M (e i)) false ∧ ¬ Uses (M (e i)) true
  let X := univ.filter fun i => Uses (M (e i)) false ∧ Uses (M (e i)) true
  have pure (i) : i ∈ s ↔ Uses (M (e i)) false ∧ ¬ Uses (M (e i)) true := by simp [s]
  have both (i) : i ∈ X ↔ Uses (M (e i)) false ∧ Uses (M (e i)) true := by simp [X]
  have other (i) : i ∈ (s ∪ X)ᶜ ↔ Uses (M (e i)) true ∧ ¬ Uses (M (e i)) false := by
    rw [mem_compl, mem_union, pure, both]
    have := live free nz (e i)
    tauto
  have ns : s.card = a := transfer e (fun j => Uses (M j) false ∧ ¬Uses (M j) true)
  have nx : X.card = c := transfer e (fun j => Uses (M j) false ∧ Uses (M j) true)
  have nr : (s ∪ X)ᶜ.card = b := by
    have eq : (s ∪ X)ᶜ = univ.filter fun i =>
        Uses (M (e i)) true ∧ ¬ Uses (M (e i)) false := by
      ext i
      simp only [other, mem_filter, mem_univ, true_and]
    rw [eq]
    exact transfer e (fun j => Uses (M j) true ∧ ¬Uses (M j) false)
  have cut : Cut A s X := by
    refine ⟨disjoint_left.mpr (fun i hi hs => ((pure i).mp hs).2 ((both i).mp hi).2),
      ?_, ?_, ?_, ?_⟩
    · intro i hi j
      by_contra ne
      have h0 := ((other i).mp (mem_compl.mpr hi)).2
      exact h0 ⟨_, free j, by rw [← fl j]; exact ne⟩
    · intro i hi j
      by_contra ne
      exact ((pure i).mp hi).2 ⟨_, free j, by rw [← fr j]; exact ne⟩
    · intro i
      exact restricted_cost (M (e i)) false left fl (fun j => free j) _
        (fun h1 h2 => (pure i).mpr ⟨h1, h2⟩)
    intro i
    exact restricted_cost (M (e i)) true right fr (fun j => free j) _
      (fun h1 h2 => (other i).mpr ⟨h1, h2⟩)
  obtain ⟨i, j, hl, hr, hc, factors⟩ := cut.factors (by rwa [det])
  rw [ns, l] at hl
  rw [nr] at hr
  rw [nx] at hc
  rw [det, ns, nx, nr] at factors
  rw [← l]
  exact ⟨slots_bound _ left fl (fun j => free j),
    by rw [l, show t - u = Fintype.card R by omega]
       exact slots_bound _ right fr (fun j => free j),
    i, j, by omega, by omega, hc, factors⟩

end ConductorDescent.Comparison
