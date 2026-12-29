module

public import Order25LinesEntries
public import Order25LinesBlock
import Order25LinesMoves
import Order25LinesCocycle
import Order25LinesRows
import Order25LinesSelector

/-! Recover a chart and its five-row Gram conditions from a BH(25,5) matrix with a row
translation. -/

public section

namespace LegendrePairs.Order25.Lines

variable {X : Expo} {R S : Equiv.Perm Axis} {w : Axis → F}

/-- The order-five block at position zero of each row cycle after both relabellings. -/
def block (X : Expo) (R S : Equiv.Perm Axis) (k s y : F) : F :=
  X (R (s,0)) (S (k,y))

/-- All five unweighted Gram sums for each ordered pair of distinct
    first labels follow by Fourier inversion, using the same two grids. -/
theorem block_gram (hx : Bands X)
    (hr : ∀ s z j, X (R (s,z)) j = X (R (s,0)) j + z*w j)
    (hs : ∀ k y : F, w (S (k,y)) = k) (k : F) :
    SmallGram (block X R S k) := by
  intro s t hst
  let U := fun j => tone (X (R (s,0)) j - X (R (t,0)) j)
  have hv (d : F) : (∑ j, tone (d*w j) * U j) = 0 := by
    have hn : R (s,d) ≠ R (t,0) :=
      fun e => hst (congrArg Prod.fst (R.injective e))
    calc
      _ = ∑ j, tone (X (R (s,d)) j - X (R (t,0)) j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold U
        rw [← tone_add,hr s d j]
        exact congrArg tone (by ring)
      _ = 0 := hx _ _ hn
  have hk : (∑ j : Axis, if w j=k then U j else 0) = 0 := by
    apply mul_left_cancel₀ (by norm_num : (5 : ℂ) ≠ 0)
    rw [← selector w U k]
    simp [hv]
  have hq := (Equiv.sum_comp S (fun j => if w j=k then U j else 0)).trans hk
  have cut (l : F) :
      (∑ y : F, if w (S (l,y))=k then U (S (l,y)) else 0) =
      if l=k then ∑ y : F, U (S (k,y)) else 0 := by
    by_cases he : l=k
    · subst l
      simp [hs]
    · simp [hs,he]
  rw [Fintype.sum_prod_type] at hq
  simp only [cut] at hq
  simpa [U,block] using hq

/-- Chart recovery from the actual complex original rows. The two
    permutations point from chart coordinates to original coordinates. -/
theorem extract {H : Square} (hH : Butson H) (ha : RowArm H) :
    ∃ B : Chart, Decodes H B := by
  classical
  obtain ⟨E,rfl,he⟩ := actual_entries hH
  obtain ⟨T,w,_,⟨o,ho⟩,step⟩ := normal_step ha
  have hx := normal_bands he
  obtain ⟨R,_,_,hr⟩ := row_grid hx step ho
  obtain ⟨S,hs⟩ := column_grid hx hr
  let X := normal E
  have h (k : F) := block_factor (block_gram hx hr hs k)
  let π := fun k => Classical.choose (h k)
  have hρ (k : F) : ∃ (ρ : Equiv.Perm F) (b : F → F),
      ∀ s y, block X R S k s (ρ y) = block X R S k s 0 + y*π k s + b y :=
    Classical.choose_spec (h k)
  let ρ := fun k => Classical.choose (hρ k)
  let b := fun k => Classical.choose (Classical.choose_spec (hρ k))
  have hb (k s y : F) : block X R S k s (ρ k y) =
      block X R S k s 0 + y*π k s + b k y :=
    Classical.choose_spec (Classical.choose_spec (hρ k)) s y
  let B : Chart := ⟨π,fun k s => block X R S k s 0⟩
  let Q := (liftPerm (Equiv.refl F) ρ).trans S
  refine ⟨B,R,Q,(fun i => E (R i) (0,0)),(fun j => b j.1 j.2),?_⟩
  rintro ⟨s,z⟩ ⟨k,y⟩
  change tone (E (R (s,z)) (S (k,ρ k y))) =
    tone ((z*k + block X R S k s 0 + y * π k s) + E (R (s,z)) (0,0) + b k y)
  apply congrArg tone
  calc
    _ = normal E (R (s,z)) (S (k,ρ k y)) + E (R (s,z)) (0,0) := by
      unfold normal
      ring
    _ = (block X R S k s (ρ k y) + z*k) + E (R (s,z)) (0,0) := by
      rw [hr s z,hs]; rfl
    _ = _ := by rw [hb k s y]; ring

end LegendrePairs.Order25.Lines
