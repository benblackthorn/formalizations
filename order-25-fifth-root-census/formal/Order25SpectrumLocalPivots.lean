module

public import Order25SpectrumLocalBatches
import Order25GapPairPivot
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

/- Apply Sampling.shared_step to the same system over both fields for an arbitrary exponent
array. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.LocalPacket

open Sampling (Key Mat Exact initial shared_step dimension)

variable (K : Type) [Field K]

/-- The linear functional that sums a row difference over one exponent class. -/
def collect (b : EMatrix) (i l : Axis) (t : F) : Mat K →ₗ[K] K where
  toFun X := batch b X i l t
  map_add' X Y := by
    change batch b (X+Y) i l t = batch b X i l t + batch b Y i l t
    unfold batch
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : b i j - b l j = t
    · simp only [ite_eq_left h]
      change X i j + Y i j - (X l j + Y l j) = _
      ring
    · simp [h]
  map_smul' c X := by
    change batch b (c • X) i l t = c * batch b X i l t
    unfold batch
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : b i j - b l j = t
    · simp only [ite_eq_left h]
      change c * X i j - c * X l j = c * (X i j - X l j)
      exact (mul_sub _ _ _).symm
    · simp [h]

/-- Compare the chosen sum of velocity differences with the sum for exponent four. -/
def testCell (b : EMatrix) (p : Key) : Mat K →ₗ[K] K :=
  collect K b p.1.1 p.1.2 p.2.val - collect K b p.1.1 p.1.2 4

/-- The common kernel of the selected coefficient equations over K. -/
def system (b : EMatrix) (A : Finset Key) : Submodule K (Mat K) where
  carrier := {X | ∀ p ∈ A, testCell K b p X = 0}
  zero_mem' := fun p _ => map_zero (testCell K b p)
  add_mem' := by
    intro X Y hx hy p hp
    rw [map_add,hx p hp,hy p hp,zero_add]
  smul_mem' := by
    intro c X hx p hp
    rw [map_smul,hx p hp,smul_zero]

theorem cut_row (b : EMatrix) (A : Finset Key) (p : Key) (hp : p ∈ A) (X : Mat K) :
    X ∈ system K b A ↔ X ∈ system K b (A.erase p) ∧ testCell K b p X = 0 := by
  constructor
  · exact fun hx => ⟨fun q hq => hx q (Finset.mem_erase.mp hq).2,hx p hp⟩
  · rintro ⟨hx,hpX⟩ q hq
    by_cases e : q=p
    · exact e.symm ▸ hpX
    · exact hx q (Finset.mem_erase.mpr ⟨e,hq⟩)

theorem empty_system (b : EMatrix) : Exact (system K b ∅) Finset.univ := by
  apply initial
  intro X p hp
  simp at hp

private theorem constraint {I : Type} [Fintype I] {g : I → K}
    (h : ∀ p ∈ (Finset.univ : Finset I), g p = 0) (p : I) : g p = 0 :=
  h p (Finset.mem_univ p)

theorem system_iff (b : EMatrix) (X : Mat K) :
    X ∈ system K b Finset.univ ↔ equalBatches b X := by
  constructor
  · intro hx i l
    apply (four_zero _).mpr
    intro t
    by_cases e : t=4
    · rw [e]
    · let p : Key := ((i,l),⟨t,e⟩)
      apply sub_eq_zero.mp
      exact constraint K (g := fun r => testCell K b r X) hx p
  · intro hx p _
    exact sub_eq_zero.mpr ((four_zero _).mp (hx p.1.1 p.1.2) p.2.val)

variable {K}

theorem collect_cast (σ : K →+* ℂ) (b : EMatrix) (i l : Axis) (t : F) (X : Mat K) :
    batch b (extend σ X) i l t = σ (batch b X i l t) := by
  unfold batch
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : b i j - b l j = t
  · simp only [ite_eq_left h,map_sub]; rfl
  · simp [h]

theorem testCell_cast (σ : K →+* ℂ) (b : EMatrix) (p : Key) (X : Mat K) :
    testCell ℂ b p (extend σ X) = σ (testCell K b p X) := by
  change batch b (extend σ X) p.1.1 p.1.2 p.2.val -
    batch b (extend σ X) p.1.1 p.1.2 4 =
    σ (batch b X p.1.1 p.1.2 p.2.val - batch b X p.1.1 p.1.2 4)
  rw [map_sub,collect_cast,collect_cast]

theorem system_cast (σ : K →+* ℂ) (b : EMatrix) (A : Finset Key)
    (X : Mat K) (hx : X ∈ system K b A) : extend σ X ∈ system ℂ b A := by
  intro p hp
  rw [testCell_cast,hx p hp,map_zero]

theorem corresponding (b : EMatrix) (A : Finset Key) (n : ℕ) (lim : A.card < n) :
    ∃ J, Exact (system ℚ b A) J ∧ Exact (system ℂ b A) J := by
  induction n generalizing A with
  | zero => exact False.elim (Nat.not_lt_zero _ lim)
  | succ n ih =>
    by_cases has : ∃ p, p ∈ A
    · obtain ⟨p,hp⟩ := has
      have drop : 1 + (A.erase p).card = A.card := by
        simpa using Finset.add_sum_erase A (fun _ => (1:ℕ)) hp
      have less : (A.erase p).card < n := by
        rw [← drop,Nat.add_comm] at lim
        exact Nat.lt_of_succ_lt_succ lim
      obtain ⟨J,ha,hb⟩ := ih (A.erase p) less
      exact shared_step ha hb (system_cast (Rat.castHom ℂ) b (A.erase p))
        (testCell ℚ b p) (testCell ℂ b p) (testCell_cast (Rat.castHom ℂ) b p)
        (cut_row ℚ b A p hp) (cut_row ℂ b A p hp)
    · have he : A = ∅ := by
        ext p
        simp [show p ∉ A from fun e => has ⟨p,e⟩]
      subst A
      exact ⟨Finset.univ,empty_system ℚ b,empty_system ℂ b⟩

/-- The complex solution space of all coefficient equations for the exponent table. -/
abbrev allRows (b : EMatrix) := system ℂ b Finset.univ

theorem first_system (b : EMatrix) :
    tangent (Rat.castHom ℂ) (entries phase b) = system ℚ b Finset.univ := by
  apply Submodule.ext
  intro X
  exact (rational_input b X).trans (system_iff ℚ b X).symm

theorem transfer (b : EMatrix) :
    fullDim (Rat.castHom ℂ) (entries phase b) = Module.finrank ℂ ↥(packet (allRows b)) := by
  obtain ⟨J,r,c⟩ := corresponding b Finset.univ _ (Nat.lt_succ_self (Finset.univ : Finset Key).card)
  rw [full_read,first_system]
  exact (dimension r).trans ((dimension c).symm.trans (representation (allRows b)).finrank_eq.symm)

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.LocalPacket
end
