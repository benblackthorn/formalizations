module

public import Cyc22EraseSegreShrink

public section

/- The interior is compared over commutative ℂ-algebras, not only points. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
open scoped BigOperators Classical

variable {q : ℂ} {x y : Critical q central}

/-- Existence of a finite degree bound for the indicated element. -/
@[expose] def Constructed (q : ℂ) (x : Critical q central) := ∃ n : ℕ, Degree q n x

theorem Constructed.scalar (q : ℂ) (c : ℂ) :
    Constructed q (algebraMap ℂ (Critical q central) c) :=
  ⟨0,Degree.scalar q c⟩

theorem Constructed.add (hx : Constructed q x) (hy : Constructed q y) :
    Constructed q (x+y) := by
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hy
  exact ⟨m+n,.add (hm.weak (Nat.le_add_right _ _)) (hn.weak (Nat.le_add_left _ _))⟩

theorem Constructed.mul (hx : Constructed q x) (hy : Constructed q y) :
    Constructed q (x*y) := by
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hy
  exact ⟨m+n,hm.mul hn⟩

theorem Constructed.sum (f : G → Critical q central)
    (hf : ∀ i, Constructed q (f i)) (K : Finset G) :
    Constructed q (∑ i ∈ K, f i) := by
  induction K using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    simpa only [map_zero] using Constructed.scalar q 0
  | @insert i K fresh ih =>
    rw [Finset.sum_insert fresh]
    exact (hf i).add ih

theorem original_letters (hq : IsPrimitiveRoot q 22) (a : LengthInterface.Slot) :
    Constructed q (chart q (MvPolynomial.X a)) := by
  have dxs (i : G) : Constructed q (timeD q i) := by
    have h : Constructed q (Z q (0,i)) := ⟨1,letter q _⟩
    change Constructed q (timeX q 0 * timeD q i) at h
    rwa [(central_rows q).gauge,one_mul] at h
  rcases a with i | i | j
  · have h : Constructed q (Z q (i,0)) := ⟨1,letter q _⟩
    change Constructed q (timeX q i * timeD q 0) at h
    rw [(central_rows q).anchor,mul_one] at h
    exact h
  · exact dxs i
  · have eqn (i : G) : -timeD q i + dual q (freqT q) i = 0 := by
      rw [(central_rows q).every i,neg_add_cancel]
    have minus (i : G) : Constructed q (-timeD q i) := by
      have h := (Constructed.scalar q (-1)).mul (dxs i)
      rw [map_neg,map_one] at h
      exact (congrArg (Constructed q) (neg_one_mul (timeD q i))).mp h
    change Constructed q (freqT q j)
    rw [← of_annihilator hq (fun i => -timeD q i) (freqT q) eqn j,backward]
    apply Constructed.mul (Constructed.scalar q _)
    exact Constructed.sum _ (fun i => (Constructed.scalar q _).mul (minus i)) Finset.univ

theorem all_letters (hq : IsPrimitiveRoot q 22) (x : Critical q central) :
    Constructed q x := by
  obtain ⟨P,hP⟩ := Ideal.Quotient.mkₐ_surjective (R₁ := ℂ) (ideal q) x
  change chart q P = x at hP
  rw [← hP]
  clear hP x
  induction P using MvPolynomial.induction_on with
  | C c =>
    change Constructed q (chart q (algebraMap ℂ (ChartPoly ℂ) c))
    rw [(chart q).commutes]
    exact Constructed.scalar q c
  | add f g hf hg =>
    rw [map_add]
    exact hf.add hg
  | mul_X f a hf =>
    rw [map_mul]
    exact hf.mul (original_letters hq a)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
end
