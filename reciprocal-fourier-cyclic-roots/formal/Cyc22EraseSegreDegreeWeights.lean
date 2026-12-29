module

public import Cyc22EraseSegreCompareWitness
public import Cyc22EraseDegreeRead
public import Cyc22EraseDegreePairsInterface

public section

/- Positive unnormalized Fourier rows and all 44 labelled cuts.
   The balanced sign is the simultaneous negative of the chart weight. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.Compare
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open Cyc22.LengthInterface.Nonresonant
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {q a t : ℂ}

/-- Pencil weights equal to minus one on frequency marks with one adjusted time weight. -/
@[expose] def weights (t : ℂ) : Mark → ℂ :=
  Sum.elim (fun i => 1+t - (if i = 0 then 22*t else 0)) (fun _ => -1)

theorem balance (t : ℂ) : (∑ s, weights t s) = 0 := by
  rw [Fintype.sum_sum_type]
  change (∑ i : G, (1+t - (if i = 0 then 22*t else 0))) + (∑ _j : G, (-1 : ℂ)) = 0
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  norm_num
  ring

theorem split_sum (t : ℂ) (J : Finset Mark) (away : origin ∉ J) :
    (∑ s ∈ J, weights t s) = total t (Marks.times J) (Marks.tones J) := by
  have clean : Finset.univ.filter (fun i => i ∈ J) = J := by ext i; simp
  have split : (∑ s ∈ J, weights t s) =
      ∑ s : Mark, if s ∈ J then weights t s else 0 := by
    rw [← Finset.sum_filter,clean]
  rw [split,Fintype.sum_sum_type,total,Marks.times,Marks.tones,
    Finset.sum_filter,Finset.sum_filter]
  refine congrArg₂ (fun x y : ℂ => x+y) ?_ ?_
  · apply Finset.sum_congr rfl
    intro i _
    by_cases h : Sum.inl i ∈ J
    · have ne : i ≠ 0 := by
        intro eq
        subst i
        exact away h
      rw [ite_eq_left h,ite_eq_left h]
      change 1+t - (if i = 0 then 22*t else 0) = Pencil.charge t i
      rw [ite_eq_right ne,sub_zero,Pencil.off_charge t i ne]
    · rw [ite_eq_right h,ite_eq_right h]
  · rfl

theorem panel (live : ev t barrier ≠ 0) {I : Finset G}
    (pos : I.Nonempty) (prop : I ≠ Finset.univ) (J : Finset G) : total t I J ≠ 0 := by
  obtain ⟨P,hP⟩ := barrier_divides pos prop J
  intro zero
  apply live
  rw [hP,map_mul,read_charge,zero,zero_mul]

end Plane.Interior.Spread.Compare
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
