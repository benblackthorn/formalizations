module

public import RFT41C14FiveSecond

public section

/- All primitive order-14 roots, labelled masks, no imported numerical rank or count hypotheses.
The only remaining mixed strips here are six and seven. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Seven
open RF.T41.Fourteen.Newton

theorem width_eq (U : Side) : width U false+width U true=U.card := width_sum U false

end RF.T41.Fourteen.Rows.Seven

namespace RF.T41.Fourteen.Rows.Five
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four
open scoped Classical

variable {q : ℂ} {t : ℕ} {U V : Side}

/-- First mask of size five and second of given size, both of mixed parity. -/
@[expose] def InWindow (t : ℕ) (U V : Side) :=
  U.card=5 ∧ V.card=t ∧ ¬OneResidue 2 U ∧ ¬OneResidue 2 V

/-- Leading and trailing masks, also allowing exchange when both have size five. -/
@[expose] def First (t : ℕ) (U V : Side) :=
  (leading U ∧ trailing t V) ∨ (t=5 ∧ leading V ∧ trailing 5 U)

/-- Size-six double triple opposite a size-five trailing mask. -/
@[expose] def Second (t : ℕ) (U V : Side) :=
  t=6 ∧ trailing 5 U ∧ DoubleTriple V

theorem first_window (ht : 5 ≤ t) (p : First t U V) :
    InWindow t U V ∧ ¬ Second t U V := by
  have a := Seven.width_eq U
  have b := Seven.width_eq V
  rw [InWindow,Four.two_bits,Four.two_bits]
  unfold First leading trailing at p
  unfold Second trailing DoubleTriple
  omega

theorem second_window (p : Second t U V) : InWindow t U V := by
  have a := Seven.width_eq U
  have b := Seven.width_eq V
  rw [InWindow,Four.two_bits,Four.two_bits]
  unfold Second trailing DoubleTriple at p
  omega

theorem layout (hq : IsPrimitiveRoot q 14) (ht : 5 ≤ t)
    (p : InWindow t U V) (drop : actual q (U,V)<5) :
    First t U V ∨ Second t U V := by
  have a := Seven.width_eq U
  have b := Seven.width_eq V
  rw [InWindow,Four.two_bits,Four.two_bits] at p
  have lower := sorted_rank hq U V
  change min (large U) (large V)+min (small U) (small V) ≤ actual q (U,V) at lower
  have smallV : 0 < small V := by unfold small; omega
  have largeV : 3 ≤ large V := by unfold large; omega
  have type : (large U=3 ∧ small U=2 ∧ leading U) ∨
      (large U=4 ∧ small U=1 ∧ trailing 5 U) := by
    unfold large small leading trailing
    omega
  rcases type with ⟨u,v,w⟩|⟨u,v,w⟩
  · have s : small V=1 := by omega
    unfold small at s
    exact Or.inl (.inl ⟨w,by unfold trailing; omega⟩)
  · have l : large V=3 := by omega
    unfold large at l
    by_cases e : t=5
    · exact Or.inl (.inr ⟨e,by unfold leading; omega,w⟩)
    · exact Or.inr ⟨by omega,w,by unfold DoubleTriple; omega⟩

theorem mixed_five_cell (hq : IsPrimitiveRoot q 14) (ht : 5 ≤ t) (U V : Side) :
    mixedCell q 5 t (U,V)=firstCase q t U V+secondCase q t U V := by
  rw [first_at q ht,second_at]
  unfold mixedCell
  by_cases f : First t U V
  · obtain ⟨win,no⟩ := first_window ht f
    unfold InWindow at win
    unfold First at f
    unfold Second at no
    rw [ite_eq_left win,ite_eq_left f,ite_eq_right no,add_zero]
  have nf := f
  unfold First at nf
  rw [ite_eq_right nf,zero_add]
  by_cases s : Second t U V
  · have w := second_window s
    unfold InWindow at w
    unfold Second at s
    rw [ite_eq_left w,ite_eq_left s]
  have ns := s
  unfold Second at ns
  rw [ite_eq_right ns]
  by_cases w : InWindow t U V
  · have nd : ¬ actual q (U,V)<5 := fun d => s ((layout hq ht w d).resolve_left f)
    unfold InWindow at w
    rw [ite_eq_left w]
    have e : defect (actual q) (U,V)=0 := by
      change min U.card V.card-actual q (U,V)=0
      rw [w.1,w.2.1,min_eq_left ht]
      omega
    rw [e,Nat.cast_zero]
  · unfold InWindow at w
    rw [ite_eq_right w]

/-- Predicted mixed defect mass for the width-five calculation. -/
def mixedMass (t : ℕ) :=
  stageMass t + (if t=5 then stageMass 5 else 0) + (if t=6 then 17542 else 0)

theorem mixed_five (hq : IsPrimitiveRoot q 14) (ht : 5 ≤ t) :
    mixed q 5 t=mixedMass t := by
  calc
    _ = ∑ p : Masks, (firstCase q t p.1 p.2 + secondCase q t p.1 p.2) := by
      refine Finset.sum_congr rfl ?_
      rintro ⟨U,V⟩ _
      exact mixed_five_cell hq ht U V
    _ = _ := by rw [Finset.sum_add_distrib,first_sum hq ht,second_sum hq,mixedMass]

end RF.T41.Fourteen.Rows.Five

namespace RF.T41.Fourteen.Rows
open Five

theorem mixed_strip_five {q : ℂ} (hq : IsPrimitiveRoot q 14) : mixedStrip q 5=174440 := by
  calc
    _ = ∑ d ∈ Finset.range 5, weight 5 (5+d) * mixedMass (5+d) := by
      unfold mixedStrip
      refine Finset.sum_congr rfl ?_
      intro d _
      rw [mixed_five hq (by omega : 5 ≤ 5+d)]
    _ = _ := by norm_num [mixedMass,stageMass,weight,Finset.sum_range_succ,Nat.choose]

theorem strip_five {q : ℂ} (hq : IsPrimitiveRoot q 14) : strip q 5=247520 := by
  rw [separate_strip hq 5 (by decide) (by decide),pure_five,mixed_strip_five hq]
  norm_num

theorem through_five {q : ℂ} (hq : IsPrimitiveRoot q 14) :
    labelled q = -10098928 + strip q 6 + strip q 7 := by
  rw [through_four hq,strip_five hq]
  ring

theorem mixed_after_five {q : ℂ} (hq : IsPrimitiveRoot q 14) :
    labelled q = -10010392 + mixedStrip q 6 + mixedStrip q 7 := by
  rw [mixed_after_four hq,mixed_strip_five hq]
  ring

end RF.T41.Fourteen.Rows
