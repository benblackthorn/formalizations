module

public import RFT41C14FourFibre

public section

/- Literal sides are never quotiented by a parity choice. The only two-to-one reduction was the
free pointed orientation of a dyad at fixed total in FourFibre. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Four
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open scoped Classical

/-- Indicator of two pairs with identical residues. -/
def unison (U : Side) := tag (Quad U ∧ Same U)
/-- Indicator of distinct pairs with the same residue sum. -/
def separateDyads (U : Side) := tag (Quad U ∧ ¬ Same U ∧ Common U)
/-- Indicator of the prescribed wing size and parity. -/
@[expose] def wide (t : ℕ) (e : Bool) (V : Side) := tag (Wing t e V)
/-- Indicator of a wing with a marked central position. -/
def central (t : ℕ) (e : Bool) (V : Side) := tag (Wing t e V ∧ Pointed e V)

theorem via_sides (e : Bool) (f : Side → ℤ) :
    (∑ U : Side, f U) = ∑ X : Finset I, ∑ Y : Finset I, f (glue e X Y) := by
  rw [← Equiv.sum_comp (sideEquiv e).symm f,Fintype.sum_prod_type]
  rfl

theorem width_glue (e : Bool) (X Y : Finset I) :
    width (glue e X Y) e=X.card ∧ width (glue e X Y) (!e)=Y.card := by
  rw [← keys_card,← keys_card,glue_bit,glue_other]
  exact ⟨rfl,rfl⟩

private theorem quad_glue (X Y : Finset I) :
    Quad (glue false X Y) ↔ X.card=2 ∧ Y.card=2 := by
  have hu : width (glue false X Y) true=Y.card := (width_glue false X Y).2
  rw [Quad,(width_glue false X Y).1,hu]

theorem unison_count : (∑ U : Side, unison U)=21 := by
  have cell (X Y : Finset I) : unison (glue false X Y) = tag (X.card=2 ∧ Y=X) := by
    apply same_tag
    have y : keys (glue false X Y) true=Y := glue_other false X Y
    rw [quad_glue,Same,glue_bit,y]
    constructor
    · rintro ⟨⟨hx,_⟩,eq⟩
      exact ⟨hx,eq.symm⟩
    · rintro ⟨hx,rfl⟩
      exact ⟨⟨hx,hx⟩,rfl⟩
  rw [via_sides false]
  simp_rw [cell,tag_index]
  rw [size_sum]
  norm_num [Nat.choose]

private theorem total_count : (∑ U : Side, tag (Quad U ∧ Common U))=63 := by
  have cell (X Y : Finset I) : tag (Quad (glue false X Y) ∧ Common (glue false X Y)) =
      tag (X.card=2) * tag (Y.card=2 ∧ total Y=total X) := by
    rw [← tag_and]
    apply same_tag
    have y : keys (glue false X Y) true=Y := glue_other false X Y
    rw [quad_glue,Common,glue_bit,y]
    exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.symm⟩,
      fun h => ⟨⟨h.1,h.2.1⟩,h.2.2.symm⟩⟩
  rw [via_sides false]
  simp_rw [cell,← Finset.mul_sum,dyad_count]
  rw [← Finset.sum_mul,size_sum]
  norm_num [Nat.choose]

theorem separate_count : (∑ U : Side, separateDyads U)=42 := by
  have cell (U : Side) : separateDyads U = tag (Quad U ∧ Common U) - unison U := by
    by_cases h : Same U
    · have c : Common U := congrArg total h
      simp [separateDyads,unison,h,c,tag]
    · simp [separateDyads,unison,h,tag]
  simp_rw [cell]
  rw [Finset.sum_sub_distrib,total_count,unison_count]
  norm_num

theorem wide_count {t : ℕ} (ht : 4 ≤ t) (e : Bool) :
    (∑ V : Side, wide t e V)=((7 : ℕ).choose (t-1) : ℤ)*7 := by
  have cell (X Y : Finset I) : wide t e (glue e X Y) =
      tag (X.card=t-1) * tag (Y.card=1) := by
    rw [← tag_and]
    apply same_tag
    rw [Wing,glue_sum,(width_glue e X Y).2]
    omega
  rw [via_sides e]
  simp_rw [cell,← Finset.mul_sum]
  rw [← Finset.sum_mul,size_sum,size_sum]
  rw [show ((7 : ℕ).choose 1 : ℤ)=7 by norm_num [Nat.choose]]

theorem central_count (t : ℕ) (e : Bool) :
    (∑ V : Side, central t e V) = if t=4 then 21 else 0 := by
  have cell (M N : Finset I) :
      central t e (glue e M N) = tag (t=4 ∧ Marked M N) := by
    apply same_tag
    rw [Wing,glue_sum,(width_glue e M N).2,Pointed,glue_bit,glue_other]
    constructor
    · rintro ⟨⟨sum,_⟩,h⟩
      exact ⟨by rw [← sum,h.1,h.2.1],h⟩
    · rintro ⟨sz,h⟩
      exact ⟨⟨by rw [h.1,h.2.1,sz],h.2.1⟩,h⟩
  rw [via_sides e]
  simp_rw [cell,tag_and (t=4),← Finset.mul_sum]
  rw [pointed_count]
  by_cases h : t=4 <;> simp [tag,h]

/-- Witnesses with equal row dyads and centered long triples are
assigned to the first summand only. -/
theorem disjoint_arm (t : ℕ) (e : Bool) (U V : Side) :
    arm t e U V = unison U * wide t e V + separateDyads U * central t e V := by
  by_cases q : Quad U
  · by_cases w : Wing t e V
    · by_cases h : Same U
      · simp [arm,unison,wide,separateDyads,central,tag,q,w,h]
      · by_cases c : Common U <;> simp [arm,unison,wide,separateDyads,central,tag,q,w,h,c]
    · simp [arm,unison,wide,separateDyads,central,tag,w]
  · simp [arm,unison,wide,separateDyads,central,tag,q]

theorem arm_sum {t : ℕ} (ht : 4 ≤ t) (e : Bool) :
    (∑ p : Masks, arm t e p.1 p.2) =
      21 * (((7 : ℕ).choose (t-1) : ℤ) * 7) + 42 * (if t=4 then 21 else 0) := by
  simp_rw [disjoint_arm]
  rw [Finset.sum_add_distrib,outer_sum unison (wide t e),
      outer_sum separateDyads (central t e),unison_count,separate_count,
      wide_count ht,central_count]

/-- Predicted width-four contribution including both wing orientations. -/
def frontMass (t : ℕ) : ℤ :=
  2 * (21 * (((7 : ℕ).choose (t-1) : ℤ) * 7) + 42 * (if t=4 then 21 else 0))

theorem fronts_sum {t : ℕ} (ht : 4 ≤ t) :
    (∑ p : Masks, fronts t p.1 p.2) = frontMass t := by
  unfold fronts frontMass
  rw [Finset.sum_add_distrib,arm_sum ht false,arm_sum ht true,two_mul]

private theorem reverse_square :
    (∑ p : Masks, fronts 4 p.2 p.1) = frontMass 4 := by
  rw [← fronts_sum (le_refl 4),Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_comm]

theorem mixed_four {q : ℂ} (hq : IsPrimitiveRoot q 14) {t : ℕ} (ht : 4 ≤ t) :
    mixed q 4 t = frontMass t + (if t=4 then frontMass 4 else 0) := by
  calc
    _ = ∑ p : Masks, (fronts t p.1 p.2 + (if t=4 then fronts 4 p.2 p.1 else 0)) := by
      refine Finset.sum_congr rfl ?_
      rintro ⟨U,V⟩ _
      exact mixed_four_cell hq ht U V
    _ = _ := by
      rw [Finset.sum_add_distrib,fronts_sum ht]
      by_cases h : t=4
      · simp only [ite_eq_left h,reverse_square]
      · simp [h]

end RF.T41.Fourteen.Rows.Four

namespace RF.T41.Fourteen.Rows
open Four

/-- t=4,...,10. In particular k=7 (t=8) contributes a nonempty
full-parity-long wing, and neither the t=9 nor t=10 term is assumed. -/
theorem mixed_strip_four {q : ℂ} (hq : IsPrimitiveRoot q 14) : mixedStrip q 4=24696 := by
  calc
    _ = ∑ d ∈ Finset.range 7, weight 4 (4+d) *
      (frontMass (4+d) + (if 4+d=4 then frontMass 4 else 0)) := by
      unfold mixedStrip
      refine Finset.sum_congr rfl ?_
      intro d _
      rw [mixed_four hq (by omega : 4 ≤ 4+d)]
    _ = _ := by norm_num [frontMass,weight,Finset.sum_range_succ,Nat.choose]

theorem strip_four {q : ℂ} (hq : IsPrimitiveRoot q 14) : strip q 4=49616 := by
  rw [separate_strip hq 4 (by decide) (by decide),pure_four,mixed_strip_four hq]
  norm_num

theorem through_four {q : ℂ} (hq : IsPrimitiveRoot q 14) :
    labelled q = -10346448 + strip q 5 + strip q 6 + strip q 7 := by
  rw [through_three hq,strip_four hq]
  ring

theorem mixed_after_four {q : ℂ} (hq : IsPrimitiveRoot q 14) :
    labelled q = -10184832 + mixedStrip q 5 + mixedStrip q 6 + mixedStrip q 7 := by
  rw [through_pure hq,mixed_strip_four hq]
  ring

end RF.T41.Fourteen.Rows
