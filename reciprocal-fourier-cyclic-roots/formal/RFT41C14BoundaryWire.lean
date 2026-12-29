module

public import RFT41C14BoundaryCross

public section

/- Simultaneous signed row and column systems, with the reverses
   recording the required NONZERO tests at unselected labels. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable {q : ℂ}

/-- Four slice supports and the zero sets of their Fourier sums and differences. -/
structure Wire (q : ℂ) (M N Y Z : Layer) (w v l s : Slice) : Prop where
  long : ∀ i, w i ≠ 0 ↔ i ∈ M
  short : ∀ i, v i ≠ 0 ↔ i ∈ N
  front : ∀ i, l i ≠ 0 ↔ i ∈ Y
  back : ∀ i, s i ≠ 0 ↔ i ∈ Z
  plus : ∀ t, t ∈ Y ↔ image q w t + image q v t = 0
  minus : ∀ t, t ∈ Z ↔ image q w t - image q v t = 0
  wide : ∀ i, i ∈ M ↔ image q (l+s) i = 0
  slim : ∀ i, i ∈ N ↔ image q (l-s) i = 0

variable {U V : Mask} {d x : Axis}

theorem Live.reverse (h : Live q U V d x) (hq : IsPrimitiveRoot q 14)
    (a b : Bool) (t : K) :
    (t ∈ layer V b ↔
      image q (part d a) t + image q (bend b (part d (!a))) t = 0) ∧
    (t ∈ layer V (!b) ↔
      image q (part d a) t - image q (bend b (part d (!a))) t = 0) := by
  have row (r : Bool) : t ∈ layer V r ↔ read q d (label r t) = 0 := by
    rw [mem_layer]
    constructor
    · exact fun hit => Classical.byContradiction fun nz => (h.left _).mp nz hit
    · exact fun z => Classical.byContradiction fun miss => (h.left _).mpr miss z
  have e := row false
  have o := row true
  rw [even_read hq] at e
  rw [odd_read hq] at o
  have e' : t ∈ layer V false ↔ image q (part d true) t + image q (part d false) t = 0 := by
    rw [e,add_comm]
  have o' : t ∈ layer V true ↔ image q (part d true) t - image q (part d false) t = 0 := by
    rw [o,sub_eq_zero,sub_eq_zero,eq_comm]
  cases a <;> cases b
  · exact ⟨e,o⟩
  · change (t ∈ layer V true ↔ image q (part d false) t +
        image q (-part d true) t = 0) ∧
        (t ∈ layer V false ↔ image q (part d false) t -
        image q (-part d true) t = 0)
    rw [image_neg,← sub_eq_add_neg,sub_neg_eq_add]
    exact ⟨o,e⟩
  · exact ⟨e',o'⟩
  · change (t ∈ layer V true ↔ image q (part d true) t +
        image q (-part d false) t = 0) ∧
        (t ∈ layer V false ↔ image q (part d true) t -
        image q (-part d false) t = 0)
    rw [image_neg,← sub_eq_add_neg,sub_neg_eq_add]
    exact ⟨o',e'⟩

theorem Live.wire (h : Live q U V d x) (hq : IsPrimitiveRoot q 14) (a b : Bool) :
    Wire q (layer U a) (layer U (!a)) (layer V b) (layer V (!b))
      (part d a) (bend b (part d (!a))) (part x b) (bend a (part x (!b))) := by
  refine ⟨h.part_at a,?_,h.flip.part_at b,?_,fun t => (h.reverse hq a b t).1,
    fun t => (h.reverse hq a b t).2,?_,?_⟩
  · intro i
    cases b <;> simpa [bend] using h.part_at (!a) i
  · intro i
    cases a <;> simpa [bend] using h.flip.part_at (!b) i
  · intro i
    rw [(h.flip.reverse hq b a i).1]
    simp only [image,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  · intro i
    rw [(h.flip.reverse hq b a i).2]
    simp only [image,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem bit_meet (V : Mask) (b : Bool) :
    layer V b ∩ layer V (!b) = Both V := by
  cases b
  · rfl
  · ext t
    simp [Both,and_comm]

theorem bit_join (V : Mask) (b : Bool) :
    layer V b ∪ layer V (!b) = keys V := by
  cases b
  · rfl
  · ext t
    simp [keys,or_comm]

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
