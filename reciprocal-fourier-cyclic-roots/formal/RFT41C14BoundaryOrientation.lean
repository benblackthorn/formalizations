module

public import RFT41C14BoundaryLists

public section

/- a,b are actual bits on the respective shores. Absorb the
   COLUMN bit b into the short source coefficients. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable {q : ℂ}

variable {U V : Mask} {d x : Axis}

/-- Optional sign reversal of a residue. -/
@[expose] def bend (b : Bool) (y : Slice) := if b then -y else y

theorem image_neg (q : ℂ) (y : Slice) (t : K) : image q (-y) t = -image q y t := by
  simp [image,Finset.sum_neg_distrib]

theorem Live.normal (h : Live q U V d x) (hq : IsPrimitiveRoot q 14)
    (a b : Bool) (t : K) :
    (t ∈ layer V b →
      image q (part d a) t + image q (bend b (part d (!a))) t = 0) ∧
    (t ∈ layer V (!b) →
      image q (part d a) t - image q (bend b (part d (!a))) t = 0) := by
  have e (ht : t ∈ layer V false) :
      image q (part d false) t + image q (part d true) t = 0 := by
    rw [← even_read hq]
    exact Classical.byContradiction fun z => (h.left _).mp z ((mem_layer _ _ _).mp ht)
  have o (ht : t ∈ layer V true) :
      image q (part d false) t - image q (part d true) t = 0 := by
    rw [← odd_read hq]
    exact Classical.byContradiction fun z => (h.left _).mp z ((mem_layer _ _ _).mp ht)
  have e' (ht : t ∈ layer V false) :
      image q (part d true) t + image q (part d false) t = 0 :=
    (add_comm _ _).trans (e ht)
  have o' (ht : t ∈ layer V true) :
      image q (part d true) t - image q (part d false) t = 0 :=
    sub_eq_zero.mpr (sub_eq_zero.mp (o ht)).symm
  cases a <;> cases b
  · exact ⟨e,o⟩
  · constructor
    · intro ht
      change image q (part d false) t + image q (-part d true) t = 0
      rw [image_neg,← sub_eq_add_neg]
      exact o ht
    · intro ht
      change image q (part d false) t - image q (-part d true) t = 0
      rw [image_neg,sub_neg_eq_add]
      exact e ht
  · exact ⟨e',o'⟩
  · constructor
    · intro ht
      change image q (part d true) t + image q (-part d false) t = 0
      rw [image_neg,← sub_eq_add_neg]
      exact o' ht
    · intro ht
      change image q (part d true) t - image q (-part d false) t = 0
      rw [image_neg,sub_neg_eq_add]
      exact e' ht

theorem Frame.mismatch (h : Frame q U V d x) (hq : IsPrimitiveRoot q 14)
    (a b : Bool) (ls : (layer U (!a)).card ≤ (layer U a).card)
    (long : (layer U a).card ≤ (layer V b).card)
    (short : (layer U (!a)).card ≤ (layer V (!b)).card) : False := by
  have z := Paired.enough hq (layer U a) (layer U (!a)) (layer V b) (layer V (!b))
    (part d a) (bend b (part d (!a))) ls long short (h.toLive.hidden a)
    (fun t ht => by cases b <;> simp [bend,h.toLive.hidden (!a) t ht])
    (fun t => (h.toLive.normal hq a b t).1)
    (fun t => (h.toLive.normal hq a b t).2)
  exact h.mixed hq a z.1

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
