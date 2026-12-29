module

public import RFT41C14SixTwelveSlope

public section

/- Actual unordered keys inside a bit, ordered bits. Keep the two possible row orientations in
the skew predicate. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton

/-- The two sets share one point and both sums equal three times that point. -/
@[expose] def Opposite12 (X Y : Finset I) : Prop :=
  ∃ h : I, X ∩ Y={h} ∧ (∑ x ∈ X,x)=3*h ∧ (∑ y ∈ Y,y)=3*h

/-- Two translated triples with offsets in the specified asymmetric pattern. -/
@[expose] def Skew12 (X Y : Finset I) : Prop :=
  ∃ h A : I, A≠0 ∧ ((X={h,h+A,h+2*A} ∧ Y={h,h-3*A,h-A}) ∨
    (Y={h,h+A,h+2*A} ∧ X={h,h-3*A,h-A}))

/-- Opposite frequency pair and symmetric triple of holes at the specified scale. -/
@[expose] def Scale12 (M N : Finset I) (l : I) : Prop :=
  ∃ c d : I, d≠0 ∧ N={c+d,c-d} ∧ Mᶜ={c,c+l*d,c-l*d}

/-- Centred or asymmetric triples with the corresponding permitted scales. -/
@[expose] def Shape12 (X Y M N : Finset I) : Prop :=
  (Opposite12 X Y ∧ (Scale12 M N 2 ∨ Scale12 M N 4)) ∨
    (Skew12 X Y ∧ Scale12 M N 2)

variable {M N : Finset I} {c d l u s a b : I}

theorem scale_of_sq12 (r : Axis12 M N c d) (o : Omit12 M c 0 l (-l))
    (sq : l^2=(u*d)^2) : Scale12 M N u := by
  refine ⟨c,d,r.nd,r.pair,?_⟩
  have f : (l-u*d)*(l+u*d)=0 := by linear_combination sq
  rw [o.missing,sub_zero,show c- -l=c+l by ring]
  rcases mul_eq_zero.mp f with e|e
  · rw [sub_eq_zero.mp e]
    ext t
    simp [or_comm]
  · rw [show l= -(u*d) by linear_combination e,
      show c- -(u*d)=c+u*d by ring,show c+ -(u*d)=c-u*d by ring]

theorem scale_both12 (r : Axis12 M N c d) (o : Omit12 M c 0 l (-l))
    (nl : l≠0) : Scale12 M N 2 ∨ Scale12 M N 4 := by
  have live : c-l ∉ M :=
    Finset.mem_compl.mp (show c-l ∈ Mᶜ by rw [o.missing]; simp)
  have ne : l≠d := by
    intro e
    apply live
    apply r.inside
    rw [r.pair,e]
    simp
  have no : l+d≠0 := by
    intro e
    apply live
    apply r.inside
    rw [r.pair,show c-l=c+d by linear_combination -e]
    simp
  have m := square_monic nl r.nd (distinct_sq ne no)
  have seven : (7:I)=0 := by decide
  have f : (l^2-(2*d)^2)*(l^2-(4*d)^2)=0 := by
    linear_combination m + (-3*l^2*d^2+9*d^4)*seven
  rcases mul_eq_zero.mp f with e|e
  · exact .inl (scale_of_sq12 r o (sub_eq_zero.mp e))
  · exact .inr (scale_of_sq12 r o (sub_eq_zero.mp e))

theorem skew_scale12 (r : Axis12 M N c d) (o : Omit12 M c 0 l (-l))
    (ns : s≠0) (eq : s=3*(a+b)) (slope : (2*d^2+l^2)*s=l^2*(a+b)) :
    Scale12 M N 2 := by
  have nz : a+b≠0 := fun e => ns (by rw [eq,e,mul_zero])
  have seven : (7:I)=0 := by decide
  apply scale_of_sq12 r o
  apply mul_right_cancel₀ (mul_ne_zero (show (2:I)≠0 by decide) nz)
  linear_combination slope - (2*d^2+l^2)*eq - (2*d^2*(a+b))*seven

theorem scale_recover12 (sub : N ⊆ M) (nu : u≠0) (scale : Scale12 M N u) :
    ∃ c d, Axis12 M N c d ∧ Omit12 M c 0 (u*d) (-(u*d)) := by
  obtain ⟨c,d,nd,pair,miss⟩ := scale
  have nl := mul_ne_zero nu nd
  refine ⟨c,d,⟨pair,nd,sub⟩,?_,nl.symm,?_,?_⟩
  · rw [miss,sub_zero,show c- -(u*d)=c+u*d by ring]
    ext t
    simp [or_comm]
  · intro e
    exact nl (by linear_combination e)
  · intro e
    apply mul_ne_zero (show (2:I)≠0 by decide) nl
    linear_combination e

end RF.T41.Fourteen.Rows.Six
