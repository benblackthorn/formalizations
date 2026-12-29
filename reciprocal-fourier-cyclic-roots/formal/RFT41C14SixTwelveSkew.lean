module

public import RFT41C14SixTwelveHoles

public section

/- Recover the two skew wings without substituting a physical key for the shared key or the
nonzero signed scale. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton RF.T41.Fourteen.Rows.Four

variable {q : ℂ} {X Y M N : Finset I} {a b h x y z w t A : I}

theorem Wing12.chosen (v : Wing12 Y h x y) (sum : x+y=3*A)
    (mem : h+t ∈ Y) (nt : t≠0) : Y={h,h+t,h+(3*A-t)} := by
  rcases (v.mem t).mp mem with e|e|e
  · exact (nt e).elim
  · rw [v.keys_eq,show 3*A-t=y by linear_combination -sum-e,e]
  · rw [v.keys_eq,show 3*A-t=x by linear_combination -sum-e,e]
    ext k
    simp [or_comm]

theorem Wing12.plus (v : Wing12 Y h x y) (sum : x+y=3*A)
    (mem : h+A ∈ Y) (na : A≠0) :
    Y={h,h+A,h+2*A} ∧ h+(-A) ∉ Y := by
  have form := v.chosen sum mem na
  rw [show 3*A-A=2*A by ring] at form
  refine ⟨form,?_⟩
  rw [form]
  intro e
  rcases Finset.mem_insert.mp e with f|f
  · exact na (by linear_combination -f)
  rcases Finset.mem_insert.mp f with g|g
  · apply mul_ne_zero (show (2:I)≠0 by decide) na
    linear_combination -g
  · have p := Finset.mem_singleton.mp g
    apply mul_ne_zero (show (3:I)≠0 by decide) na
    linear_combination -p

theorem Wing12.minus (v : Wing12 Y h x y) (sum : x+y=3*A)
    (mem : h+(-A) ∈ Y) (na : A≠0) : Y={h,h-3*A,h-A} := by
  have seven : (7:I)=0 := by decide
  rw [v.chosen sum mem (neg_ne_zero.mpr na),show 3*A- -A= -(3*A) by
    linear_combination A*seven,show h+ -A=h-A by ring,show h+ -(3*A)=h-3*A by ring]
  ext k
  simp [or_comm]

theorem skew_wings12 (wx : Wing12 X h z w) (wy : Wing12 Y h x y)
    (sx : z+w=3*A) (sy : x+y=3*A) (v : Void12 (X ∪ Y) h (-(2*A)) (3*A))
    (na : A≠0) : Skew12 X Y := by
  have plus : h+A ∈ X ∪ Y := by
    by_contra off
    rcases (v.mem A).mp off with e|e
    · apply mul_ne_zero (show (3:I)≠0 by decide) na
      linear_combination e
    · apply mul_ne_zero (show (2:I)≠0 by decide) na
      linear_combination -e
  have minus : h+(-A) ∈ X ∪ Y := by
    by_contra off
    rcases (v.mem (-A)).mp off with e|e
    · exact na (by linear_combination e)
    · apply mul_ne_zero (show (4:I)≠0 by decide) na
      linear_combination -e
  refine ⟨h,A,na,?_⟩
  rcases Finset.mem_union.mp plus with f|f
  · obtain ⟨form,no⟩ := wx.plus sx f na
    exact .inl ⟨form,wy.minus sy ((Finset.mem_union.mp minus).resolve_left no) na⟩
  · obtain ⟨form,no⟩ := wy.plus sy f na
    exact .inr ⟨form,wx.minus sx ((Finset.mem_union.mp minus).resolve_right no) na⟩

theorem need_shape12 (hq : IsPrimitiveRoot q 14)
    (x3 : X.card=3) (y3 : Y.card=3) (u1 : (X ∩ Y).card=1)
    (m4 : M.card=4) (n2 : N.card=2) (v2 : (M ∩ N).card=2)
    (sol : Signed (-q) X Y M N) : Shape12 X Y M N := by
  obtain ⟨h,both⟩ := Finset.card_eq_one.mp u1
  have p5 : (X ∪ Y).card=5 := single_union (by rw [x3,y3]) u1
  have dim : (X ∪ Y).card=M.card+1 := by rw [p5,m4]
  obtain ⟨z,w,wx⟩ := wing_exists x3 (at_joint both).1
  obtain ⟨x,y,wy⟩ := wing_exists y3 (at_joint both).2
  obtain ⟨c,d,r⟩ := axis_exists n2 v2
  obtain ⟨a,b,i,j,k,v,u⟩ := relative_frame p5 m4 h c
  obtain ⟨l,nl,o,e,slope⟩ := doubled_slope12 hq both dim m4 wx wy r v u sol
  by_cases ns : x+y=0
  · exact .inl ⟨⟨h,both,by rw [wx.total,← e,ns,add_zero],
      by rw [wy.total,ns,add_zero]⟩,scale_both12 r o nl⟩
  · have hs := skew_holes12 wx wy e.symm rfl v ns
    have eq := skew_sum12 hs
    have na : a+b≠0 := fun f => ns (by rw [eq,f,mul_zero])
    exact .inr ⟨skew_wings12 wx wy (e.symm.trans eq) eq
      (skew_void12 v hs eq) na,skew_scale12 r o ns eq slope⟩

end RF.T41.Fourteen.Rows.Six
