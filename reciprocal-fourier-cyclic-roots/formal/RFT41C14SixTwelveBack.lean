module

public import RFT41C14SixTwelveCancel

public section

/- Return each shape to the two signed input slots at the shared key and the original two
repeated target constraints. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton RF.T41.Fourteen.Rows.Four
open RF.T41.Fourteen.Rows.Capacity

variable {q : ℂ} {X Y M N : Finset I} {h A : I}

theorem opposite_back12 (hq : IsPrimitiveRoot q 14)
    (x3 : X.card=3) (y3 : Y.card=3) (p5 : (X ∪ Y).card=5)
    (m4 : M.card=4) (sub : N ⊆ M)
    (w : Opposite12 X Y) (scale : Scale12 M N 2 ∨ Scale12 M N 4) :
    Signed (-q) X Y M N := by
  obtain ⟨h,both,tx,ty⟩ := w
  obtain ⟨z,w,wx⟩ := wing_exists x3 (at_joint both).1
  obtain ⟨x,y,wy⟩ := wing_exists y3 (at_joint both).2
  have sx : z+w=0 := by linear_combination tx - wx.total
  have sy : x+y=0 := by linear_combination ty - wy.total
  have some_scale : ∃ u : I, u≠0 ∧ Scale12 M N u := by
    rcases scale with e|e
    · exact ⟨2,by decide,e⟩
    · exact ⟨4,by decide,e⟩
  obtain ⟨u,nu,sc⟩ := some_scale
  obtain ⟨c,d,r,o⟩ := scale_recover12 sub nu sc
  obtain ⟨a,b,_,_,_,v,_⟩ := relative_frame p5 m4 h c
  have dim : (X ∪ Y).card=M.card+1 := by rw [p5,m4]
  exact (line12 hq both dim wy r v o).mpr
    (opposite_cancel12 (-q) (u*d) d (opposite_holes12 wx wy sx sy v) sy)

theorem skew_oriented12 (hq : IsPrimitiveRoot q 14)
    (u1 : (X ∩ Y).card=1) (p5 : (X ∪ Y).card=5)
    (m4 : M.card=4) (sub : N ⊆ M) (na : A≠0)
    (plus : Y={h,h+A,h+2*A}) (minus : X={h,h-3*A,h-A})
    (sc : Scale12 M N 2) : Signed (-q) X Y M N := by
  have joint : h ∈ X ∩ Y := by rw [plus,minus]; simp
  obtain ⟨t,et⟩ := Finset.card_eq_one.mp u1
  rw [et,Finset.mem_singleton] at joint
  have both : X ∩ Y={h} := by rw [et,joint]
  have n2 := mul_ne_zero (show (2:I)≠0 by decide) na
  have n3 := mul_ne_zero (show (3:I)≠0 by decide) na
  have wy : Wing12 Y h A (2*A) :=
    ⟨plus,na,n2,fun e => na (by linear_combination -e)⟩
  have wx : Wing12 X h (-(3*A)) (-A) := by
    refine ⟨?_,neg_ne_zero.mpr n3,neg_ne_zero.mpr na,fun e => n2 ?_⟩
    · rw [minus,show h+ -(3*A)=h-3*A by ring,show h+ -A=h-A by ring]
    · linear_combination -e
  have seven : (7:I)=0 := by decide
  have sx : -(3*A)+ -A=3*A := by linear_combination (-A)*seven
  have sy : A+2*A=3*A := by ring
  obtain ⟨c,d,r,o⟩ := scale_recover12 sub (show (2:I)≠0 by decide) sc
  obtain ⟨a,b,_,_,_,v,_⟩ := relative_frame p5 m4 h c
  have holes := skew_void12 v (skew_holes12 wx wy sx sy v n3) (A := A) rfl
  have dim : (X ∪ Y).card=M.card+1 := by rw [p5,m4]
  exact (line12 hq both dim wy r holes o).mpr (skew_cancel12 (seven_root hq) A d)

theorem shape12_iff (hq : IsPrimitiveRoot q 14)
    (x3 : X.card=3) (y3 : Y.card=3) (u1 : (X ∩ Y).card=1)
    (m4 : M.card=4) (n2 : N.card=2) (v2 : (M ∩ N).card=2) :
    Signed (-q) X Y M N ↔ Shape12 X Y M N := by
  refine ⟨need_shape12 hq x3 y3 u1 m4 n2 v2,?_⟩
  have p5 : (X ∪ Y).card=5 := single_union (by rw [x3,y3]) u1
  have sub := double_target n2 v2
  rintro (⟨opp,scale⟩|⟨⟨h,A,na,wing⟩,sc⟩)
  · exact opposite_back12 hq x3 y3 p5 m4 sub opp scale
  rcases wing with ⟨plus,minus⟩|⟨plus,minus⟩
  · have rev : Signed (-q) Y X M N := skew_oriented12 hq
      (by rw [Finset.inter_comm,u1]) (by rw [Finset.union_comm,p5]) m4 sub na plus minus sc
    exact flip_rows _ _ _ _ _ rev
  · exact skew_oriented12 hq u1 p5 m4 sub na plus minus sc

end RF.T41.Fourteen.Rows.Six
