module

public import RFT41C14SixTwelveShape

public section

/- Reflect the two strict pairs inside their actual input bits. The shared key is not moved or
discarded. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton

variable {X Y : Finset I} {a b h x y z w s t A : I}

theorem Wing12.no_sum (v : Wing12 Y h x y) (ns : s≠0) (sum : x+y=s) :
    h+s ∉ Y := by
  intro e
  rcases (v.mem s).mp e with f|f|f
  · exact ns f
  · exact v.ny (by linear_combination sum + f)
  · exact v.nx (by linear_combination sum + f)

theorem Wing12.flip_off (v : Wing12 Y h x y) (sum : x+y=s)
    (off : h+t ∉ Y) (st : s≠t) : h+(s-t) ∉ Y := by
  intro e
  rcases (v.mem (s-t)).mp e with f|f|f
  · exact st (sub_eq_zero.mp f)
  · exact off ((v.mem t).mpr (.inr (.inr (by linear_combination -sum-f))))
  · exact off ((v.mem t).mpr (.inr (.inl (by linear_combination -sum-f))))

theorem flip_hole12 (wx : Wing12 X h z w) (wy : Wing12 Y h x y)
    (sx : z+w=s) (sy : x+y=s) (v : Void12 (X ∪ Y) h a b)
    (mem : t=a ∨ t=b) (st : s≠t) : s-t=a ∨ s-t=b := by
  have off := (v.mem t).mpr mem
  apply (v.mem _).mp
  intro e
  rcases Finset.mem_union.mp e with f|f
  · exact wx.flip_off sx (fun u => off (Finset.mem_union.mpr (.inl u))) st f
  · exact wy.flip_off sy (fun u => off (Finset.mem_union.mpr (.inr u))) st f

theorem hole_not_zero12 (wy : Wing12 Y h x y)
    (v : Void12 (X ∪ Y) h a b) (mem : t=a ∨ t=b) : t≠0 :=
  fun e => (v.mem t).mpr mem (Finset.mem_union.mpr (.inr ((wy.mem t).mpr (.inl e))))

theorem opposite_holes12 (wx : Wing12 X h z w) (wy : Wing12 Y h x y)
    (sx : z+w=0) (sy : x+y=0) (v : Void12 (X ∪ Y) h a b) : a+b=0 := by
  have na : a≠0 := hole_not_zero12 wy v (.inl rfl)
  rcases flip_hole12 wx wy sx sy v (.inl rfl) na.symm with e|e
  · apply False.elim
    apply mul_ne_zero (show (2:I)≠0 by decide) na
    linear_combination -e
  · linear_combination -e

theorem skew_holes12 (wx : Wing12 X h z w) (wy : Wing12 Y h x y)
    (sx : z+w=s) (sy : x+y=s) (v : Void12 (X ∪ Y) h a b)
    (ns : s≠0) : (a=s ∧ b+b=s) ∨ (b=s ∧ a+a=s) := by
  have off : h+s ∉ X ∪ Y := by
    intro e
    exact (Finset.mem_union.mp e).elim (wx.no_sum ns sx) (wy.no_sum ns sy)
  rcases (v.mem s).mp off with ea|eb
  · have sb : s≠b := fun e => v.ab (ea.symm.trans e)
    rcases flip_hole12 wx wy sx sy v (.inr rfl) sb with f|f
    · exact (hole_not_zero12 wy v (t:=b) (.inr rfl) (by linear_combination ea-f)).elim
    · exact .inl ⟨ea.symm,by linear_combination -f⟩
  · have sa : s≠a := fun e => v.ab (e.symm.trans eb)
    rcases flip_hole12 wx wy sx sy v (.inl rfl) sa with f|f
    · exact .inr ⟨eb.symm,by linear_combination -f⟩
    · exact (hole_not_zero12 wy v (t:=a) (.inl rfl) (by linear_combination eb-f)).elim

theorem skew_sum12 (hs : (a=s ∧ b+b=s) ∨ (b=s ∧ a+a=s)) : s=3*(a+b) := by
  have seven : (7:I)=0 := by decide
  rcases hs with ⟨e,f⟩|⟨e,f⟩
  · linear_combination -3*e + 2*f - b*seven
  · linear_combination -3*e + 2*f - a*seven

theorem skew_void12 (v : Void12 (X ∪ Y) h a b)
    (hs : (a=s ∧ b+b=s) ∨ (b=s ∧ a+a=s)) (eq : s=3*A) :
    Void12 (X ∪ Y) h (-(2*A)) (3*A) := by
  have other (u : I) (eu : u+u=s) : u= -(2*A) := by
    have seven : (7:I)=0 := by decide
    apply mul_left_cancel₀ (show (2:I)≠0 by decide)
    linear_combination eu + eq + A*seven
  rcases hs with ⟨e,f⟩|⟨e,f⟩
  · have ea := e.trans eq
    have eb := other b f
    refine ⟨?_,fun q => v.ab (ea.trans (q.symm.trans eb.symm))⟩
    rw [v.holes,ea,eb]
    ext t
    simp [or_comm]
  · have eb := e.trans eq
    have ea := other a f
    exact ⟨by rw [v.holes,ea,eb],fun q => v.ab (ea.trans (q.trans eb.symm))⟩

end RF.T41.Fourteen.Rows.Six
