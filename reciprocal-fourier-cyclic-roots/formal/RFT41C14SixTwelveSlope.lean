module

public import RFT41C14SixTwelveSix

public section

/- The same slope acts on both strict pairs. This is a necessary statement, not a converse from
a residue equation. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton RF.T41.Fourteen.Rows.Four
open RF.T41.Fourteen.Rows.Capacity

variable {q : ℂ} {X Y M N : Finset I} {h a b c d x y z w i j k : I}

theorem doubled_slope12 (hq : IsPrimitiveRoot q 14)
    (both : X ∩ Y={h}) (dim : (X ∪ Y).card=M.card+1) (m4 : M.card=4)
    (wx : Wing12 X h z w) (wy : Wing12 Y h x y) (r : Axis12 M N c d)
    (v : Void12 (X ∪ Y) h a b) (u : Omit12 M c i j k)
    (sol : Signed (-q) X Y M N) :
    ∃ l : I, l≠0 ∧ Omit12 M c 0 l (-l) ∧ x+y=z+w ∧
      (2*d^2+l^2)*(x+y)=l^2*(a+b) := by
  have hp := seven_root hq
  have e := (line12 hq both dim wy r v u).mp sol
  obtain ⟨l,nl,om⟩ := center_omit12 m4 r u (center_guard12 hp wy r v u e)
  have sy := row_slope12 hp wy r v om nl ((line12 hq both dim wy r v om).mp sol)
  have rev : Signed (-q) Y X M N := flip_rows _ _ _ _ _ sol
  have joint : Y ∩ X={h} := by rw [Finset.inter_comm,both]
  have room : (Y ∪ X).card=M.card+1 := by rw [Finset.union_comm,dim]
  have holes : Void12 (Y ∪ X) h a b := by rw [Finset.union_comm]; exact v
  have sx := row_slope12 hp wx r holes om nl ((line12 hq joint room wx r holes om).mp rev)
  exact ⟨l,nl,om,mul_left_cancel₀ (slope_unit12 r.nd nl) (sy.trans sx.symm),sy⟩

end RF.T41.Fourteen.Rows.Six
