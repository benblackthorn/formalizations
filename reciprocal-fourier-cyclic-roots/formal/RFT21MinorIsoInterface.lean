module

public import RFT21MinorCutInterface

public section

/- The equivalences are on the coordinate algebras, including
   nilpotent extensions. The zero mark was never inverted. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Minor
open scoped BigOperators Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Universal
variable {V : Submodule ℂ (ι → ℂ)} {o e : ι} {w : ι → ℂ}
variable (b : Bool) (ne : e ≠ o)

private theorem cut_forward (col : spike e ∉ V) (hit : ∃ v : V, v.val e ≠ 0)
    (we : w e = 0) :
    ∃ E : Cut V o e w b →ₐ[ℂ] Coords (smaller e V b) (anchor ne) (trim e w),
      (∀ k : Rest e, E (push V o e w b (x V o w k.val)) =
        x (smaller e V b) (anchor ne) (trim e w) k) ∧
      (∀ k : Rest e, E (push V o e w b (d V o w k.val)) =
        d (smaller e V b) (anchor ne) (trim e w) k) := by
  let D := smaller e V b
  let a := anchor ne
  let u := trim e w
  let Q := Coords D a u
  let j := push V o e w b
  obtain ⟨l,r,t,killed,lx,rd⟩ := restore_graph b ne col hit we (Universal.rows D a u)
  let p : Coords V o w →ₐ[ℂ] Q := lift t
  have kill : p (mark V o e w b) = 0 := by
    rw [mark,mark_map]
    have px : p ∘ x V o w = l := funext (lift_x t)
    have pd : p ∘ d V o w = r := funext (lift_d t)
    rw [px,pd]
    exact killed
  obtain ⟨f,hf⟩ := Residual.extendHom (cut V o e w b) p (Residual.principal _ p kill)
  have fx (k : Rest e) : f (j (x V o w k.val)) = x D a u k :=
    (hf _).trans ((lift_x t k.val).trans (congrFun lx k))
  have fd (k : Rest e) : f (j (d V o w k.val)) = d D a u k :=
    (hf _).trans ((lift_d t k.val).trans (congrFun rd k))
  exact ⟨f, fx, fd⟩

private theorem cut_backward :
    ∃ E : Coords (smaller e V b) (anchor ne) (trim e w) →ₐ[ℂ] Cut V o e w b,
      (∀ k : Rest e, E (x (smaller e V b) (anchor ne) (trim e w) k) =
        push V o e w b (x V o w k.val)) ∧
      (∀ k : Rest e, E (d (smaller e V b) (anchor ne) (trim e w) k) =
        push V o e w b (d V o w k.val)) := by
  let D := smaller e V b
  let a := anchor ne
  let u := trim e w
  let Q := Coords D a u
  let j := push V o e w b
  have h := project_graph (R := Cut V o e w b) b ne
    (image_graph (R := Cut V o e w b) j) (cut_zero V o e w b)
  let g : Q →ₐ[ℂ] Cut V o e w b := lift (R := Cut V o e w b) h
  have gx (k : Rest e) : g (x D a u k) = j (x V o w k.val) := lift_x h k
  have gd (k : Rest e) : g (d D a u k) = j (d V o w k.val) := lift_d h k
  exact ⟨g, gx, gd⟩

theorem cut_equivalence (col : spike e ∉ V) (hit : ∃ v : V, v.val e ≠ 0)
    (we : w e = 0) :
    ∃ E : Cut V o e w b ≃ₐ[ℂ] Coords (smaller e V b) (anchor ne) (trim e w),
      (∀ k : Rest e, E (push V o e w b (x V o w k.val)) =
        x (smaller e V b) (anchor ne) (trim e w) k) ∧
      (∀ k : Rest e, E (push V o e w b (d V o w k.val)) =
        d (smaller e V b) (anchor ne) (trim e w) k) := by
  let D := smaller e V b
  let a := anchor ne
  let u := trim e w
  let Q := Coords D a u
  let j := push V o e w b
  obtain ⟨g, gx, gd⟩ := cut_backward b ne (V := V) (w := w)
  obtain ⟨f, fx, fd⟩ := cut_forward b ne col hit we
  have back : f.comp g = AlgHom.id ℂ Q := by
    apply Universal.same
    · exact fun c => (f.comp g).commutes c
    · intro k
      change f (g (x D a u k)) = x D a u k
      rw [gx,fx]
    · intro k
      change f (g (d D a u k)) = d D a u k
      rw [gd,fd]
  have forth : g.comp f = AlgHom.id ℂ (Cut V o e w b) := by
    refine cut_ext (o := o) (w := w) (b := b) (R := Cut V o e w b) col hit
      (g.comp f) (AlgHom.id ℂ _) ?_ ?_
    · intro k
      change g (f (j (x V o w k.val))) = j (x V o w k.val)
      rw [fx,gx]
    · intro k
      change g (f (j (d V o w k.val))) = j (d V o w k.val)
      rw [fd,gd]
  exact ⟨AlgEquiv.ofAlgHom f g back forth,fx,fd⟩

end Deletion.Minor
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
