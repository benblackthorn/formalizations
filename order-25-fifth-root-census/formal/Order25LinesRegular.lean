module

public import Order25LinesActor
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-! Relate composition on row and fibre labels to the reverse composition of pullbacks. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- On row and fibre labels, regular g sends h to g ∘ h. The inverse changes the slot origin as
well as the scale. -/
@[expose]
def regular (g : Gamma) : Equiv.Perm Gamma where
  toFun h := (h.1.trans g.1,
    ⟨g.2.1.val*h.2.1.val,mul_ne_zero g.2.1.property h.2.1.property⟩,
    g.2.1.val*h.2.2+g.2.2)
  invFun h := (h.1.trans g.1.symm,
    ⟨g.2.1.val⁻¹*h.2.1.val,mul_ne_zero (inv_ne_zero g.2.1.property) h.2.1.property⟩,
    g.2.1.val⁻¹*(h.2.2-g.2.2))
  left_inv h := by
    refine Prod.ext ?_ (Prod.ext (Subtype.ext ?_) ?_)
    · apply Equiv.ext
      intro s
      exact g.1.symm_apply_apply (h.1 s)
    · change g.2.1.val⁻¹*(g.2.1.val*h.2.1.val) = h.2.1.val
      rw [← mul_assoc,inv_mul_cancel₀ g.2.1.property,one_mul]
    · change g.2.1.val⁻¹*(g.2.1.val*h.2.2+g.2.2-g.2.2) = h.2.2
      rw [add_sub_cancel_right,← mul_assoc,inv_mul_cancel₀ g.2.1.property,one_mul]
  right_inv h := by
    refine Prod.ext ?_ (Prod.ext (Subtype.ext ?_) ?_)
    · apply Equiv.ext
      intro s
      exact g.1.apply_symm_apply (h.1 s)
    · change g.2.1.val*(g.2.1.val⁻¹*h.2.1.val) = h.2.1.val
      rw [← mul_assoc,mul_inv_cancel₀ g.2.1.property,one_mul]
    · change g.2.1.val*(g.2.1.val⁻¹*(h.2.2-g.2.2))+g.2.2 = h.2.2
      rw [← mul_assoc,mul_inv_cancel₀ g.2.1.property,one_mul,sub_add_cancel]

theorem clock_comp (g h : Gamma) (k : F) :
    clock (regular g h) k = clock g (clock h k) := by
  change g.2.1.val*h.2.1.val*k+(g.2.1.val*h.2.2+g.2.2) =
    g.2.1.val*(h.2.1.val*k+h.2.2)+g.2.2
  ring

theorem pull_comp (g h : Gamma) (B : Chart) :
    pull (regular g h) B = pull h (pull g B) := by
  unfold pull
  apply congrArg₂ Chart.mk
  · funext k
    apply Equiv.ext
    intro s
    change B.π (clock (regular g h) k) (g.1 (h.1 s)) =
      B.π (clock g (clock h k)) (g.1 (h.1 s))
    rw [clock_comp]
  · funext k s
    change B.D (clock (regular g h) k) (g.1 (h.1 s)) =
      B.D (clock g (clock h k)) (g.1 (h.1 s))
    rw [clock_comp]

theorem right (g : Gamma) :
    ∃ e : Equiv.Perm Gamma, ∀ h x, act (e h) x = act h (act g x) := by
  refine ⟨regular g,?_⟩
  intro h x
  obtain ⟨B,rfl⟩ := point_onto x
  rw [act_point,act_point,act_point,pull_comp]

end LegendrePairs.Order25.Lines.Orbit
