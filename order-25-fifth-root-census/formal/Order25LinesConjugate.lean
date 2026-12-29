module

public import Order25LinesRegular
public import Order25LinesFixedSplit
import Mathlib.Algebra.Field.ZMod

/-! Transport fixed configurations along conjugation of substitutions. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open scoped Classical
attribute [local instance] offsetFinite

/-- The identity substitution fixes all row and fibre labels. -/
def plain : Gamma := (Equiv.refl _,⟨1,one_ne_zero⟩,0)

/-- The substitution inverse to g on both the rows and the fibres. -/
def undo (g : Gamma) : Gamma := (regular g).symm plain

theorem acted (g h : Gamma) (x : Config) :
    act (regular g h) x = act h (act g x) := by
  obtain ⟨B,rfl⟩ := point_onto x
  rw [act_point,act_point,act_point,pull_comp]

theorem straight (x : Config) : act plain x = x := by
  obtain ⟨B,rfl⟩ := point_onto x
  rw [act_point]
  apply congrArg point
  unfold pull
  refine congrArg₂ Chart.mk ?_ ?_
  · funext k
    apply Equiv.ext
    intro s
    change B.π (1*k+0) s = B.π k s
    rw [one_mul,add_zero]
  · funext k s
    change B.D (1*k+0) s = B.D k s
    rw [one_mul,add_zero]

theorem reverse_pair (g : Gamma) : regular (undo g) g = plain := by
  refine Prod.ext ?_ (Prod.ext (Subtype.ext ?_) ?_)
  · apply Equiv.ext
    intro s
    exact g.1.symm_apply_apply s
  · change (g.2.1.val⁻¹*1)*g.2.1.val = 1
    rw [mul_one,inv_mul_cancel₀ g.2.1.property]
  · change (g.2.1.val⁻¹*1)*g.2.2 + g.2.1.val⁻¹*(0-g.2.2) = 0
    rw [mul_one,zero_sub,mul_neg,add_neg_cancel]

/-- The bijection on chart classes induced by a simultaneous row and fibre substitution. -/
def shuffle (g : Gamma) : Equiv.Perm Config where
  toFun := act g
  invFun := act (undo g)
  left_inv x := by
    have h : regular g (undo g) = plain := (regular g).apply_symm_apply plain
    rw [← acted,h,straight]
  right_inv x := by rw [← acted,reverse_pair,straight]

theorem actor_ext (g h : Gamma) (hr : ∀ s, g.1 s = h.1 s)
    (hk : ∀ k, clock g k = clock h k) : g=h := by
  have he := hk 0
  simp only [clock,mul_zero,zero_add] at he
  have hq := hk 1
  simp only [clock,mul_one,he] at hq
  exact Prod.ext (Equiv.ext hr) (Prod.ext (Subtype.ext (add_right_cancel hq)) he)

/-- The square commutes on the original axes. On configurations it is
    contravariant: act h after act j equals act j after act g. -/
theorem square (g h j : Gamma)
    (hr : ∀ s, g.1 (j.1 s) = j.1 (h.1 s))
    (hk : ∀ k, clock g (clock j k) = clock j (clock h k)) (x : Config) :
    act h (shuffle j x) = shuffle j (act g x) := by
  have hq : regular g j = regular j h := by
    apply actor_ext _ _ hr
    intro k
    rw [clock_comp,clock_comp]
    exact hk k
  change act h (act j x) = act j (act g x)
  rw [← acted,← acted,hq]

/-- Conjugate substitutions have corresponding fixed configurations via the relabelling j. -/
def fixedTransport (g h j : Gamma)
    (hr : ∀ s, g.1 (j.1 s) = j.1 (h.1 s))
    (hk : ∀ k, clock g (clock j k) = clock j (clock h k)) :
    Hits g ≃ Hits h where
  toFun x := ⟨shuffle j x.val,by rw [square g h j hr hk,x.property]⟩
  invFun y := ⟨(shuffle j).symm y.val,by
    apply (shuffle j).injective
    rw [← square g h j hr hk,(shuffle j).apply_symm_apply,y.property]⟩
  left_inv x := Subtype.ext ((shuffle j).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((shuffle j).apply_symm_apply y.val)

theorem fixed_conj (g h j : Gamma)
    (hr : ∀ s, g.1 (j.1 s) = j.1 (h.1 s))
    (hk : ∀ k, clock g (clock j k) = clock j (clock h k)) :
    FourByFour.fixed act g = FourByFour.fixed act h := by
  rw [fixed_card,fixed_card]
  exact Fintype.card_congr (((stationaryEquiv g).trans
    (fixedTransport g h j hr hk)).trans (stationaryEquiv h).symm)

theorem fixed_row (r t j : Equiv.Perm F)
    (a : _root_.Order25.RowIncidence.Geometry.Aff)
    (h : ∀ s, r (j s) = j (t s)) :
    FourByFour.fixed act (r,a) = FourByFour.fixed act (t,a) := by
  apply fixed_conj (r,a) (t,a) (j,plain.2) h
  intro k
  simp only [clock,plain,one_mul,add_zero]

end LegendrePairs.Order25.Lines.Orbit
