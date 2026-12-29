module

public import Order25ActorBridge
public import Order25ShiftSlice
public import Order25CrossLines

/-! Prove uniqueness of the stable direction assignment for a unit row shift when the fibre map
has order dividing four. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.Walk
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open CountAct
open Reversal (plain)
open LegendrePairs.Order25.Lines.Orbit (clock Stable stable_iff)
open scoped Classical

/-- Add one to the row label, with subtraction of one as inverse. -/
@[expose]
def step : Equiv.Perm F where
  toFun s := s+1
  invFun s := s-1
  left_inv s := add_sub_cancel_right s 1
  right_inv s := sub_add_cancel s 1

theorem around (P : F → Prop) (start : P 0) (inc : ∀ s, P s → P (s+1)) (s : F) : P s := by
  have h₁ := inc 0 start
  have h₂ := inc _ h₁
  have h₃ := inc _ h₂
  have h₄ := inc _ h₃
  have points : ∀ x : F, x = 0 ∨ x = 0+1 ∨ x = (0+1)+1 ∨
      x = ((0+1)+1)+1 ∨ x = (((0+1)+1)+1)+1 := by decide
  rcases points s with h|h|h|h|h <;> rw [h]
  · exact start
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄

/-- Precompose a direction with the unit row shift and renormalize its values. -/
abbrev spin := Cross.image step
/-- The assignment of the identity direction to all five fibres. -/
abbrev base := Shift.Station plain

theorem period (l : Line) : spin (spin (spin (spin (spin l)))) = l := by
  change Cross.image step (Cross.image step (Cross.image step
    (Cross.image step (normal (step.trans l.val))))) = l
  rw [Cross.image_normal,Cross.image_normal,Cross.image_normal,Cross.image_normal]
  have e : step.trans (step.trans (step.trans (step.trans (step.trans l.val)))) = l.val := by
    apply Equiv.ext
    intro s
    change l.val (((((s+1)+1)+1)+1)+1) = l.val s
    rw [Cross.lap]
  rw [e,normal_line]

theorem plain_spin : spin plain = plain := by
  have e : step.trans plain.val = act (translation 1) plain.val := by
    apply Equiv.ext
    intro s
    change s+1 = 1*s+1
    rw [one_mul]
  change normal (step.trans plain.val) = plain
  rw [e,normal_act,normal_line]

theorem only_plain (l : Line) (hl : spin l = l) : l = plain := by
  have hn : normal (step.trans l.val) = normal l.val := hl.trans (normal_line l).symm
  obtain ⟨a,ha,_⟩ := (line_iff _ _).mp hn
  have h (s : F) : a.1.val*l.val s + a.2 = l.val (s+1) :=
    congrArg (fun p : Equiv.Perm F => p s) ha
  have one : a.2 = 1 := by
    have u := h 0
    rw [l.property.1,zero_add,l.property.2,mul_zero,zero_add] at u
    exact u
  have slope : a.1.val = 1 := by
    by_contra bad
    have nf : ∃ t : F, a.1.val*t+1 = t :=
      (by decide : ∀ q : F, q ≠ 1 → ∃ t : F, q*t+1 = t) a.1.val bad
    obtain ⟨t,ht⟩ := nf
    obtain ⟨s,hs⟩ := l.val.surjective t
    have back := h s
    rw [one,hs,ht,← hs] at back
    exact one_ne_zero (add_left_cancel ((l.val.injective back).symm.trans (add_zero s).symm))
  apply Subtype.ext
  apply Equiv.ext
  intro s
  change l.val s = s
  exact around (fun x => l.val x = x) l.property.1 (by
    intro x hx
    rw [← h x,hx,slope,one,one_mul]) s

/-- The affine change of fibre labels accompanying the unit shift of rows. -/
@[expose]
def key (a : Aff) := clock (step,a)
/-- The affine map of fibres restores each label after four iterations. -/
@[expose]
def Tame (a : Aff) : Prop := ∀ k, key a (key a (key a (key a k))) = k

theorem stationary (a : Aff) (ha : Tame a) (L : Labels) :
    Stable (step,a) L ↔ L = base := by
  rw [stable_iff]
  change (∀ k, spin (L (key a k)) = L k) ↔ _
  constructor
  · intro h
    funext k
    have p : spin (spin (spin (spin (L k)))) = L k := by
      calc
        _ = spin (spin (spin (spin (L (key a (key a (key a (key a k)))))))) := by rw [ha k]
        _ = L k := by rw [h,h,h,h]
    exact only_plain (L k) ((congrArg spin p).symm.trans (period _))
  · intro h
    rw [h]
    exact fun _ => plain_spin

/-- If the fibre map has order dividing four, only the constant identity assignment is stable. -/
@[expose]
def unique (a : Aff) (ha : Tame a) : Unit ≃ Chosen (step,a) where
  toFun _ := ⟨base,(stationary a ha _).mpr rfl⟩
  invFun _ := ()
  left_inv x := by cases x; rfl
  right_inv L := Subtype.ext ((stationary a ha _).mp L.property).symm

end Order25.RowIncidence.Geometry.Walk
