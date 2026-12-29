module

public import Order25NegLines
import Mathlib.Algebra.Field.ZMod

/-! Count the direction assignments preserved by a quarter turn. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.Quarter
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open scoped Classical

/-- The two elements of multiplicative order four in the field of five elements. -/
abbrev Mult := {q : F // q=2 ∨ q=3}
/-- The order-four multiplier that doubles the row coordinate. -/
@[expose]
def twice : Mult := ⟨2,Or.inl rfl⟩
/-- The order-four multiplier that triples the row coordinate. -/
@[expose]
def thrice : Mult := ⟨3,Or.inr rfl⟩

variable (m : Mult)

theorem square (s : F) : m.val * (m.val * s) = -s :=
  (by decide : ∀ q s : F, q=2 ∨ q=3 → q*(q*s) = -s) m.val s m.property

/-- Multiply row labels by m, with inverse given by multiplication by −m. -/
@[expose]
def perm : Equiv.Perm F where
  toFun s := m.val * s
  invFun s := -(m.val*s)
  left_inv s := by dsimp only; rw [square,neg_neg]
  right_inv s := by dsimp only; rw [mul_neg,square,neg_neg]

/-- Multiply the row argument of a direction by m and normalize its values. -/
@[expose]
def image (l : Line) : Line := normal ((perm m).trans l.val)
/-- The eigenvalue is m on the identity and −m on the direction interchanging two and three. -/
def weight (b : Bool) : F := if b then -m.val else m.val

theorem at_bit (b : Bool) (s : F) :
    (Reversal.choice b).val (m.val*s) = weight m b * (Reversal.choice b).val s := by
  cases b
  · rfl
  · change Reversal.flip23 (m.val*s) = -m.val * Reversal.flip23 s
    exact (by decide : ∀ q s : F, q=2 ∨ q=3 →
      Reversal.flip23 (q*s) = -q * Reversal.flip23 s) m.val s m.property

theorem eigen (l : Line) (h : Reversal.oddRay l) (s : F) :
    l.val (m.val*s) = weight m (Reversal.bit l) * l.val s := by
  have e := at_bit m (Reversal.bit l) s
  rw [Reversal.determine l h] at e
  exact e

theorem invariant_iff (l : Line) : image m l = l ↔ Reversal.oddRay l := by
  constructor
  · intro h
    have h' : normal ((perm m).trans l.val) = normal l.val := h.trans (normal_line l).symm
    obtain ⟨a,ha,_⟩ := (line_iff _ _).mp h'
    have entry (s : F) : l.val (m.val*s) = a.1.val * l.val s + a.2 :=
      congrArg (fun p : Equiv.Perm F => p s) ha.symm
    have hb := entry 0
    rw [mul_zero,l.property.1,mul_zero,zero_add] at hb
    have step (s : F) : l.val (m.val*s) = a.1.val * l.val s :=
      (entry s).trans (by rw [← hb,add_zero])
    let c : Aff := (⟨a.1.val * a.1.val,mul_ne_zero a.1.property a.1.property⟩,0)
    have eq : Reversal.negRow.trans l.val = act c l.val := by
      apply Equiv.ext
      intro s
      change l.val (-s) = a.1.val * a.1.val * l.val s + 0
      rw [← square m,step,step,mul_assoc,add_zero]
    apply (Reversal.invariant_iff l).mp
    rw [Reversal.image,eq,normal_act,normal_line]
  · intro h
    have ne : weight m (Reversal.bit l) ≠ 0 := by
      have nz : m.val ≠ 0 := (by decide : ∀ q : F, q=2 ∨ q=3 → q ≠ 0) _ m.property
      unfold weight
      split
      · exact neg_ne_zero.mpr nz
      · exact nz
    let a : Aff := (⟨weight m (Reversal.bit l),ne⟩,0)
    have eq : (perm m).trans l.val = act a l.val := by
      apply Equiv.ext
      intro s
      change l.val (m.val*s) = weight m (Reversal.bit l) * l.val s + 0
      rw [eigen m l h,add_zero]
    rw [image,eq,normal_act,normal_line]

/-- Assignments whose normalized directions are unchanged by the row scaling on each fibre. -/
abbrev Layout := {L : Labels // ∀ k, image m (L k) = L k}

/-- Scaling by m and negation preserve exactly the same assignments of directions. -/
def same : Layout m ≃ Reversal.Layout where
  toFun L := ⟨L.val,fun k => (Reversal.invariant_iff _).mpr ((invariant_iff m _).mp (L.property k))⟩
  invFun L := ⟨L.val,fun k =>
    (invariant_iff m _).mpr ((Reversal.invariant_iff _).mp (L.property k))⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem number : Fintype.card (Layout m) = 32 :=
  (Fintype.card_congr (same m)).trans Reversal.number

end Order25.RowIncidence.Geometry.Quarter
