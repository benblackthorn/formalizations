module

public import ConductorDescent.Applications.NativeNormal
import ConductorDescent.Applications.NativeValues
import Mathlib.Tactic.Ring

/-!
# Uniqueness of the multiplier pair

Suppose the first moments of two placed words agree. In the two
possible nonzero normalizations a collision would force two allowed
slopes to have product minus one. The finite list has no such pair.
-/

public section

namespace ConductorDescent.Nineteen

private theorem slopes : ∀ x y, Slope x → Slope y → x*y ≠ -1 := by
  unfold Slope
  decide +kernel

private def Recorded (p q a : ZMod 19) (b : Bool) : Prop :=
  (p = 0 ∧ q = 0 ∧ a = 1 ∧ b = false) ∨
  (a*p = 1 ∧ Slope (a*q) ∧ b = false) ∨
  (a*q = -1 ∧ Slope (a*p) ∧ b = true)

private theorem records {u : Word} (h : Canonical u)
    {a : ZMod 19} {b : Bool} (hw : (a, b) ∈ multipliers (moment u 1 1))
    (c : ZMod 19) (s : Bool) :
    Recorded (moment (place u a c b s) 1 1) (moment (place u a c b s) 1 2) a b := by
  have ha := mult_ne (x := moment u 1 1) (a := a) (b := b) hw
  have h₁ := first_place u ha c b s 1
  have h₂ := first_place u ha c b s 2
  rcases h.2.2.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · simp only [multipliers, hx, ite_true, Finset.mem_singleton, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    rw [one_mul, show undo false 1 = 1 from rfl, hx] at h₁
    rw [one_mul, show undo false 2 = 2 from rfl, hy] at h₂
    exact Or.inl ⟨h₁, h₂, rfl, rfl⟩
  right
  cases b
  · left
    rw [show undo false 1 = 1 from rfl, hx] at h₁
    rw [show undo false 2 = 2 from rfl] at h₂
    exact ⟨h₁, h₂.symm ▸ hy, rfl⟩
  right
  have hn : moment u 1 (-1) = -moment u 1 1 := by
    rw [h.1.linear, h.1.linear, neg_neg, neg_sub]
  rw [show undo true 1 = 2 by decide] at h₁
  rw [show undo true 2 = -1 by decide, hn, hx] at h₂
  exact ⟨h₂, h₁.symm ▸ hy, rfl⟩

private theorem different {a d p q : ZMod 19}
    (hp : a*p = 1) (hy : Slope (a*q)) (hq : d*q = -1) (hz : Slope (d*p)) :
    False := by
  apply slopes _ _ hy hz
  calc
    _ = a*p*(d*q) := by ring
    _ = -1 := by rw [hp, hq, one_mul]

private theorem same {p q a d : ZMod 19} {b e : Bool}
    (h : Recorded p q a b) (k : Recorded p q d e) : (a,b) = (d,e) := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨hp, hy, rfl⟩ | ⟨hq, hz, rfl⟩
  · rcases k with ⟨_, _, rfl, rfl⟩ | ⟨hk, _, _⟩ | ⟨hk, _, _⟩
    · rfl
    · simp at hk
    · simp at hk
  · rcases k with ⟨rfl, _, _, _⟩ | ⟨hk, _, rfl⟩ | ⟨hk, hz, _⟩
    · simp at hp
    · have hn : p ≠ 0 := by intro he; simp [he] at hp
      rw [mul_right_cancel₀ hn (hp.trans hk.symm)]
    exact (different hp hy hk hz).elim
  rcases k with ⟨_, rfl, _, _⟩ | ⟨hk, hy, _⟩ | ⟨hk, _, rfl⟩
  · simp at hq
  · exact (different hk hy hq hz).elim
  have hn : q ≠ 0 := by intro he; simp [he] at hq
  rw [mul_right_cancel₀ hn (hq.trans hk.symm)]

theorem same_multipliers {u v : Word} {w z : Coordinates}
    (hu : Canonical u) (hv : Canonical v) (hw : w ∈ seats u) (hz : z ∈ seats v)
    (he : ∀ d, moment (seated u w) 1 d = moment (seated v z) 1 d) : w.1 = z.1 := by
  have hu' := records hu (a := w.1.1) (b := w.1.2) (seat_labels hw).1 w.2.1 w.2.2
  have hv' := records hv (a := z.1.1) (b := z.1.2) (seat_labels hz).1 z.2.1 z.2.2
  unfold seated at he
  rw [he 1, he 2] at hu'
  exact same (p := moment (seated v z) 1 1) (q := moment (seated v z) 1 2)
    (a := w.1.1) (b := w.1.2) (d := z.1.1) (e := z.1.2) hu' hv'

end ConductorDescent.Nineteen
