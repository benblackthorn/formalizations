module

public import Cyc22TinyTwoEquations

public section

noncomputable section
namespace Cyc22Tiny11.TwoHits
open scoped BigOperators Classical

variable {L K : Type} [Field L] [Field K] {e : ℤ →+* L} {r : ℤ →+* K}
  {w : L} {p : F → Bool} {a b c : F} {C : Fin 3 → L} {H : F → Prop}

theorem solo_zero (P : Place K) (eq : Equations w p a b c C H)
    (T : Integral.Transfer e r (shifted w C)) (h : F) : T.Y (0,h) = 0 := by
  have core : T.Reads (power w h * C 0) (T.Y (0,h)) := T.atom (0,h)
  have hit := sample_read eq T a h
  have rel := T.plus (eleven_read P T core) (T.sign P.two (T.plus hit hit))
  rw [P.cancel,add_zero] at rel
  apply T.equal_zero rel
  calc
    _ = power w h * (11 * C 0 - 2 * moment w p a b c C a) := by ring
    _ = 0 := by rw [eq.odd,sub_self,mul_zero]

theorem paired_equal (P : Place K) (eq : Equations w p a b c C H)
    (T : Integral.Transfer e r (shifted w C)) (h : F) : T.Y (2,h) = T.Y (1,h) := by
  have hit := T.plus (T.plus (T.atom (0,h)) (T.atom (1,h))) (T.atom (2,h))
  have rel := T.equal_zero hit (by
    change power w h * C 0 + power w h * C 1 + power w h * C 2 = 0
    rw [← mul_add,← mul_add,eq.mean,mul_zero])
  rw [solo_zero P eq T h,zero_add] at rel
  exact add_left_cancel (rel.trans (P.cancel (T.Y (1,h))).symm)

/-- Sum of the function on the selected affine translates. -/
@[expose] def roll (p : F → Bool) (v : F → K) (t h : F) : K :=
  ∑ j : F, if p j then v (h+t*j) else 0

/-- One common nonzero binary profile at both repeated keys, tested at every hole. -/
theorem common_profile (P : Place K) (eq : Equations w p a b c C H)
    (T : Integral.Transfer e r (shifted w C)) :
    ∃ v : F → K, v ≠ 0 ∧ (∑ h : F, v h) = 0 ∧
      ∀ l : F, H l → roll p v (b-l) = roll p v (c-l) := by
  let v (h : F) := T.Y (1,h)
  refine ⟨v,?_,?_,?_⟩
  · intro dead
    apply T.live
    funext i
    rcases i with ⟨i,h⟩
    have cut : ∀ k : Fin 3, k=0 ∨ k=1 ∨ k=2 := by decide
    rcases cut i with rfl | rfl | rfl
    · exact solo_zero P eq T h
    · exact congrFun dead h
    · exact (paired_equal P eq T h).trans (congrFun dead h)
  · apply T.equal_zero (T.total (fun h : F => power w h * C 1) v (fun h => T.atom (1,h)))
    rw [← Finset.sum_mul,Orbit.mean w eq.period eq.live,zero_mul]
  intro l hl
  funext h
  have van := T.equal_zero (sample_read eq T l h) (by rw [eq.holes l hl,mul_zero])
  have split : roll p v (b-l) h + roll p v (c-l) h = sample p a b c T.Y l h := by
    unfold roll sample
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases u : p j <;> simp [v,solo_zero P eq T,paired_equal P eq T]
  exact add_right_cancel ((split.trans van).trans (P.cancel (roll p v (c-l) h)).symm)

end Cyc22Tiny11.TwoHits
end
