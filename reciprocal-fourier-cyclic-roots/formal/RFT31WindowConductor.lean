module

public import RFT31WindowConjugates
public import RFT31WindowDegree
import RFT31CircleOrder

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.ShortWindow

variable {t ω : ℂ} {q : ℕ} {V : Chart 26}

theorem small (hv : narrow 0 2 V) (hw : IsPrimitiveRoot ω 26)
    {S : Finset (ZMod 26)} {r : ℕ}
    (hc : checkedLevel (amount V ω S) (((26 : ℕ) : ℂ) * (r : ℂ)))
    (ht : t ≠ 0) (hq : 0 < q) (hz : IsPrimitiveRoot (t^78) q)
    (he : amount V ω S t = ((26 : ℕ) : ℂ) * (r : ℂ)) : q ≤ 5 := by
  by_contra hn
  obtain ⟨a,m,J,ha,hJ,hu⟩ := chooseFive (q := q) (by omega)
  have hm : 0 < m := Nat.pos_of_mul_pos_left (show 0 < a*m from ha ▸ hq)
  have hl := quarticBound (bandAmount hv ω S) hc ht (IsPrimitiveRoot.pow hq hz ha) hm J
    (fun j hj => (hu j hj).1)
    (fun j hj => onProgression hv hw hq hz ha he (hu j hj).2)
  omega

theorem inWindow (hq : 0 < q) (hl : q ≤ 5) (he : (t ^ 78)^q = 1) : window t := by
  have hd : q ∣ 3 ∨ q ∣ 4 ∨ q ∣ 5 := by
    have hc : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
    rcases hc with rfl|rfl|rfl|rfl|rfl <;> decide
  rcases hd with h|h|h
  · left
    rw [show 234 = 78*3 by decide, pow_mul]
    exact enlarged he h
  · right; left
    rw [show 312 = 78*4 by decide, pow_mul]
    exact enlarged he h
  · right; right
    rw [show 390 = 78*5 by decide, pow_mul]
    exact enlarged he h

theorem noTorsionLevel (hv : narrow 0 2 V) (hw : IsPrimitiveRoot ω 26)
    {S : Finset (ZMod 26)} {r : ℕ}
    (hc : checkedLevel (amount V ω S) (((26 : ℕ) : ℂ) * (r : ℂ)))
    (ht : IsOfFinOrder t) (hn : t ^ 12 ≠ 1) :
    amount V ω S t ≠ ((26 : ℕ) : ℂ) * (r : ℂ) := by
  intro he
  have hz : t ≠ 0 := (IsPrimitiveRoot.orderOf t).ne_zero ht.orderOf_pos.ne'
  have hq := (show IsOfFinOrder (t ^ 78) from ht.pow).orderOf_pos
  have hl := small hv hw hc hz hq (IsPrimitiveRoot.orderOf _) he
  exact hc t (inWindow hq hl (pow_orderOf_eq_one (t^78))) hn he

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.ShortWindow
