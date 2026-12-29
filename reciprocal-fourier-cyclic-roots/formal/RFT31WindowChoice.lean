module

public import RFT31HalfCandidates

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.ShortWindow

open Finite29.HalfGuard

variable {q : ℕ}

/-- Test indices zero, one, two, four and five. -/
abbrev picks : Finset ℕ := {0,1,2,4,5}

theorem chooseSmall (hq : 6 ≤ q)
    (hn : ¬∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ q) :
    ∀ j ∈ picks, j < q ∧ usable (78*1) q j := by
  intro j hj
  have hc : j < 6 ∧ (1 + 78*j).Coprime 390 := by
    simp only [picks, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl <;> decide
  refine ⟨lt_of_lt_of_le hc.1 hq, ?_⟩
  rw [Nat.mul_one]
  apply Nat.coprime_of_dvd'
  intro p hp hx hy
  have hd : p ∣ 390 := by
    rcases hp.dvd_mul.mp hy with h78|hd
    · exact dvd_trans h78 (by decide)
    · rcases shape hp with e|e|e|he
      · rw [e]; decide
      · rw [e]; decide
      · rw [e]; decide
      · exact False.elim (hn ⟨p,hp,he,hd⟩)
  exact False.elim ((Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hx,hd⟩) hc.2)

theorem chooseFive (hq : 6 ≤ q) :
    ∃ (a m : ℕ) (J : Finset ℕ), q = a*m ∧ 5 ≤ J.card ∧
      ∀ j ∈ J, j < m ∧ usable (78*a) m j := by
  by_cases h : ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ q
  · obtain ⟨p,hp,h7,a,ha⟩ := h
    have hb : blocks a p := .inr (.inr (.inr (.inr ⟨hp,h7⟩)))
    have he : q = a*p := ha.trans (Nat.mul_comm _ _)
    rcases (options hb).2 with hu|⟨J,hJ,hc⟩
    · refine ⟨a,p,Finset.range p,he,?_,fun j hj => ⟨Finset.mem_range.mp hj,hu j⟩⟩
      rw [Finset.card_range]
      omega
    · exact ⟨a,p,J,he,hJ,hc⟩
  · exact ⟨1,q,picks,(Nat.one_mul q).symm,by decide,chooseSmall hq h⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.ShortWindow
