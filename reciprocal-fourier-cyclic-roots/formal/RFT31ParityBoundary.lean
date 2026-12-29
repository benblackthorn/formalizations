module

public import RFT31ParityPure
public import RFT31ParitySingle
public import RFT31ParityComplement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Parity

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre Twin

variable {A B : Time → Time → ℂ} {x : Time → ℂ} {w : Time → ℂ}
  {d b c : Bool} {ω : ℂ} {q : Slots Time}

theorem pureOnly (ha : chart A) (hb : chart B) (hd : dual A B) (hc : classified d w)
    (hq : q ∈ joint A B w 0) (hr : radial 0 q = 0) :
    ∃ b, zeros (read A q.1) = cut b b ∧ (zeros q.1).card = count d b b ∧
      zeros (read B q.2) = cut (!b) (!b) := by
  obtain ⟨b,c,h₁,t₁,h₂,t₂⟩ := twoCuts hd hc hq hr
  by_cases he : c = b
  · subst c
    exact ⟨b,h₁,t₁,h₂⟩
  have he' : c = !b := (by decide : ∀ b c : Bool, c ≠ b → c = !b) b c he
  subst c
  have hu := switchSmall ha hb hd h₁
  have hv := switchSmall hb ha (dualSwap hd) h₂
  rw [t₁] at hu
  rw [t₂] at hv
  exact ((by decide : ∀ d b : Bool, count d b (!b) ≤ 13 →
    ¬count d (!b) (!(!b)) ≤ 13) d b hu hv).elim

theorem paritySurvives (ha : chart A) (hb : chart B) (hd : dual A B) (hc : classified d w)
    {k l : Time} (hk : parity k = parity l) : separates A B w 0 k l := by
  intro q hq hr
  obtain ⟨b,h₁,_,h₂⟩ := pureOnly ha hb hd hc hq hr
  change (¬read A q.1 l = 0) ∨ (¬read B q.2 k = 0)
  rw [← mem_zeros,← mem_zeros,h₁,h₂,cutSlot,cutSlot,hk]
  cases parity l <;> cases b <;> decide

theorem bNonescape (ha : chart A) (hb : chart B) (hd : dual A B) (hc : classified true w)
    (q : Slots Time) (hq : q ∈ joint A B w 0) : radial 0 q ≠ 0 := by
  intro hr
  obtain ⟨b,h₁,t₁,_⟩ := pureOnly ha hb hd hc hq hr
  have he := pureEven ha hd h₁
  rw [t₁] at he
  obtain ⟨n,hn⟩ := he
  cases b <;> simp [count] at hn <;> omega

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Parity
