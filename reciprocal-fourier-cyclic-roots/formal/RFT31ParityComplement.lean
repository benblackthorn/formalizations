module

public import RFT31ParitySplit

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Parity

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre Twin

variable {A B : Time → Time → ℂ} {x : Time → ℂ} {w : Time → ℂ}
  {d b c : Bool} {ω : ℂ} {q : Slots Time}

theorem nonzero (hc : classified d w) (k : Time) : w k ≠ 0 := by
  intro he
  have hp : ({k} : Finset Time) ≠ Finset.univ := by
    intro hh
    have hx := congrArg Finset.card hh
    rw [Finset.card_singleton,Finset.card_univ,ZMod.card] at hx
    contradiction
  obtain ⟨b,c,h,_⟩ := hc {k} 0 (Finset.singleton_nonempty k) hp (by simp [he])
  have hx := congrArg Finset.card h
  rw [Finset.card_singleton,cutSize] at hx
  contradiction

theorem boundaryCut (hd : dual A B) (hc : classified d w)
    (hq : q ∈ joint A B w 0) (hr : radial 0 q = 0) :
    ∃ b c, zeros (read A q.1) = cut b c ∧ (zeros q.1).card = count d b c := by
  have he := limitBalance hd hq.1
  rw [ZMod.card] at he
  exact hc _ _ (maskNonempty hd hq hr) (zeros_proper (nonzeroLimit hd hq.1)) he

theorem complementary {s t : Bool} (hu : cut b c ∪ cut s t = Finset.univ) :
    s = !b ∧ t = !c := by
  have hr (k : Time) : (parity k = if res k = 0 then c else b) ∨
      (parity k = if res k = 0 then t else s) := by
    rw [← cutMem,← cutMem,← Finset.mem_union,hu]
    exact Finset.mem_univ k
  have h₁ := hr (slot (!b) 1)
  have h₂ := hr (anchor (!c))
  rw [(unpack _ _).1,(unpack _ _).2,ite_eq_right (by decide : (1 : R) ≠ 0),
    ite_eq_right (by decide : (1 : R) ≠ 0)] at h₁
  rw [anchorParity, anchorRes, ite_eq_left rfl, ite_eq_left rfl] at h₂
  exact ⟨(h₁.resolve_left (by cases b <;> decide)).symm,
    (h₂.resolve_left (by cases c <;> decide)).symm⟩

theorem twoCuts (hd : dual A B) (hc : classified d w)
    (hq : q ∈ joint A B w 0) (hr : radial 0 q = 0) :
    ∃ b c, zeros (read A q.1) = cut b c ∧ (zeros q.1).card = count d b c ∧
      zeros (read B q.2) = cut (!b) (!c) ∧ (zeros q.2).card = count d (!b) (!c) := by
  obtain ⟨b,c,h₁,t₁⟩ := boundaryCut hd hc hq hr
  obtain ⟨s,t,h₂,t₂⟩ := boundaryCut (dualSwap hd) hc (swapJoint hq) (radialSwap hr)
  have hz : zeros (read B q.2) = cut s t := h₂
  have hu := maskCover hq hr
  rw [h₁,hz] at hu
  obtain ⟨rfl,rfl⟩ := complementary hu
  exact ⟨b,c,h₁,t₁,hz,t₂⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Parity
