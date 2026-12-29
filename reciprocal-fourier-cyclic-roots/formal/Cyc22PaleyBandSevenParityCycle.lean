module

public import Cyc22PaleyBandSevenParityProbe

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Parity

variable {K : Type*} [Field K]

/-- Cyclic rotation moving the first panel entry to the end. -/
@[expose] def Panel.turn (p : Panel) : Panel :=
  ⟨p.b,p.c,p.d,p.a,p.bc,p.bd,p.ab.symm,p.cd,p.ac.symm,p.ad.symm⟩

/-- Sum of the four panel coordinates. -/
@[expose] def Panel.total (p : Panel) : F := p.a + p.b + p.c + p.d

theorem Panel.points_turn (p : Panel) : p.turn.points = p.points := by
  ext x
  simp only [Panel.mem,Panel.turn]
  exact ⟨fun h => h.elim (fun hb => .inr (.inl hb))
    (fun h' => h'.elim (fun hc => .inr (.inr (.inl hc)))
      (fun h'' => h''.elim (fun hd => .inr (.inr (.inr hd))) Or.inl)),
    fun h => h.elim (fun ha => .inr (.inr (.inr ha)))
      (fun h' => h'.elim Or.inl
        (fun h'' => h''.elim (fun hc => .inr (.inl hc))
          (fun hd => .inr (.inr (.inl hd)))))⟩

theorem Panel.total_turn (p : Panel) : p.turn.total = p.total := by
  simp only [Panel.turn,Panel.total]
  ring

theorem first_turn (p : Panel) (g : F → K) : first g p.turn = first g p := by
  simp only [first,Panel.turn]
  ring

theorem twins_turn (p : Panel) (g : F → K) : twins g p.turn = twins g p :=
  first_turn p _

theorem second_turn (p : Panel) (g : F → K) : second g p.turn = second g p := by
  simp only [second,Panel.turn]
  rw [add_comm p.b p.a,add_comm p.c p.a,add_comm p.d p.a]
  ring

theorem twins_single (p : Panel) : twins (deltaAt K (2*p.a)) p = 1 := by
  have hi : ∀ a b : F, 2*a = 2*b ↔ a = b :=
    fun _ _ => ⟨mul_left_cancel₀ (by decide : (2 : F) ≠ 0),congrArg _⟩
  simp [twins,first,deltaAt,hi,p.ab.symm,p.ac.symm,p.ad.symm]

/-- Rotating a marked first entry covers exactly the four indices. -/
theorem Panel.every (p : Panel) {R : Panel → Prop} (hr : R p)
    (hnext : ∀ q, R q → R q.turn) (P : F → Prop)
    (h : ∀ q, R q → q.points = p.points → q.total = p.total → P q.a) :
    ∀ x ∈ p.points, P x := by
  intro x hx
  rcases (p.mem x).mp hx with rfl|rfl|rfl|rfl
  · exact h p hr rfl rfl
  · exact h p.turn (hnext _ hr) p.points_turn p.total_turn
  · exact h p.turn.turn (hnext _ (hnext _ hr))
      (by rw [Panel.points_turn,Panel.points_turn])
      (by rw [Panel.total_turn,Panel.total_turn])
  · exact h p.turn.turn.turn (hnext _ (hnext _ (hnext _ hr)))
      (by rw [Panel.points_turn,Panel.points_turn,Panel.points_turn])
      (by rw [Panel.total_turn,Panel.total_turn,Panel.total_turn])

end Parity

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
