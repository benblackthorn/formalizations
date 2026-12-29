module

public import Cyc22EraseFourPolar

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Recover
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Chi Sound

/-- No restriction on complex weights beyond the four literal equations,
zero mass and nontriviality. In particular none must be real or integral. -/
structure Packet (p : LayerPair) (c a b d : Key) (u x y z : ℂ) : Prop where
  slots : Slots p c a b d
  mass : u+x+y+z = 0
  active : ¬ (u = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0)
  row : ∀ h ∈ p.1, Q h c*u + Q h a*x + Q h b*y + Q h d*z = 0

variable {p : LayerPair} {c a b d : Key} {u x y z : ℂ}

theorem Slots.rotate (s : Slots p c a b d) : Slots p c b d a := by
  refine ⟨s.size, s.common, ?_, s.nb, s.nd, s.na, s.bd, Ne.symm s.ab, Ne.symm s.ad⟩
  rw [s.short]
  ext i
  simp [or_comm, or_left_comm]

theorem Slots.swap (s : Slots p c a b d) : Slots p c a d b := by
  refine ⟨s.size, s.common, ?_, s.na, s.nd, s.nb, s.ad, s.ab, Ne.symm s.bd⟩
  rw [s.short]
  ext i
  simp [or_comm]

theorem Slots.signs (s : Slots p c a b d) {h : Key} (hh : h ∈ p.1) :
    Pol (Q h a) ∧ Pol (Q h b) ∧ Pol (Q h d) :=
  ⟨Q_bit (fun e => s.na (e ▸ hh)), Q_bit (fun e => s.nb (e ▸ hh)),
    Q_bit (fun e => s.nd (e ▸ hh))⟩

theorem Packet.rotate (r : Packet p c a b d u x y z) : Packet p c b d a u y z x := by
  refine ⟨r.slots.rotate, ?_, ?_, ?_⟩
  · exact (show u+y+z+x = u+x+y+z by ring).trans r.mass
  · rintro ⟨e, f, g, k⟩
    exact r.active ⟨e, k, f, g⟩
  · intro h hh
    exact (show Q h c*u + Q h b*y + Q h d*z + Q h a*x =
      Q h c*u + Q h a*x + Q h b*y + Q h d*z by ring).trans (r.row h hh)

theorem Packet.swap (r : Packet p c a b d u x y z) : Packet p c a d b u x z y := by
  refine ⟨r.slots.swap, ?_, ?_, ?_⟩
  · exact (show u+x+z+y = u+x+y+z by ring).trans r.mass
  · rintro ⟨e, f, g, k⟩
    exact r.active ⟨e, f, k, g⟩
  · intro h hh
    exact (show Q h c*u + Q h a*x + Q h d*z + Q h b*y =
      Q h c*u + Q h a*x + Q h b*y + Q h d*z by ring).trans (r.row h hh)

/-- Alternative that the coefficient vanishes or cancels the reference coefficient. -/
@[expose] def Small (u x : ℂ) : Prop := x = 0 ∨ u+x = 0

theorem Packet.light (r : Packet p c a b d u x y z) {h : Key} (hh : h ∈ p.1)
    (hc : h ≠ c) (solo : Solo (Q h a) (Q h b) (Q h d)) : Small u x :=
  split_row (Q_bit hc) (r.slots.signs hh).1 (r.slots.signs hh).2.1 solo r.mass (r.row h hh)

theorem Packet.pick (r : Packet p c a b d u x y z) :
    Small u x ∨ Small u y ∨ Small u z := by
  obtain ⟨h, hh, ne, vary⟩ := variation p.1 c r.slots.size r.slots.ab r.slots.ad r.slots.bd
  obtain ⟨pa,pb,pd⟩ := r.slots.signs hh
  rcases pieces pa pb pd with all | h₁ | h₂ | h₃
  · exact False.elim (vary ⟨(Q_read _ _ _).mp all.1, (Q_read _ _ _).mp all.2⟩)
  · exact Or.inl (r.light hh ne h₁)
  · exact Or.inr (Or.inl (r.rotate.light hh ne h₂))
  · exact Or.inr (Or.inr (r.rotate.rotate.light hh ne h₃))

theorem Packet.at_common (r : Packet p c a b d u x y z) :
    Q c a*x + Q c b*y + Q c d*z = 0 := by
  have e := r.row c r.slots.common
  rwa [Q_zero, zero_mul, zero_add] at e

theorem Packet.zero_light (r : Packet p c a b d u x y z) (ez : u = 0)
    (sm : Small u x) : Located p := by
  have ex : x = 0 := by simpa [Small, ez] using sm
  have rest := r.mass
  rw [ez, ex, zero_add, zero_add] at rest
  have nz : y ≠ 0 := by
    intro h
    rw [h, zero_add] at rest
    exact r.active ⟨ez, ex, h, rest⟩
  have dz : z = -y := by
    calc
      _ = (y+z) - y := by ring
      _ = _ := by rw [rest, zero_sub]
  apply duplicate r.slots
  intro h hh
  rw [← Q_read]
  have eq : (Q h b-Q h d)*y = 0 := by
    calc
      _ = Q h c*u + Q h a*x + Q h b*y + Q h d*z := by rw [ez, ex, dz]; ring
      _ = _ := r.row h hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right nz)

theorem Packet.zero_case (r : Packet p c a b d u x y z) (ez : u = 0) : Located p := by
  rcases r.pick with a₁ | a₂ | a₃
  · exact r.zero_light ez a₁
  · exact r.rotate.zero_light ez a₂
  · exact r.rotate.rotate.zero_light ez a₃

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Recover
end
