module

public import Cyc22EraseSplitVandermonde
import Mathlib.Algebra.Field.ZMod

public section

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/- Two triples of original keys. The triples may intersect.
   A second divided difference in the first variable, after
   clearing all differences, detects the mixed obstruction. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Trace
open scoped BigOperators Classical
open Dyad

/-- Mixed difference of the four powers at a rectangle of residues. -/
@[expose] def rect (k : ℕ) (s t y z : F) : F :=
  (s-y)^k - (s-z)^k - (t-y)^k + (t-z)^k

/-- Vanishing of the mixed power difference on the chosen product of sets. -/
@[expose] def Flat (S Y : Finset F) (k : ℕ) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, ∀ y ∈ Y, ∀ z ∈ Y, rect k s t y z = 0

/-- Three distinct positions belonging to the same selected set. -/
structure Triple (S : Finset F) where
  /-- First residue selected for the trace triple. -/
  a : F
  /-- Second residue selected for the trace triple. -/
  b : F
  /-- Third residue selected for the trace triple. -/
  c : F
  ha : a ∈ S
  hb : b ∈ S
  hc : c ∈ S
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

variable {S Y : Finset F}

theorem triple (size : S.card = 3) : Nonempty (Triple S) := by
  obtain ⟨s,hs⟩ := Finset.card_pos.mp (show 0 < S.card by linarith only [size])
  have ce := Finset.card_erase_add_one hs
  obtain ⟨t,u,tu,e⟩ := Finset.card_eq_two.mp (show (S.erase s).card = 2 by linarith only [size,ce])
  have ht := Finset.mem_erase.mp (show t ∈ S.erase s by rw [e]; simp)
  have hu := Finset.mem_erase.mp (show u ∈ S.erase s by rw [e]; simp)
  exact ⟨⟨s,t,u,hs,ht.2,hu.2,Ne.symm ht.1,Ne.symm hu.1,tu⟩⟩

/-- Sum of the three selected trace positions. -/
@[expose] def lin (p : Triple S) : F := p.a + p.b + p.c
/-- Second elementary symmetric polynomial of the trace positions. -/
@[expose] def quad (p : Triple S) : F := p.a*p.b + p.a*p.c + p.b*p.c

/-- Degree-indexed expression in the trace positions and two centers. -/
@[expose] def sec (k : ℕ) (p : Triple S) (y z : F) : F :=
  match k with
  | 3 => -3
  | 4 => -4*lin p + 6*(y+z)
  | 5 => -5*((lin p)^2 - quad p) + 10*lin p*(y+z) - 10*(y^2+y*z+z^2)
  | _ => 0

theorem vanishes {k : ℕ} (size : k = 3 ∨ k = 4 ∨ k = 5)
    (h : Flat S Y k) (p : Triple S)
    (y z : F) (hy : y ∈ Y) (hz : z ∈ Y) (yz : y ≠ z) :
    sec k p y z = 0 := by
  let d := (p.a-p.b)*(p.a-p.c)*(p.b-p.c)*(y-z)
  have nz : d ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr p.ab)
      (sub_ne_zero.mpr p.ac)) (sub_ne_zero.mpr p.bc)) (sub_ne_zero.mpr yz)
  apply mul_left_cancel₀ nz
  calc
    _ = rect k p.a p.b y z * (p.a-p.c) - rect k p.a p.c y z * (p.a-p.b) := by
      rcases size with rfl | rfl | rfl <;>
        simp only [d,rect,sec,lin,quad] <;> ring
    _ = d * 0 := by rw [h _ p.ha _ p.hb _ hy _ hz,h _ p.ha _ p.hc _ hy _ hz]; ring

theorem low_mixed {k : ℕ} (size : 2 ≤ k ∧ k ≤ 4)
    (p : Triple S) (r : Triple Y) (h : Flat S Y k) : False := by
  have cases_k : k = 2 ∨ k = 3 ∨ k = 4 := by
    exact (show ∀ i : Fin 5, 2 ≤ i.val → i.val = 2 ∨ i.val = 3 ∨ i.val = 4 by decide)
      ⟨k,Nat.lt_succ_of_le size.2⟩ size.1
  rcases cases_k with rfl | rfl | rfl
  · have z : (-2 : F) * (p.a-p.b) * (r.a-r.b) = 0 := by
      rw [← h _ p.ha _ p.hb _ r.ha _ r.hb]
      unfold rect
      ring
    exact mul_ne_zero (mul_ne_zero (by decide) (sub_ne_zero.mpr p.ab))
      (sub_ne_zero.mpr r.ab) z
  · have z : (-3 : F) = 0 :=
      vanishes (Or.inl rfl) h p _ _ r.ha r.hb r.ab
    exact (show (-3 : F) ≠ 0 by decide) z
  · have z₁ : -4*lin p + 6*(r.a+r.b) = 0 :=
      vanishes (Or.inr (Or.inl rfl)) h p _ _ r.ha r.hb r.ab
    have z₂ : -4*lin p + 6*(r.a+r.c) = 0 :=
      vanishes (Or.inr (Or.inl rfl)) h p _ _ r.ha r.hc r.ac
    have z : (6 : F)*(r.b-r.c) = 0 := by
      calc
        _ = (-4*lin p + 6*(r.a+r.b)) - (-4*lin p + 6*(r.a+r.c)) := by ring
        _ = 0 := by rw [z₁,z₂,sub_zero]
    exact mul_ne_zero (by decide) (sub_ne_zero.mpr r.bc) z

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Trace
end
