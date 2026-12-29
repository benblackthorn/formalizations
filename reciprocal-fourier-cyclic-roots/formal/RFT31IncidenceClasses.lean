module

public import RFT31IncidenceOrder
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed

open ShortRelation
open scoped Classical

variable {n : ℕ} [NeZero n] {ω : ℂ} {x v : ZMod n → ℂ} {d C : ℕ}

theorem group_cut {ι : Type} {s : Finset ι} {z : ι → ℂ} {a : ι → ℤ} {M : ℕ}
    (u : ι → ℤ) (r : ℤ) (hg : grouped s a z M)
    (he : ∀ i j, z i ^ M = z j ^ M → u i = u j) :
    weighted (s.filter fun i => u i = r) a z = 0 := by
  let v := s.filter fun i => u i = r
  let f (i : ι) := z i ^ M
  have hm : ∀ i ∈ v, f i ∈ v.image f := fun _ hi => Finset.mem_image_of_mem f hi
  change (∑ i ∈ v, (a i : ℂ) * z i) = 0
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_eq_zero ?_
  intro c hc
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
  have hjr : u j = r := (Finset.mem_filter.mp hj).2
  have hv : v.filter (fun i => f i = f j) = piece s z M (f j) := by
    ext i
    simp only [v, piece, Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · exact fun h => ⟨⟨h.1, (he i j h.2).trans hjr⟩, h.2⟩
  rw [hv]
  exact hg (f j)

theorem selected_jump (x v : ZMod n → ℂ) (b : ZMod n → ℤ) (h : ZMod n)
    (d : ℕ) {r : ℤ} (hr : r ≠ 0) :
    weighted (Finset.univ.filter (fun i => jump b h d i = r))
      (coeff n d) (phase x v h d) =
      ∑ j, if b (j + h) - b j = r then x (j + h) / x j else 0 := by
  rw [weighted, Finset.sum_filter]
  simp [Fintype.sum_sum_type, jump, phase, coeff, Ne.symm hr]

theorem constraints_vanish (hx : torsion x) (hv : torsion v) (hr : relation x v d)
    {b : ZMod n → ℤ} (hb : ∀ r : Constraint x v d, jump b r.h d r.i = jump b r.h d r.j) :
    vanishing x b := by
  intro h r hne
  by_cases hh : h = 0
  · subst h
    simp [Ne.symm hne]
  rw [← selected_jump x v b h d hne]
  apply group_cut _ _ (lag_grouped hx hv hr h hh)
  exact fun i j he => hb ⟨h, i, j, hh, he⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed
