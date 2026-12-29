module

public import Cyc22EraseSplitAmplitude

public section

/- One repeated frequency h, one absent frequency k. Keep the
   value at h as an unspecified complex number common to all
   test holes of THIS probe. It cancels by subtraction. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Trace
open scoped BigOperators Classical
open Dyad

variable {q : ℂ} {A V : Finset G} {b : Bool} {s t : F}

theorem same_bit (d : Bool) (h : F) (hh : h ∈ shared A) : h ∈ layer Aᶜ d := by
  cases d
  · exact (Finset.mem_inter.mp hh).1
  · exact (Finset.mem_inter.mp hh).2

theorem single_exclusive (d : Bool) (h : F) (hh : Split.shared A = {h})
    (j : F) (mem : j ∈ (layer Aᶜ d).erase h) : tag (!d) j ∈ A := by
  obtain ⟨ne,hj⟩ := Finset.mem_erase.mp mem
  by_contra bad
  have hit := (in_layer Aᶜ (!d) j).mpr (Finset.mem_compl.mpr bad)
  have both : j ∈ shared A := by
    cases d
    · exact Finset.mem_inter.mpr ⟨hj,hit⟩
    · exact Finset.mem_inter.mpr ⟨hit,hj⟩
  erw [hh,Finset.mem_singleton] at both
  exact ne both

theorem Probe.shared (p : Probe q A V b s t) (hq : IsPrimitiveRoot q 22)
    {k : F} (miss : k ∈ vacant A) (d : Bool) (h : F) (hh : Split.shared A = {h})
    (y : F) (hole : y ∉ layer V (!b)) :
    let N := (layer Aᶜ d).erase h
    let a := fun j : F => j-h
    stripe q p.x b d h + 2 * (B q N a (k-h) s y - B q N a (k-h) t y) * p.common k =
      11 * (spike q (k-h) s y - spike q (k-h) t y) * p.common k := by
  let N : Finset F := (layer Aᶜ d).erase h
  let a := fun j : F => j-h
  let f (j : F) := chi q (y*h) * (chi q (-(y*j)) * stripe q p.x b d j)
  have in_d := same_bit (A := A) d h (by rw [hh]; exact Finset.mem_singleton_self h)
  have ins : insert h N = layer Aᶜ d := Finset.insert_erase in_d
  have once : f h = stripe q p.x b d h := by
    unfold f
    rw [← mul_assoc,← chi_add hq,add_neg_cancel]
    simp [chi]
  have rest : (∑ j ∈ N, f j) =
      2 * (B q N a (k-h) s y - B q N a (k-h) t y) * p.common k := by
    unfold B
    rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    exact p.exclusive hq miss d h y j (single_exclusive d h hh j hj)
  calc
    _ = ∑ j ∈ insert h N, f j := by
      rw [Finset.sum_insert (show h ∉ N from Finset.notMem_erase _ _),once,rest]
    _ = 11 * (chi q (y*h) * component p.x b y) := by
      rw [ins]
      unfold f
      erw [← Finset.mul_sum,stripe_sum hq p.mem b d y hole]
      ring
    _ = _ := by rw [p.hole_spike hq miss h y]; ring

theorem Probe.cancel (p : Probe q A V b s t) (hq : IsPrimitiveRoot q 22)
    {k : F} (miss : k ∈ vacant A) (d : Bool) (h : F) (hh : Split.shared A = {h})
    (y z : F) (hy : y ∉ layer V (!b)) (hz : z ∉ layer V (!b)) :
    let N := (layer Aᶜ d).erase h
    let a := fun j : F => j-h
    2 * ((B q N a (k-h) s y - B q N a (k-h) t y) -
      (B q N a (k-h) s z - B q N a (k-h) t z)) =
    11 * ((spike q (k-h) s y - spike q (k-h) t y) -
      (spike q (k-h) s z - spike q (k-h) t z)) := by
  let N : Finset F := (layer Aᶜ d).erase h
  let a := fun j : F => j-h
  have ey := p.shared hq miss d h hh y hy
  have ez := p.shared hq miss d h hh z hz
  dsimp only at ey ez ⊢
  apply mul_right_cancel₀ (p.balance hq miss).2
  calc
    _ = (stripe q p.x b d h + 2 * (B q N a (k-h) s y - B q N a (k-h) t y) * p.common k) -
        (stripe q p.x b d h + 2 * (B q N a (k-h) s z - B q N a (k-h) t z) * p.common k) := by
      ring
    _ = _ := by rw [ey,ez]; ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Trace
end
