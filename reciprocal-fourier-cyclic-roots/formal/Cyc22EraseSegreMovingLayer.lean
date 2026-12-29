module

public import Cyc22EraseSegreMovingTop
public import Cyc22EraseSegreFlatPeel

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {s x : R} {K : Finset R} {u : Index → R} {n : ℕ}

/-- Family of elements indexed by a finite subset of the ring. -/
abbrev samples (K : Finset R) : ↥K → R := fun i => i.val

theorem sampled (hx : SpanP s K x) : FibreBasis.Made s (samples K) x := by
  induction hx with
  | @basic x h =>
    let k : ↥K := ⟨x,h⟩
    refine ⟨fun i => if i = k then 1 else 0,?_⟩
    change x = ∑ i : ↥K, ev s (if i = k then 1 else 0) * i.val
    rw [Finset.sum_eq_single k]
    · rw [ite_eq_left rfl,map_one,one_mul]
    · intro i _ ne
      rw [ite_eq_right ne,map_zero,zero_mul]
    · intro bad
      exact (bad (Finset.mem_univ _)).elim
  | zero => exact FibreBasis.Made.zero _ _
  | add _ _ ha hb => exact FibreBasis.Made.add ha hb
  | scale P _ ih => exact FibreBasis.Made.scale P ih

theorem sampled_level (hx : FibreBasis.Made s (samples (window u n)) x) :
    Level s u n x := by
  obtain ⟨f,rfl⟩ := hx
  exact Level.sum s u n (fun i : ↥(window u n) => ev s (f i) * i.val)
    (fun i => Level.scale _ (from_window (.basic i.property))) Finset.univ

/-- A single parameter polynomial, equal to one at the origin, clears
    the entire next layer. No independence of the window is needed. -/
theorem control_layer (N : Powers)
    (drop : ∀ z, ∃ a b, Level s u (N z) a ∧ Level s u (N z + 1) b ∧
      u z ^ (N z+1) = a + s*b) :
    ∃ Q : Param, ev (0:ℂ) Q = 1 ∧
      ∀ x, Level s u (weightSum N+1) x → Level s u (weightSum N) (ev s Q*x) := by
  let K := window u (weightSum N+1)
  let B := samples (window u (weightSum N))
  have step (x : R) (hx : SpanP s K x) : FibreBasis.Pending s B K x := by
    obtain ⟨c,d,hc,hd,eqn⟩ := reduce_layer N drop (from_window hx)
    exact ⟨c,d,sampled (to_window hc),to_window hd,eqn⟩
  obtain ⟨Q,hQ,clear⟩ := FibreBasis.drop_pool K step
  exact ⟨Q,hQ,fun x hx => sampled_level (clear x (to_window hx))⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
end
