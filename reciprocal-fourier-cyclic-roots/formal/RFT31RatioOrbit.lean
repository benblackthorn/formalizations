module

public import RFT31RatioScale
public import RFT31RatioTransform
public import Mathlib.Data.Set.Finite.Lattice

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Ratio

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre Twin T39Parity

variable {A B : Time → Time → ℂ} {x y : Time → ℂ} {w : Time → ℂ}
  {ω u : ℂ} {s : Bool → ℂ}
variable {d : Bool}

theorem possibilities (h : s false ^ 2 = s true ^ 2) :
    s true = s false ∨ s true = -s false := by
  have he : (s true - s false) * (s true + s false) = 0 := by
    calc
      _ = s true ^ 2 - s false ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr h.symm
  exact (mul_eq_zero.mp he).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left

theorem recenter {t : ℂ} (hy : y 0 = 1) (hx : x 0 ≠ 0) (ht : y = t • x) :
    y = dephase 0 x := by
  have hu : t = (x 0)⁻¹ := by
    apply mul_right_cancel₀ hx
    rw [inv_mul_cancel₀ hx]
    exact (congrFun ht 0).symm.trans hy
  exact ht.trans (congrArg (fun c : ℂ => c • x) hu)

theorem atMostTwo (ha : chart A) (hb : chart B) (hd : dual A B)
    (hw : ∀ k, w k ≠ 0) (hx : x ∈ fibre A B w 0) (hy : y ∈ fibre A B w 0)
    (ht : tuple A B focus x = tuple A B focus y) (hn : ¬splitRow x) :
    y = x ∨ y = displaced x := by
  let r := ratio B x y
  have hs : transports x y r := carry ha hb hd hw hx hy ht
  have hf (k : Time) : read A y k = r (parity k) * read A x k :=
    ratioForward hw hy ht k
  rcases possibilities (equalSquares hx.2.1 hy.2.1 hs hn) with he|he
  · have h : y = r false • x := by
      apply readsInjective hd
      funext k
      rw [hf k,read_scale]
      cases parity k <;> simp [he]
    left
    exact (recenter hy.1 (hx.2.1 0) h).trans (by simp [dephase,hx.1])
  · have h : y = r false • flip x := by
      apply readsInjective hd
      funext k
      rw [hf k,read_scale,readFlip ha]
      cases parity k <;> simp [he,sign,RF.T41.Fourteen.Newton.JZero.spin]
    exact Or.inr (recenter hy.1 (hx.2.1 (0+13)) h)

theorem finiteIfNoSplit (hω : IsPrimitiveRoot ω 26) (hc : classified d w)
    (hn : obstruction ω w) : (actual ω w).Finite := by
  let f := tuple (forward ω) (backward ω) focus
  let members := fun t => {y | y ∈ actual ω w ∧ f y = t}
  have ht : (f '' actual ω w).Finite := focused hω hc
  have hq : ∀ t ∈ f '' actual ω w, (members t).Finite := by
    rintro t ⟨x,hx,rfl⟩
    apply (((Set.finite_singleton (displaced x)).insert x).subset)
    rintro y ⟨hy,he⟩
    exact atMostTwo (forwardChart hω) (backwardChart hω) (cyclic_dual hω)
      (nonzero hc) hx hy he.symm (hn x hx)
  apply (ht.biUnion hq).subset
  intro x hx
  exact Set.mem_iUnion₂.mpr ⟨f x,⟨x,hx,rfl⟩,hx,rfl⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Ratio
