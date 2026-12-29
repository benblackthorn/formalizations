module

public import Cyc22FixtureFiveNormalize

public section

/- Either the exact signed relation vanishes or it supplies a
classified three-node determinant at the original inverse root. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.Transport.Cover.Moment

variable {K : Type} [Field K] [CharZero K] {W : K} {x y z : F}
    {M N : Finset F} {a : F → K} {b : K}

omit [CharZero K] in
private theorem two_holes (f : F → K)
    (h : ∀ j, Apart j → f j=0) (j : F) :
    f j = point 1 (f 1) j + point (-1) (f (-1)) j := by
  by_cases p : j=1
  · subst j
    simp [point,show (1:F) ≠ -1 by decide]
  by_cases m : j= -1
  · subst j
    simp [point,p]
  simp [point,p,m,h j ⟨p,m⟩]

theorem disjoint_or_zero (hw : IsPrimitiveRoot W 11)
    (size : N.card=4)
    (cover : ∀ j, j ∈ M ∨ j ∈ N ↔ Apart j)
    (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (hx : a x=0) (hy : a y=0) (hz : a z=0)
    (rel : Left W M N a b) :
    Allowed N {x,y,z} ∨ (b=0 ∧ ∀ t, a t=0) := by
  by_cases hd : folded (wave W) spike N x y z=0
  · have away : Outside N := fun j hj => (cover j).mp (Or.inr hj)
    exact Or.inl (classify_rows hw size away xy xz yz hd)
  have det : det3 W (response W N) x y z ≠ 0 := by
    rw [disjoint_formula hw]
    exact hd
  let f := fun j => forward W a j - b*signedBit N j
  have supported (j : F) (hj : Apart j) : f j = 0 := by
    by_cases n : j ∈ N
    · have t := rel.minus j n
      calc
        _ = forward W a j - b := by simp [f,signedBit,n]; ring
        _ = 0 := t
    · have t := rel.plus j (((cover j).mpr hj).resolve_right n)
      calc
        _ = forward W a j + b := by simp [f,signedBit,n]
        _ = 0 := t
  refine Or.inr (packet_zero hw hx hy hz (f 1) (f (-1)) b
    (signedBit N) (response W N) ?_ (signed_wave hw N) det)
  intro j
  rw [← two_holes f supported j]
  exact (sub_add_cancel (forward W a j) (b*signedBit N j)).symm

end Cyc22.Eleven.Fixture.Transport.Cover.Moment
end
