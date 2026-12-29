module

public import Cyc22FixtureMomentInvert

public section

/- Signed relations after erasing only nonzero row and column units.
A minority singleton at zero contributes +b on M and -b on N. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.Transport.Cover.Moment

variable {K : Type} [Field K] [CharZero K] {W : K}
    {x y z : F} {a : F → K} {M N : Finset F} {b : K}

/-- Opposite Fourier levels on the positive and negative frequency sets. -/
structure Left (W : K) (M N : Finset F) (a : F → K) (b : K) : Prop where
  plus : ∀ j ∈ M, forward W a j + b = 0
  minus : ∀ j ∈ N, forward W a j - b = 0

theorem no_disjoint (hw : IsPrimitiveRoot W 11)
    (size : N.card=2 ∨ N.card=3)
    (cover : ∀ j, j ∈ M ∨ j ∈ N ↔ Apart j)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : a x=0) (hy : a y=0) (hz : a z=0) (h : Left W M N a b) :
    b=0 ∧ ∀ t, a t=0 := by
  have away : Outside N := fun j hj => (cover j).mp (Or.inr hj)
  let A := forward W a 1+b
  let B := forward W a (-1)+b
  refine packet_zero hw hx hy hz A B b (signedBit N) (response W N)
    ?_ (signed_wave hw N) (disjoint_det hw away size xy xz yz)
  intro j
  by_cases p : j=1
  · subst j
    have absent : (1:F) ∉ N := fun hv => (away _ hv).1 rfl
    have diff : (1:F) ≠ -1 := by decide
    simp [point,signedBit,A,diff,absent]
  by_cases m : j= -1
  · subst j
    have absent : (-1:F) ∉ N := fun hv => (away _ hv).2 rfl
    simp [point,signedBit,B,p,absent]
  by_cases n : j ∈ N
  · have exactB := sub_eq_zero.mp (h.minus j n)
    simp [point,signedBit,p,m,n,exactB]; ring
  · have hm := ((cover j).mpr ⟨p,m⟩).resolve_right n
    have exactA : forward W a j = -b := by
      calc
        _ = forward W a j + b - b := by ring
        _ = _ := by rw [h.plus j hm,zero_sub]
    simp [point,signedBit,p,m,n,exactA]

theorem no_shared (hw : IsPrimitiveRoot W 11) {n : F} (away : Apart n)
    (share : ∃ j, j ∈ M ∧ j ∈ N)
    (cover : ∀ j, j ∈ M ∨ j ∈ N ↔ Apart j ∧ j ≠ n)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : a x=0) (hy : a y=0) (hz : a z=0) (h : Left W M N a b) :
    b=0 ∧ ∀ t, a t=0 := by
  obtain ⟨k,hk,hl⟩ := share
  have zero : b=0 := by
    have twice : 2*b=0 := by
      calc
        _ = (forward W a k + b) - (forward W a k - b) := by ring
        _ = _ := by rw [h.plus k hk,h.minus k hl,sub_self]
    exact (mul_eq_zero.mp twice).resolve_left (by norm_num)
  refine ⟨zero,?_⟩
  have atKey (j : F) (hj : j ∈ M ∨ j ∈ N) : forward W a j = 0 := by
    rcases hj with hM|hN
    · simpa [zero] using h.plus j hM
    · simpa [zero] using h.minus j hN
  have form (j : F) :
      forward W a j = point 1 (forward W a 1) j + point (-1) (forward W a (-1)) j +
        forward W a n * point n 1 j := by
    by_cases p : j=1
    · subst j
      simp [point,away.1.symm,show (1:F)≠ -1 by decide]
    by_cases m : j= -1
    · subst j
      simp [point,p,away.2.symm]
    by_cases hn : j=n
    · subst j
      simp [point,p,m]
    · have t := atKey j ((cover j).mpr ⟨⟨p,m⟩,hn⟩)
      simp [point,p,m,hn,t]
  exact (packet_zero hw hx hy hz (forward W a 1) (forward W a (-1))
    (forward W a n) (point n 1) (fun i => wave W (i*n)) form
    (missing_wave W n) (shared_det hw away xy xz yz)).2

end Cyc22.Eleven.Fixture.Transport.Cover.Moment
end
