module

public import Cyc22EraseSegreMovingLayer

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
open scoped BigOperators Classical

variable {q a : ℂ}

/-- Keep one power of Q for each new product letter. This concerns
    actual polynomial preimages, not a statement on closed points. -/
theorem reduce_track (hq : IsPrimitiveRoot q 22) (a : ℂ) (n : ℕ) (Q : Param)
    (step : let m := (finalPlane q a).moving q;
            ∀ x, Level m.s (entries m) (n+1) x → Level m.s (entries m) n (ev m.s Q*x))
    (x : Track (finalPlane q a) q) :
    let m := (finalPlane q a).moving q
    ∃ j : ℕ, Level m.s (entries m) n (ev m.s Q ^ j * x) := by
  let d := finalPlane q a
  let m := d.moving q
  let E := takeWord d q
  let b := ev m.s Q
  obtain ⟨P,hP⟩ := word_surjective d q x
  rw [← hP]
  clear hP x
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,?_⟩
    change Level m.s (entries m) n (b ^ 0 * E (algebraMap ℂ Words c))
    rw [pow_zero,one_mul,E.commutes]
    exact (Level.scalar _ _ c).weak (Nat.zero_le n)
  | add P T hp ht =>
    obtain ⟨i,hi⟩ := hp
    obtain ⟨j,hj⟩ := ht
    have left := Level.scale (Q^j) hi
    have right := Level.scale (Q^i) hj
    rw [map_pow] at left right
    refine ⟨i+j,?_⟩
    change Level m.s (entries m) n (b^(i+j) * E (P+T))
    have e : b^(i+j) * E (P+T) = b^j * (b^i*E P) + b^i * (b^j*E T) := by
      rw [map_add,pow_add]
      ring
    rw [e]
    exact .add left right
  | mul_X P l hp =>
    obtain ⟨i,hi⟩ := hp
    refine ⟨i+1,?_⟩
    change Level m.s (entries m) n (b^(i+1) * E (P*MvPolynomial.X l))
    rw [map_mul,pow_succ',mul_assoc,← mul_assoc (b^i)]
    exact step _ (hi.mul (moving_letter hq a l))

/-- Uniform finite generation for the *same* final plane used at
    the marked boundary and in the special-length equation. -/
theorem uniform (hq : IsPrimitiveRoot q 22) (rad : Transversality q)
    (k₀ : ↥(roster q)) (ok : Allowed q a) :
    let d := finalPlane q a
    let s := (d.moving q).s
    ∃ (P : Param) (K : Finset (Track d q)), ev (0:ℂ) P = 1 ∧
      ∀ x, ∃ j : ℕ, SpanP s K (ev s P ^ j * x) := by
  let d := finalPlane q a
  let m := d.moving q
  let f := moving_drop hq rad k₀ ok
  let N : Powers := fun z => Classical.choose (f z)
  have drop (z : Index) : ∃ c e, Level m.s (entries m) (N z) c ∧
      Level m.s (entries m) (N z+1) e ∧ entries m z ^ (N z+1) = c + m.s*e :=
    Classical.choose_spec (f z)
  obtain ⟨Q,q0,step⟩ := control_layer N drop
  refine ⟨Q,window (entries m) (weightSum N),q0,?_⟩
  intro x
  obtain ⟨j,hj⟩ := reduce_track hq a (weightSum N) Q step x
  exact ⟨j,to_window hj⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
end
