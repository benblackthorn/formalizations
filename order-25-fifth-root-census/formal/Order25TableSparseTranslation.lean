module

public import Order25SpectrumInterpolate
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Field.ZMod

/-! Count projective translations of sparse representatives for zero and nonzero coefficient
triples. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
open LegendrePairs.Order25.FifthCensus.ProfileData (entry plain)

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- Anchor-normalized representative of a physical row modulo constants. -/
@[expose] def literalRow (A B C : F) (i : Axis) (j : Axis) : F :=
  entry plain (axes (sparse A B C)) i j -
    entry plain (axes (sparse A B C)) i (0,0)

/-- Anchor-normalized representative of a physical column modulo constants. -/
@[expose] def literalCol (A B C : F) (i : Axis) (j : Axis) : F :=
  entry plain (axes (sparse A B C)) j i -
    entry plain (axes (sparse A B C)) (0,0) i

/-- Addition by a normalized word takes the original projective code onto itself. -/
@[expose] def literalMoves (word : Axis → Axis → F) (v : Axis → F) : Prop :=
  (∀ i, ∃ l, ∀ j, word l j = word i j + v j) ∧
  (∀ l, ∃ i, ∀ j, word l j = word i j + v j)

private theorem row_read (A B C : F) (i j : Axis) :
    literalRow A B C i j =
      i.2*j.1 + i.1*j.2 + sparse A B C (i.1,j.1) := by
  simp [literalRow, entry, plain, axes, sparse]

private theorem col_reflect (A B C : F) : literalCol A B C = literalRow A C B := by
  funext i j
  rw [row_read]
  simp only [literalCol, entry, plain, Equiv.refl_apply, axes, sparse]
  ring

private theorem sparse_step_zero {A B C r : F}
    (nz : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) (L : F → F)
    (h : ∀ s k : F, sparse A B C (s+r,k) -
        sparse A B C (s,k) - sparse A B C (r,k) = L s*k) : r = 0 := by
  by_contra hr
  let E (s k : F) := sparse A B C (s+r,k) -
    sparse A B C (s,k) - sparse A B C (r,k)
  have he (s k : F) : E s k = L s*k := h s k
  have expand (s k : F) :
      E s k = s*r*(2*A + 3*B*(s+r))*k^2 + 2*C*s*r*k^3 := by
    simp only [E, sparse]
    ring
  have coeff (s : F) (hs : s ≠ 0) : 2*A + 3*B*(s+r) = 0 := by
    have e : (2*s*r)*(2*A + 3*B*(s+r)) = 0 := by
      calc
        _ = E s 1 + E s (-1) := by rw [expand s 1, expand s (-1)]; ring
        _ = 0 := by rw [he s 1, he s (-1)]; ring
    exact (mul_eq_zero.mp e).resolve_left
      (mul_ne_zero (mul_ne_zero (by decide : (2:F) ≠ 0) hs) hr)
  have hplus := coeff 1 (by decide)
  have hminus := coeff (-1) (by decide)
  have bzero : (6:F)*B = 0 := by
    calc
      _ = (2*A + 3*B*(1+r)) - (2*A + 3*B*((-1)+r)) := by ring
      _ = 0 := by rw [hplus, hminus, sub_self]
  have hb : B = 0 := (mul_eq_zero.mp bzero).resolve_left (by decide)
  have azero : (2:F)*A = 0 := by simpa only [hb, mul_zero, zero_mul, add_zero] using hplus
  have ha : A = 0 := (mul_eq_zero.mp azero).resolve_left (by decide)
  have czero : (12:F)*C*r = 0 := by
    calc
      _ = E 1 2 - 2 * E 1 1 := by
        rw [expand 1 2, expand 1 1, ha, hb]
        ring
      _ = 0 := by rw [he 1 2, he 1 1]; ring
  have c12 : (12:F)*C = 0 := (mul_eq_zero.mp czero).resolve_right hr
  have hc : C = 0 := (mul_eq_zero.mp c12).resolve_left (by decide)
  exact nz.elim (fun hn => hn ha) (fun hn => hn.elim (fun hnB => hnB hb) (fun hnC => hnC hc))

/-- With any nonzero sparse triple, every projective translation
is exactly a shift of the second row coordinate. -/
theorem literalRow_moves_iff {A B C : F} (nz : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) (v : Axis → F) :
    literalMoves (literalRow A B C) v ↔ ∃ d : F, ∀ j, v j = d*j.1 := by
  constructor
  · intro mv
    obtain ⟨⟨r,d⟩,h0⟩ := mv.1 (0,0)
    have hv (j : Axis) : v j = d*j.1 + r*j.2 + sparse A B C (r,j.1) := by
      have h := h0 j
      simp only [row_read, zero_mul, zero_add] at h
      have hz : sparse A B C (0,j.1) = 0 := by simp [sparse]
      rw [hz, zero_add] at h
      exact h.symm
    classical
    choose next read using mv.1
    have first (s : F) : (next (s,0)).1 = s+r := by
      have h := read (s,0) (0,1)
      rw [hv] at h
      simpa [row_read, sparse] using h
    have step (s k : F) : sparse A B C (s+r,k) - sparse A B C (s,k) -
        sparse A B C (r,k) = (d-(next (s,0)).2)*k := by
      have h := read (s,0) (k,0)
      rw [hv] at h
      simp only [row_read, mul_zero, zero_mul, add_zero, zero_add, first] at h
      calc
        _ = ((next (s,0)).2*k + sparse A B C (s+r,k)) -
              (sparse A B C (s,k) + sparse A B C (r,k)) - (next (s,0)).2*k := by ring
        _ = _ := by rw [h]; ring
    have hr : r = 0 := sparse_step_zero nz _ step
    exact ⟨d, fun j => by simpa [hr,sparse] using hv j⟩
  · rintro ⟨d,hd⟩
    constructor
    · intro i
      refine ⟨(i.1,i.2+d),fun j => ?_⟩
      rw [hd]
      simp only [row_read]
      ring
    · intro l
      refine ⟨(l.1,l.2-d),fun j => ?_⟩
      rw [hd]
      simp only [row_read]
      ring

/-- The column version uses the same physical chart and exchanges the cubic coefficients. -/
theorem literalCol_moves_iff {A B C : F} (nz : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) (v : Axis → F) :
    literalMoves (literalCol A B C) v ↔ ∃ d : F, ∀ j, v j = d*j.1 := by
  rw [col_reflect]
  exact literalRow_moves_iff (nz.elim Or.inl (fun h => Or.inr h.symm)) v

private def shiftsEquiv {word : Axis → Axis → F}
    (law : ∀ v : Axis → F, literalMoves word v ↔ ∃ d : F, ∀ j, v j = d*j.1) :
    {v : Axis → F // literalMoves word v} ≃ F where
  toFun v := v.val (1,0)
  invFun d := ⟨fun j => d*j.1, (law _).2 ⟨d,fun _ => rfl⟩⟩
  left_inv v := by
    obtain ⟨d,hd⟩ := (law _).1 v.property
    apply Subtype.ext
    funext j
    change v.val (1,0)*j.1 = v.val j
    rw [hd (1,0), hd j]
    simp
  right_inv d := mul_one d

/-- Both projective kernels are exactly the five normalized shifts, on the same sparse board. -/
def nonzeroProjectiveShifts {A B C : F} (nz : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) :
    ({v : Axis → F // literalMoves (literalRow A B C) v} ≃ F) ×
    ({v : Axis → F // literalMoves (literalCol A B C) v} ≃ F) :=
  ⟨shiftsEquiv (literalRow_moves_iff nz), shiftsEquiv (literalCol_moves_iff nz)⟩

theorem literalRow_zero_moves_iff (v : Axis → F) :
    literalMoves (literalRow 0 0 0) v ↔ ∃ r d : F, ∀ j, v j = d*j.1+r*j.2 := by
  constructor
  · intro mv
    obtain ⟨⟨r,d⟩,h0⟩ := mv.1 (0,0)
    exact ⟨r,d, fun j => by simpa [row_read, sparse] using (h0 j).symm⟩
  · rintro ⟨r,d,h⟩
    constructor
    · intro i
      refine ⟨(i.1+r,i.2+d),fun j => ?_⟩
      rw [h j]
      simp only [row_read, sparse]
      ring
    · intro l
      refine ⟨(l.1-r,l.2-d),fun j => ?_⟩
      rw [h j]
      simp only [row_read, sparse]
      ring

/-- For the zero triple, two values on the standard basis determine a projective row shift. -/
def zeroRowProjectiveShifts : {v : Axis → F // literalMoves (literalRow 0 0 0) v} ≃ F × F where
  toFun v := (v.val (0,1),v.val (1,0))
  invFun p := ⟨fun j => p.2*j.1+p.1*j.2,
    (literalRow_zero_moves_iff _).mpr ⟨p.1,p.2,fun _ => rfl⟩⟩
  left_inv v := by
    obtain ⟨r,d,h⟩ := (literalRow_zero_moves_iff _).mp v.property
    apply Subtype.ext
    funext j
    change v.val (1,0)*j.1+v.val (0,1)*j.2 = v.val j
    rw [h (1,0),h (0,1),h j]
    simp
  right_inv p := Prod.ext (by simp) (by simp)

theorem nonzero_kernel_cards {A B C : F} (nz : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) :
    Nat.card {v : Axis → F // literalMoves (literalRow A B C) v} = 5 ∧
    Nat.card {v : Axis → F // literalMoves (literalCol A B C) v} = 5 := by
  have hF : Nat.card F = 5 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  exact ⟨(Nat.card_congr (nonzeroProjectiveShifts nz).1).trans hF,
    (Nat.card_congr (nonzeroProjectiveShifts nz).2).trans hF⟩

theorem zero_kernel_cards :
    Nat.card {v : Axis → F // literalMoves (literalRow 0 0 0) v} = 25 ∧
    Nat.card {v : Axis → F // literalMoves (literalCol 0 0 0) v} = 25 := by
  have hF : Nat.card F = 5 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hR : Nat.card {v : Axis → F // literalMoves (literalRow 0 0 0) v} = 25 := by
    rw [Nat.card_congr zeroRowProjectiveShifts, Nat.card_prod, hF]
  exact ⟨hR, by rw [col_reflect]; exact hR⟩

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
end
