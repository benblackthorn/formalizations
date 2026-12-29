module

public import Order25OverlapExponent
public import Order25LinesEntries
import Order25LinesCocycle

/-! Relate a column translation of the matrix to an additive shift of its exponent table. -/

public section

namespace Order25.RowIncidence.Physical
open LegendrePairs.Order25.Lines (Axis Square Expo RowArm table tone tone_unit tone_add
  tone_inj normal_step)

variable {H : Square} {X : Expo} (R S : Equiv.Perm Axis)
  (read : ∀ i j, H (R i) (S j) = tone (X i j))

/- Original column permutation U becomes S⁻¹ U S. The complex
multiplier is only reindexed; it is not assumed fifth-root-valued. -/
include read in
theorem align (ha : RowArm (fun i j => H j i)) :
    RowArm (table (fun j i => X i j)) := by
  obtain ⟨U,a,v,hu,hv,⟨x,y,hxy⟩,h⟩ := ha
  refine ⟨S.trans (U.trans S.symm),fun j => a (S j),fun i => v (R i),
    (fun j => hu _),(fun i => hv _),⟨R.symm x,R.symm y,?_⟩,?_⟩
  · simpa only [Equiv.apply_symm_apply] using hxy
  · intro j i
    change tone (X i (S.symm (U (S j)))) = tone (X i j) * a (S j) * v (R i)
    rw [← read,← read,Equiv.apply_symm_apply]
    exact h (S j) (R i)

include read in
theorem left (ha : RowArm (fun i j => H j i)) : Slide X := by
  obtain ⟨T,w,h0,hn,h⟩ := normal_step (align R S read ha)
  refine ⟨T,w,fun j => X o (T j) - X o j,h0,hn,?_⟩
  intro i j
  have e : X i (T j) - X o (T j) = X i j - X o j + w i := h j i
  calc
    X i (T j) = X i (T j) - X o (T j) + X o (T j) := by ring
    _ = _ := by rw [e]; ring

/- Additive normalized witness returns original, independently labelled
unit gains. The nonconstant coordinate moves to R i, not S i. -/
include read in
theorem right (hs : Slide X) : RowArm (fun i j => H j i) := by
  obtain ⟨T,w,b,h0,⟨i,hi⟩,h⟩ := hs
  refine ⟨S.symm.trans (T.trans S),fun j => tone (b (S.symm j)),fun x => tone (w (R.symm x)),
    (fun _ => tone_unit _),(fun _ => tone_unit _),⟨R i,R o,?_⟩,?_⟩
  · dsimp only
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,h0]
    exact fun eq => hi (tone_inj eq)
  · intro j x
    obtain ⟨k,rfl⟩ := S.surjective j
    obtain ⟨u,rfl⟩ := R.surjective x
    change H (R u) (S (T (S.symm (S k)))) =
      H (R u) (S k) * tone (b (S.symm (S k))) * tone (w (R.symm (R u)))
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,read,read,h]
    simp only [tone_add]
    ring

include read in
theorem ordered : RowArm (fun i j => H j i) ↔ Slide X :=
  ⟨left R S read,right R S read⟩

end Order25.RowIncidence.Physical
