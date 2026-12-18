module

public import ConductorDescent.Applications.CensusKeys
import ConductorDescent.Applications.CensusUnits
import ConductorDescent.Applications.CensusHalf

/-!
# Variants of one pair

Use four time multipliers, two digit multipliers, both choices of
adjunction on each row and both orders of the two rows. The construction
needs only that these are allowed moves.
-/

public section

namespace ConductorDescent.Census

/-- A chain of allowed changes of the exponent words. -/
inductive Reaches (P : Words) : Words → Prop where
  | start : Reaches P P
  | translate {Q : Words} (h : Reaches P Q) (u v : ZMod 24) : Reaches P (translate u v Q)
  | dilate {Q : Words} (h : Reaches P Q) {m : ZMod 24} (hm : m * m = 1) :
      Reaches P (dilate m Q)
  | scale {Q : Words} (h : Reaches P Q) {k : ZMod 5} (hk : k ≠ 0) :
      Reaches P (scale k Q)
  | first {Q : Words} (h : Reaches P Q) : Reaches P (adjoint Q.1, Q.2)
  | second {Q : Words} (h : Reaches P Q) : Reaches P (Q.1, adjoint Q.2)
  | swap {Q : Words} (h : Reaches P Q) : Reaches P Q.swap

variable {P Q : Words}

theorem Reaches.valid (h : Reaches P Q) (hv : Valid P) : Valid Q := by
  induction h with
  | start => exact hv
  | translate _ u v ih => exact ih.translate u v
  | dilate _ hm ih => exact ih.dilate hm
  | scale _ hk ih => exact ih.scale hk
  | first _ ih => exact ih.first_adjoint
  | second _ ih => exact ih.second_adjoint
  | swap _ ih => exact ih.swap

theorem Reaches.half (h : Reaches P Q) (hh : Half P) : Half Q := by
  induction h with
  | start => exact hh
  | translate _ u v ih => exact ih.translate u v
  | dilate _ hm ih => exact ih.dilate hm
  | scale _ _ ih => exact ih.scale _
  | first _ ih => exact ih.first_adjoint
  | second _ ih => exact ih.second_adjoint
  | swap _ ih => exact ih.swap

theorem Reaches.key (h : Reaches P Q) : classKey Q = classKey P := by
  induction h with
  | start => rfl
  | translate _ u v ih => exact (classKey_translate _ u v).trans ih
  | dilate _ hm ih => exact (classKey_dilate _ hm).trans ih
  | scale _ hk ih => exact (classKey_scale _ hk).trans ih
  | first _ ih => exact (classKey_first_adjoint _).trans ih
  | second _ ih => exact (classKey_second_adjoint _).trans ih
  | swap _ ih => exact (classKey_swap _).trans ih

/-- A time unit chosen from 1, 5, 7 and 11. -/
@[expose]
def timeChoice (j : Fin 64) : ZMod 24 :=
  if j.val / 16 = 0 then 1 else if j.val / 16 = 1 then 5
    else if j.val / 16 = 2 then 7 else 11

/-- A digit unit chosen from 1 and 2. -/
@[expose]
def digitChoice (j : Fin 64) : ZMod 5 := if j.val / 8 % 2 = 0 then 1 else 2

/-- The six binary choices before taking translations. -/
@[expose]
def variant (P : Words) (j : Fin 64) : Words :=
  let Q := scale (digitChoice j) (dilate (timeChoice j) P)
  let R := if j.val / 4 % 2 = 0 then Q else (adjoint Q.1, Q.2)
  let S := if j.val / 2 % 2 = 0 then R else (R.1, adjoint R.2)
  if j.val % 2 = 0 then S else S.swap

theorem reaches_variant (P : Words) (j : Fin 64) : Reaches P (variant P j) := by
  have hm := (by decide : ∀ j, timeChoice j * timeChoice j = 1) j
  have hk := (by decide : ∀ j, digitChoice j ≠ 0) j
  have he := ((Reaches.start (P := P)).dilate hm).scale hk
  simp only [variant]
  split_ifs
  all_goals
    first
    | exact he
    | exact he.first
    | exact he.second
    | exact he.first.second
    | exact he.swap
    | exact he.first.swap
    | exact he.second.swap
    | exact he.first.second.swap

/-- The set of ordered rotation keys of the 64 chosen variants. -/
@[expose]
def variantKeys (P : Words) : Finset (ℕ × ℕ) :=
  Finset.univ.image fun j => pairKey (variant P j)

end ConductorDescent.Census
