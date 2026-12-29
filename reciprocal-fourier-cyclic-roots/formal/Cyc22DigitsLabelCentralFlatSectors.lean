module

public import Cyc22DigitsLabelCentralFlatSingle
public import Cyc22DigitsLabelCentralFlatDirect
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

/-- Recover exactly the front in physical U,V coordinates.
The reverse direction does not assume membership in the front,
or even fitting; it needs the actual rank-ten equality. -/
theorem front_gate {q : C22ProjectiveRoot} {U V : Shore} :
    (U,V) ∈ front q ↔
      U.card = 11 ∧ V.card = 11 ∧
      2 ≤ bandMinority U ∧ bandMinority U < bandMinority V ∧
      bandMinority V ≤ 5 ∧ doubles V < bandMinority U ∧
      (c22OrderedFourierMinor q U V).rank = 10 := by
  rw [front_mem,line_mem,mem_squareMasks,mem_shape]
  change (((U.card = 11 ∧ V.card = 11) ∧ Fits (U,V)) ∧ loss q (sites (U,V)) = 1) ∧
    bandMinority U < bandMinority V ↔ _
  constructor
  · rintro ⟨⟨⟨⟨hu,hv⟩,hf⟩,hl⟩,ho⟩
    obtain ⟨hb,_,he,hr,_⟩ := strict_gate (q := q) hu hv hf ho (by omega)
    simp only [loss_sites] at hl
    refine ⟨hu,hv,hb,ho,he,hr,?_⟩
    change (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ) = 1 at hl
    omega
  · rintro ⟨hu,hv,_,ho,_,hr,hk⟩
    obtain ⟨ha,_,hj⟩ := split_numbers U
    have hd := (split_numbers V).1
    refine ⟨⟨⟨⟨hu,hv⟩,?_⟩,?_⟩,ho⟩
    · change majority U + doubles V ≤ V.card ∧ doubles U + majority V ≤ V.card
      omega
    · rw [loss_sites]
      change (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ) = 1
      omega

/-- Code the three minority ranges with no sign choice, affine
normalization or action on the labels. The code is only interpreted
on the front where b ∈ {2,3,4}, b < e ≤ 5 and r < b. -/
@[expose] def sector (p : Masks) : Fin 8 :=
  if bandMinority p.1 = 2 then
    if doubles p.2 = 0 then 0 else 1
  else if bandMinority p.1 = 3 then
    if doubles p.2 < 2 then 2 else if bandMinority p.2 = 4 then 3 else 4
  else if doubles p.2 = 0 then 5 else if doubles p.2 = 1 then 6 else 7

/-- Forward masks in a specified sector. -/
@[expose] def sectorMasks (q : C22ProjectiveRoot) (k : Fin 8) : Finset Masks :=
  (front q).filter fun p => sector p = k

theorem sector_mem {q : C22ProjectiveRoot} {U V : Shore} {k : Fin 8} :
    (U,V) ∈ sectorMasks q k ↔
      (U.card = 11 ∧ V.card = 11 ∧
        2 ≤ bandMinority U ∧ bandMinority U < bandMinority V ∧
        bandMinority V ≤ 5 ∧ doubles V < bandMinority U ∧
        (c22OrderedFourierMinor q U V).rank = 10) ∧ sector (U,V) = k := by
  rw [sectorMasks,Finset.mem_filter,front_gate]

/-- The extra marker is independent of the marginal statistic.
It contributes once only if the simultaneous test on the same
pair and its actual complement succeeds. -/
@[expose] def taggedPrice (q : C22ProjectiveRoot) (f : ℕ × ℕ → ℤ)
    (z : ℤ) (p : Masks) : ℤ := by
  classical
  exact f (lineBin q p) + if Joint q p then z else 0

theorem tagged_marginal (q : C22ProjectiveRoot) (f : ℕ × ℕ → ℤ) :
    (∑ p ∈ front q, taggedPrice q f 0 p) = directedRead q f := by
  classical
  simp only [taggedPrice,ite_self,add_zero,directedRead]

theorem tagged_joint (q : C22ProjectiveRoot) (S : Finset Masks) :
    (∑ p ∈ S, taggedPrice q (fun _ => 0) 1 p) = ((jointIn q S).card : ℤ) := by
  classical
  simp only [taggedPrice,zero_add,Finset.sum_boole,jointIn]

theorem sector_partition (q : C22ProjectiveRoot) (g : Masks → ℤ) :
    (∑ i : Fin 8, ∑ p ∈ sectorMasks q i, g p) = ∑ p ∈ front q, g p :=
  Finset.sum_fiberwise (front q) sector g

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
