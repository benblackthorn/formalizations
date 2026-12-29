module

public import Cyc22EraseSplitOrbit

public section

/- Do not move or normalize the two time sites. Retain their labels,
   and record the actual common frequency hole h in both coefficients. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Dyad
open scoped BigOperators Classical
open Polynomial

variable {q : ℂ} {A V : Finset G} {x : G → ℂ}

theorem reversed : ∀ t : F, (reverseKey t : F) = -t := by
  have neg_tag : ∀ t : F, -tag false t = tag false (-t) := by decide
  intro t
  have both := congrArg peel ((reverse_tag false t).symm.trans (neg_tag t))
  erw [peel_tag,peel_tag] at both
  exact congrArg Prod.snd both

/-- Character at a scaled difference from the base residue. -/
@[expose] def atom (q : ℂ) (h a j : F) := chi q (a * (j-h))

theorem read_sheet (q : ℂ) (W : Finset G) (h a : F) :
    spectrum q W h a =
      (∑ j ∈ layer W false, atom q h a j) - ∑ j ∈ layer W true, atom q h a j := by
  simp only [spectrum,sheet,map_sub,map_sum,map_pow,aeval_X,atom,chi]

theorem shift (hq : IsPrimitiveRoot q 22) (b d : Bool) (h s l j : F) :
    phase q (-(tag (!b) l)) (tag d j) * phase q (tag d j) (tag b s) =
      (if d then -1 else 1) * chi q (-(l*h)) * atom q h (s-l) j * chi q (h*s) := by
  erw [Disjoint.transfer hq]
  have e : aeval (q^12) (Disjoint.term s l j) = chi q ((-l)*j+j*s) := by
    rw [chi_add hq,chi_mul hq,chi_mul hq,← reversed l]
    unfold Disjoint.term
    erw [map_pow, aeval_X]
    simp only [pow_add, pow_mul, chi]
    rfl
  rw [e,show (-l)*j+j*s = -(l*h)+(s-l)*(j-h)+h*s by ring,
    chi_add hq,chi_add hq]
  unfold atom
  ring

/-- Layer entry modulated by the base character. -/
@[expose] def amp (q : ℂ) (x : G → ℂ) (b : Bool) (h s : F) :=
  chi q (h*s) * x (tag b s)

theorem two_sites (hq : IsPrimitiveRoot q 22) (hx : x ∈ K q A V)
    (b : Bool) (s t : F) (ne : s ≠ t) (pair : layer V b = {s,t}) (j : F) :
    shortWave q (component x b) j = amp q x b j s + amp q x b j t := by
  let row (i : Key) := ((q^12)^j.val)^i.val * component x b i
  have trunc : (∑ i ∈ layer V b, row i) = ∑ i : Key, row i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    unfold row
    rw [on_bit hx b i hi,mul_zero]
  change (∑ i : Key, row i) = _
  erw [← trunc,pair,Finset.sum_insert (fun mem => ne (Finset.mem_singleton.mp mem)),
    Finset.sum_singleton]
  unfold amp
  rw [chi_mul hq j s,chi_mul hq j t]; rfl

theorem vacancy (hq : IsPrimitiveRoot q 22) (hx : x ∈ K q A V)
    (b : Bool) (s t : F) (ne : s ≠ t) (pair : layer V b = {s,t})
    (h : F) (vh : h ∈ vacant A) : amp q x b h t = -amp q x b h s := by
  have z := empty_key hq hx b h vh
  rw [two_sites hq hx b s t ne pair] at z
  calc
    _ = amp q x b h s + amp q x b h t - amp q x b h s := by ring
    _ = _ := by rw [z,zero_sub]

theorem input_pair (hq : IsPrimitiveRoot q 22) (hx : x ∈ K q A V)
    (empty : (paired Aᶜ).card = 0)
    (b : Bool) (s t : F) (ne : s ≠ t) (pair : layer V b = {s,t})
    (d : Bool) (j : F) (hj : j ∈ layer Aᶜ d) :
    fwd q x (tag d j) = 2 * (phase q (tag d j) (tag b s) * x (tag b s) +
      phase q (tag d j) (tag b t) * x (tag b t)) := by
  have e := Disjoint.isolate_bit hq x b d j
  rw [hx.2 _ (Disjoint.other_zero empty d j hj),mul_zero,add_zero] at e
  erw [e,two_sites hq hx b s t ne pair,tag_phase hq,tag_phase hq]
  unfold amp
  rw [chi_mul hq j s,chi_mul hq j t]
  unfold chi
  ring_nf
  rfl

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Dyad
end
