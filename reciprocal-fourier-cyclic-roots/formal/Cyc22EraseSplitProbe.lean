module

public import Cyc22EraseSplitSpike

public section

/- A two-site probe in the original kernel, not an assumed
   choice of vector on either transformed support. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Trace
open scoped BigOperators Classical
open Dyad

variable {q : ℂ} {A V : Finset G} {b : Bool} {s t : F}

/-- Null vector with a nonzero selected component supported on two distinct keys. -/
structure Probe (q : ℂ) (A V : Finset G) (b : Bool) (s t : F) where
  /-- Grid function underlying the two-key probe. -/
  x : G → ℂ
  mem : x ∈ K q A V
  ne : s ≠ t
  off : ∀ i : F, i ≠ s → i ≠ t → component x b i = 0
  live : component x b s ≠ 0 ∨ component x b t ≠ 0

theorem probe (hq : IsPrimitiveRoot q 22)
    (defect : 2 ≤ dim q A V) (cv : V.card = 11)
    (v : (shared A).card ≤ 1) (size : (layer V b).card = 3)
    (hs : s ∈ layer V b) (ht : t ∈ layer V b) (ne : s ≠ t) :
    Nonempty (Probe q A V b s t) := by
  let T := ((layer V b).erase s).erase t
  have card : T.card = 1 := by
    have e := Finset.card_erase_add_one hs
    have f := Finset.card_erase_add_one
      (show t ∈ (layer V b).erase s from Finset.mem_erase.mpr ⟨Ne.symm ne,ht⟩)
    unfold T
    erw [size] at e
    have mid := Nat.add_right_cancel (show ((layer V b).erase s).card + 1 = 2+1 from e)
    exact Nat.add_right_cancel (show T.card + 1 = 1+1 from f.trans mid)
  have weak : (layer V (!b)).card ≤ ((shared A)ᶜ).card := by
    have e := other_bit V b
    rw [Finset.card_compl,Fintype.card_fin]
    exact Nat.le_sub_of_add_le (by linarith only [e,cv,size,v])
  by_contra bad
  let g := selectBit q A V b T
  have bot : LinearMap.ker g = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro x hx
    change g x = 0 at hx
    change x = 0
    apply Subtype.ext
    have off (i : F) (ns : i ≠ s) (it : i ≠ t) : component x.val b i = 0 := by
      by_cases mem : i ∈ layer V b
      · exact congrFun hx ⟨i,Finset.mem_erase.mpr ⟨it,Finset.mem_erase.mpr ⟨ns,mem⟩⟩⟩
      · exact on_bit x.property b i mem
    apply recover hq x.property b weak
    funext i
    change component x.val b i = 0
    by_cases ns : i = s
    · subst i
      by_contra z
      exact bad ⟨⟨x.val,x.property,ne,off,Or.inl z⟩⟩
    by_cases it : i = t
    · subst i
      by_contra z
      exact bad ⟨⟨x.val,x.property,ne,off,Or.inr z⟩⟩
    exact off i ns it
  have step := g.finrank_range_add_finrank_ker
  have hz : Module.finrank ℂ (LinearMap.ker g) = 0 := by rw [bot]; simp
  rw [hz,add_zero] at step
  have cap := (LinearMap.range g).finrank_le
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe,card,step] at cap
  unfold dim at defect
  linarith only [cap,defect]

theorem Probe.row (p : Probe q A V b s t) (hq : IsPrimitiveRoot q 22) (j : F) :
    shortWave q (component p.x b) j =
      chi q (j*s) * component p.x b s + chi q (j*t) * component p.x b t := by
  let row (i : F) := ((q^12)^j.val)^i.val * component p.x b i
  have restrict : (∑ i ∈ ({s,t}:Finset F), row i) = ∑ i : F, row i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have a : i ≠ s := fun e => hi (Finset.mem_insert.mpr (Or.inl e))
    have c : i ≠ t := fun e =>
      hi (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr e)))
    unfold row
    rw [p.off i a c,mul_zero]
  change (∑ i : F, row i) = _
  rw [← restrict,Finset.sum_insert (by simpa using p.ne),Finset.sum_singleton,
    chi_mul hq,chi_mul hq]; rfl

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Trace
end
