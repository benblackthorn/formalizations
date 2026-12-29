module

public import Cyc22EraseSplitPhysical

public section

/- The retained row and column keys may coincide across layers.
   The discarded-coordinate readout acts on the entire actual kernel. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Lowering
open scoped Classical

variable {q : ℂ} {A V : Finset G}

/-- Linear restriction of a null vector to two lists on opposite parity layers. -/
def port (q : ℂ) (A V : Finset G) (b : Bool) (D E : Finset Key) :
    K q A V →ₗ[ℂ] ((↥D ⊕ ↥E) → ℂ) where
  toFun z := Sum.elim (fun i => component z.val b i.val)
    (fun j => component z.val (!b) j.val)
  map_add' _ _ := by funext a; cases a <;> rfl
  map_smul' _ _ := by funext a; cases a <;> rfl

theorem discarded (hq : IsPrimitiveRoot q 22) (A V : Finset G)
    (b d : Bool) (S T : Finset Key)
    (sub : S ⊆ layer V b) (sub' : T ⊆ layer V (!b)) (h : T.card ≤ S.card)
    (cu : S.card ≤ (layer A d).card) (cw : T.card ≤ (layer A (!d)).card) :
    dim q A V ≤ ((layer V b).card - S.card) + ((layer V (!b)).card - T.card) := by
  let D := layer V b \ S
  let E := layer V (!b) \ T
  let g := port q A V b D E
  have bot : LinearMap.ker g = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro z hz
    change g z = 0 at hz
    change z = 0
    apply Subtype.ext
    apply physical_zero hq z.property b d S T h cu cw
    · intro i hi
      by_cases mem : i ∈ layer V b
      · exact congrFun hz (.inl ⟨i,Finset.mem_sdiff.mpr ⟨mem,hi⟩⟩)
      · exact on_bit z.property b i mem
    · intro j hj
      by_cases mem : j ∈ layer V (!b)
      · exact congrFun hz (.inr ⟨j,Finset.mem_sdiff.mpr ⟨mem,hj⟩⟩)
      · exact on_bit z.property (!b) j mem
  have step := g.finrank_range_add_finrank_ker
  have hbot : Module.finrank ℂ (LinearMap.ker g) = 0 := by rw [bot]; simp
  rw [hbot,add_zero] at step
  have cap := (LinearMap.range g).finrank_le
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_sum,Fintype.card_coe,
    Fintype.card_coe] at cap
  have cd : D.card = (layer V b).card - S.card := Finset.card_sdiff_of_subset sub
  have ce : E.card = (layer V (!b)).card - T.card := Finset.card_sdiff_of_subset sub'
  rw [cd,ce,step] at cap
  exact cap

theorem holes (A : Finset G) (b : Bool) :
    (layer A b).card + (layer Aᶜ b).card = 11 := by
  have eqn : layer Aᶜ b = (layer A b)ᶜ := by
    ext i
    simp only [in_layer,Finset.mem_compl]
  have le := Finset.card_le_univ (layer A b)
  rw [Fintype.card_fin] at le
  rw [eqn,Finset.card_compl,Fintype.card_fin]
  rw [Nat.add_comm]
  exact Nat.sub_add_cancel le

private theorem trim (a p c : ℕ) (h : p+c=11) :
    a-min a p = (a+c)-11 := by
  rw [← h,Nat.add_sub_add_right]
  rcases le_total a p with k | k
  · rw [min_eq_left k,Nat.sub_self,Nat.sub_eq_zero_of_le k]
  · rw [min_eq_right k]

private theorem gap_budget {a b c d n : ℕ} (s : a+b=n) (t : c+d=n)
    (h : n≤11) :
    (a+d)-11 + ((b+c)-11) = max (a-c) (c-a) - (11-n) := by
  have cut (r : ℕ) : (n+r)-11 = r-(11-n) := by
    have g := Nat.sub_add_cancel h
    calc
      (n+r)-11 = (r+n)-((11-n)+n) := by rw [Nat.add_comm n r,g]
      _ = r-(11-n) := Nat.add_sub_add_right _ _ _
  rcases le_total a c with ac | ca
  · have left : (a+d)-11=0 := Nat.sub_eq_zero_of_le
      ((Nat.add_le_add_right ac d).trans (t.le.trans h))
    have right : b+c = n+(c-a) := by
      rw [← s]
      calc
        b+c = b+((c-a)+a) := by rw [Nat.sub_add_cancel ac]
        _ = a+b+(c-a) := by simp only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
    rw [left,zero_add,right,cut,Nat.sub_eq_zero_of_le ac,zero_max]
  · have right : (b+c)-11=0 := Nat.sub_eq_zero_of_le
      ((Nat.add_le_add_left ca b).trans ((Nat.add_comm b a).le.trans (s.le.trans h)))
    have left : a+d = n+(a-c) := by
      rw [← t]
      calc
        a+d = ((a-c)+c)+d := by rw [Nat.sub_add_cancel ca]
        _ = c+d+(a-c) := by simp only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
    rw [right,add_zero,left,cut,Nat.sub_eq_zero_of_le ca,max_zero]

/-- Here b is a short occupied input bit, d a short occupied output bit. -/
theorem dimension (hq : IsPrimitiveRoot q 22) (A V : Finset G) (b d : Bool)
    (same : V.card = (Aᶜ).card) (size : V.card ≤ 11)
    (bv : (layer V b).card ≤ (layer V (!b)).card)
    (da : (layer Aᶜ d).card ≤ (layer Aᶜ (!d)).card) :
    dim q A V ≤
      max ((layer V b).card - (layer Aᶜ d).card)
          ((layer Aᶜ d).card - (layer V b).card) - (11 - V.card) := by
  let m := min (layer V (!b)).card (layer A d).card
  let n := min (layer V b).card (layer A (!d)).card
  obtain ⟨S,sub,sm⟩ := Finset.exists_subset_card_eq
    (show m ≤ (layer V (!b)).card from min_le_left _ _)
  obtain ⟨T,sub',tn⟩ := Finset.exists_subset_card_eq
    (show n ≤ (layer V b).card from min_le_left _ _)
  have hs := holes A d
  have ht := holes A (!d)
  have sv := other_bit V b
  have sa := other_bit Aᶜ d
  have fitLayers : (layer A (!d)).card ≤ (layer A d).card := by
    apply Nat.le_of_not_gt
    intro g
    have bad : (layer A d).card + (layer Aᶜ d).card <
        (layer A (!d)).card + (layer Aᶜ (!d)).card :=
      (Nat.add_lt_add_right g _).trans_le (Nat.add_le_add_left da _)
    rw [hs,ht] at bad
    exact (Nat.lt_irrefl _) bad
  have fit : T.card ≤ S.card := by
    rw [tn,sm]
    exact min_le_min bv fitLayers
  have cu : S.card ≤ (layer A d).card := sm.le.trans (min_le_right _ _)
  have cw : T.card ≤ (layer A (!d)).card := tn.le.trans (min_le_right _ _)
  have flip : (!(!b)) = b := by cases b <;> rfl
  have rest := discarded hq A V (!b) d S T sub (by rw [flip]; exact sub') fit cu cw
  rw [flip] at rest
  have sv' : (layer V b).card + (layer V (!b)).card = V.card :=
    by exact sv.symm
  have sa' : (layer Aᶜ d).card + (layer Aᶜ (!d)).card = V.card := by
    rw [same]
    exact sa.symm
  have budget := gap_budget sv' sa' size
  rw [sm,tn] at rest
  change dim q A V ≤
    ((layer V (!b)).card-min (layer V (!b)).card (layer A d).card) +
    ((layer V b).card-min (layer V b).card (layer A (!d)).card) at rest
  rw [trim _ _ _ hs,trim _ _ _ ht] at rest
  exact rest.trans_eq ((Nat.add_comm _ _).trans budget)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Lowering
