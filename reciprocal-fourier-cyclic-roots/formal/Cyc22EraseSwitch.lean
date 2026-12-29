module

public import Cyc22EraseSupport

public section

/- One row is replaced, not discarded: the gauge measurement
   v_L occupies the time slot I. All frequency rows stay fixed. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving
open scoped BigOperators Classical

variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

variable {q : ℂ} {k : ↥(roster q)} {h w a : G → ℂ}

/-- Time and frequency labels retained at a live mask. -/
abbrev Slot (q : ℂ) (k : ↥(roster q)) := (↥(A q k)) ⊕ (↥(B q k))

theorem slot_count (ca : (A q k).card = 11) (cb : (B q k).card = 11) :
    Fintype.card G = Fintype.card (Slot q k) := by
  change Fintype.card (ZMod 22) = Fintype.card ((↥(A q k)) ⊕ (↥(B q k)))
  rw [ZMod.card,Fintype.card_sum,Fintype.card_coe,Fintype.card_coe,ca,cb]

/-- Time and frequency evaluations with one time coordinate replaced by a normalization site. -/
@[expose] def row (q : ℂ) (k : ↥(roster q)) (I L : G) (v : G → ℂ) : Slot q k → ℂ
  | .inl i => if i.val = I then v L else v i.val
  | .inr j => fwd q v j.val

/-- Reindexed linear map of the modified time and frequency evaluations. -/
@[expose] def switched (e : G ≃ Slot q k) (I L : G) : (G → ℂ) →ₗ[ℂ] (G → ℂ) where
  toFun v := row q k I L v ∘ e
  map_add' v u := by
    funext i
    change row q k I L (v+u) (e i) =
      row q k I L v (e i) + row q k I L u (e i)
    cases e i with
    | inl s => by_cases h : s.val = I <;> simp [row,h]
    | inr j => simp only [row,fwd,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    funext i
    change row q k I L (c • v) (e i) = c * row q k I L v (e i)
    cases e i with
    | inl s => by_cases h : s.val = I <;> simp [row,h,smul_eq_mul]
    | inr j =>
      simp only [row,fwd,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i' _
      exact mul_left_comm _ _ _

theorem switched_at (e : G ≃ Slot q k) (I L : G) (v : G → ℂ) (s : Slot q k) :
    switched e I L v (e.symm s) = row q k I L v s := by
  change row q k I L v (e (e.symm s)) = _
  rw [e.apply_symm_apply]

/-- Every vector with the prescribed vanishing conditions lies on the reference line. -/
@[expose] def PrimalLine (q : ℂ) (k : ↥(roster q)) (w : G → ℂ) : Prop :=
  ∀ v : G → ℂ,
    (∀ i ∈ A q k, v i = 0) → (∀ j ∈ B q k, fwd q v j = 0) →
      ∃ c : ℂ, ∀ i, v i = c * wave q w i

theorem switch_injective (m : Germ R q k h w) (line : PrimalLine q k w)
    (e : G ≃ Slot q k) (I L : G) (hi : h I ≠ 0) (hl : wave q w L ≠ 0) :
    Function.Injective (switched e I L) := by
  have mem : I ∈ A q k := by
    by_contra no
    exact hi (m.supported.time I (Finset.mem_compl.mpr no))
  intro v u eqn
  have ez : switched e I L (v-u) = 0 := by rw [map_sub,eqn,sub_self]
  have rows (s : Slot q k) : row q k I L (v-u) s = 0 :=
    (switched_at e I L (v-u) s).symm.trans (congrFun ez (e.symm s))
  have light (i : G) (iA : i ∈ A q k) (n : i ≠ I) : (v-u) i = 0 := by
    simpa only [row,ite_eq_right n] using rows (.inl ⟨i,iA⟩)
  have fr (j : G) (jB : j ∈ B q k) : fwd q (v-u) j = 0 :=
    rows (.inr ⟨j,jB⟩)
  have recov : (v-u) I = 0 := m.supported.recover I hi (v-u) light fr
  have tt (i : G) (iA : i ∈ A q k) : (v-u) i = 0 := by
    by_cases n : i = I
    · rw [n,recov]
    · exact light i iA n
  have fixed : (v-u) L = 0 := by
    simpa only [row,ite_true] using rows (.inl ⟨I,mem⟩)
  obtain ⟨c,hc⟩ := line (v-u) tt fr
  have cz : c = 0 := (mul_eq_zero.mp ((hc L).symm.trans fixed)).resolve_right hl
  apply sub_eq_zero.mp
  funext i
  change (v-u) i = 0
  rw [hc i,cz,zero_mul]

end Cyc22.LengthInterface.Erasure.Moving
end
