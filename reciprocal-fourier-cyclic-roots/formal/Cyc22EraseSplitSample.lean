module

public import Cyc22EraseSplitMinor

public section

/- Pass from zero-padded key vectors to the two literal signed
   samples. Every row is selected in its specified physical bit. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Lowering
open scoped BigOperators Classical

variable {q : ℂ} {m : ℕ}

/-- List of the keys of a finite subset using its finite ordinal enumeration. -/
@[expose] def listOf (S : Finset Key) (i : Fin (Fintype.card ↥S)) : Key :=
  ((Fintype.equivFin ↥S).symm i).val

theorem no_repeat (S : Finset Key) : Function.Injective (listOf S) :=
  fun _ _ h => (Fintype.equivFin ↥S).symm.injective (Subtype.ext h)

theorem rows_in (Z : Finset Key) (h : m ≤ Z.card) :
    ∃ B : Fin m → Key, Function.Injective B ∧ ∀ i, B i ∈ Z := by
  have bound : m ≤ Fintype.card ↥Z := by rwa [Fintype.card_coe]
  let incl (i : Fin m) : Fin (Fintype.card ↥Z) := ⟨i.val,lt_of_lt_of_le i.isLt bound⟩
  refine ⟨fun i => listOf Z (incl i),?_,fun i => ((Fintype.equivFin ↥Z).symm (incl i)).property⟩
  intro i j eqn
  have eqi : incl i = incl j := no_repeat Z eqn
  exact Fin.ext (congrArg (fun x : Fin (Fintype.card ↥Z) => x.val) eqi)

theorem list_sum (q : ℂ) (S : Finset Key) (f : Key → ℂ)
    (off : ∀ t, t ∉ S → f t = 0) (j : Key) :
    evalList q (listOf S) (fun i => f (listOf S i)) j = shortWave q f j := by
  let w (i : Key) := ((q^12)^j.val)^i.val * f i
  have z : ∀ i, i ∉ S → w i = 0 := by
    intro i h
    unfold w
    rw [off i h,mul_zero]
  exact (Fintype.sum_equiv (Fintype.equivFin ↥S).symm
    (fun i => w (listOf S i)) (fun t : ↥S => w t.val)
    (fun _ => rfl)).trans (on_keys S w z)

theorem list_kill (S : Finset Key) (f : Key → ℂ)
    (off : ∀ i, i ∉ S → f i = 0)
    (z : (fun i => f (listOf S i)) = 0) : f = 0 := by
  funext i
  change f i = 0
  by_cases mem : i ∈ S
  · let t : ↥S := ⟨i,mem⟩
    have eqn : listOf S ((Fintype.equivFin ↥S) t) = i :=
      congrArg Subtype.val ((Fintype.equivFin ↥S).symm_apply_apply t)
    have h : f (listOf S ((Fintype.equivFin ↥S) t)) = 0 := congrFun z _
    rwa [eqn] at h
  · exact off i mem

theorem sample_split (hq : IsPrimitiveRoot q 22) (S T U W : Finset Key)
    (h : T.card ≤ S.card) (cu : S.card ≤ U.card) (cw : T.card ≤ W.card)
    (f g : Key → ℂ)
    (fs : ∀ i, i ∉ S → f i = 0) (gt : ∀ i, i ∉ T → g i = 0)
    (neg : ∀ j ∈ U, shortWave q f j - shortWave q g j = 0)
    (pos : ∀ j ∈ W, shortWave q f j + shortWave q g j = 0) :
    f = 0 ∧ g = 0 := by
  obtain ⟨B,bi,bu⟩ := rows_in (m := Fintype.card ↥S) U (by rwa [Fintype.card_coe])
  obtain ⟨D,di,dw⟩ := rows_in (m := Fintype.card ↥T) W (by rwa [Fintype.card_coe])
  have n : Fintype.card ↥T ≤ Fintype.card ↥S := by
    rwa [Fintype.card_coe,Fintype.card_coe]
  have z := mixed_minor hq n B (listOf S) D (listOf T) bi (no_repeat S) di (no_repeat T)
    (fun i => f (listOf S i)) (fun j => g (listOf T j))
    (by
      intro i
      rw [list_sum q S f fs,list_sum q T g gt]
      exact neg _ (bu i))
    (by
      intro j
      rw [list_sum q S f fs,list_sum q T g gt]
      exact pos _ (dw j))
  exact ⟨list_kill S f fs z.1,list_kill T g gt z.2⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Lowering
end
