module

public import Cyc22EraseSplitIsolate

public section

/- Isolate one original time-zero label when the input has one
   occupied bit and fewer than eleven nonzero entries. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split
open scoped BigOperators Classical

variable {q : ℂ} {A V : Finset G} {x : G → ℂ}

/-- Extension of an eleven-position function by zero outside the prescribed parity layer. -/
@[expose] def place (b : Bool) (f : Key → ℂ) (i : G) :=
  if (peel i).1 = b then f (peel i).2 else 0

theorem placed (b d : Bool) (f : Key → ℂ) :
    component (place b f) d = if d=b then f else 0 := by
  funext i
  by_cases h : d=b <;> simp [component,place,peel_tag,h]

theorem place_zero (hq : IsPrimitiveRoot q 22) (b d : Bool) (f : Key → ℂ) (j : Key)
    (hz : shortWave q f j = 0) : fwd q (place b f) (tag d j) = 0 := by
  have z : shortWave q 0 j = 0 := by simp [shortWave]
  rw [physical_split hq,placed,placed]
  cases b <;> simp [z,hz]

theorem vacant_if_missing (hq : IsPrimitiveRoot q 22)
    (two : ExactSupport (wave q x) Aᶜ) {b : Bool} (empty : component x b = 0)
    (d : Bool) (j : Key) (hz : fwd q x (tag d j) = 0) : j ∈ vacant A := by
  have same := same_keys hq two empty
  rw [← wave_read] at two
  have edge (r : Bool) : tag r j ∈ A := by
    by_contra absent
    have tr : j ∈ layer Aᶜ r := (in_layer Aᶜ r j).mpr (Finset.mem_compl.mpr absent)
    have here : j ∈ layer Aᶜ d := by
      cases r <;> cases d <;> simpa only [same] using tr
    exact (two (tag d j)).mpr ((in_layer Aᶜ d j).mp here) hz
  exact Finset.mem_inter.mpr ⟨(in_layer A false j).mpr (edge false),
    (in_layer A true j).mpr (edge true)⟩

/-- Witness isolating one zero of a vector while preserving all its frequency zeros. -/
@[expose] def Isolates (q : ℂ) (x : G → ℂ) : Prop :=
  ∃ (i : G) (v : G → ℂ), x i = 0 ∧ v i ≠ 0 ∧
    (∀ t, x t = 0 → t ≠ i → v t = 0) ∧
    (∀ j, fwd q x j = 0 → fwd q v j = 0)

theorem isolate (hq : IsPrimitiveRoot q 22) (nx : x ≠ 0) (size : V.card < 11)
    (one : ExactSupport x V) (two : ExactSupport (wave q x) Aᶜ)
    (b : Bool) (missing : ¬ 0 < (layer V b).card) : Isolates q x := by
  have empty := absent one missing
  have nonempty : 0 < V.card := by
    by_contra none
    apply nx
    funext i
    change x i = 0
    by_contra nz
    exact none (Finset.card_pos.mpr ⟨i,(one i).mp nz⟩)
  have count := other_bit V b
  have pos : 0 < (layer V (!b)).card := by linarith only [count,nonempty,Nat.le_of_not_lt missing]
  have less := vacancies_lt (A := A) hq one two (!b) pos
  have gap : 0 < ((layer V (!b))ᶜ).card := by
    rw [Finset.card_compl,Fintype.card_fin]
    exact Nat.sub_pos_of_lt (lt_of_le_of_lt (by rw [count]; exact Nat.le_add_left _ _) size)
  obtain ⟨i,hi⟩ := Finset.card_pos.mp gap
  have out := Finset.mem_compl.mp hi
  obtain ⟨f,nz,off,zero⟩ := new_key hq (layer V (!b)) (vacant A) less.le i out
  refine ⟨tag (!b) i,place (!b) f,?_,?_,?_,?_⟩
  · by_contra hit
    exact out ((in_layer V (!b) i).mpr ((one _).mp hit))
  · simpa [place,peel_tag] using nz
  · intro s hs dif
    obtain ⟨⟨d,t⟩,rfl⟩ := address.surjective s
    change x (tag d t) = 0 at hs
    change tag d t ≠ tag (!b) i at dif
    change place (!b) f (tag d t) = 0
    by_cases same : d = (!b)
    · subst d
      have no : t ∉ layer V (!b) :=
        fun m => ((one _).mpr ((in_layer _ _ _).mp m)) hs
      simpa [place,peel_tag] using off t no (fun e => dif (congrArg (tag (!b)) e))
    · simp [place,peel_tag,same]
  · intro s hs
    obtain ⟨⟨d,j⟩,rfl⟩ := address.surjective s
    exact place_zero hq (!b) d f j
      (zero j (vacant_if_missing (A := A) hq two empty d j hs))

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split
end
