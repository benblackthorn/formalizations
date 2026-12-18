module

public import ConductorDescent.Applications.MotionReflection

/-!
# Permuting completed lists

The partition of a list is unchanged by reindexing all its
occurrences. For conjugation also reverse the five positions
in each pentagon.
-/

public section

namespace ConductorDescent.Motion

variable {ι : Type*} {r : ℕ} {W X : ι → ℂ} {H K : ι → ℤ}

theorem Partition.read (h : Partition r W H) (e : Equiv.Perm ι)
    (hw : ∀ i, X i = W (e i)) (hh : ∀ i, K i = H (e i)) : Partition r X K := by
  obtain ⟨f, a, b, ha, hf⟩ := h
  refine ⟨f.trans e.symm, a, b, ha, fun i j => ?_⟩
  rw [hw, hh, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact hf i j

theorem Partition.conjugate (h : Partition r W H) :
    Partition r (fun i => star (W i)) (fun i => -H i) := by
  obtain ⟨f, a, b, ha, hf⟩ := h
  let d := (Equiv.swap (1 : Fin 5) 4).trans (Equiv.swap 2 3)
  have hd : ∀ j : Fin 5, 4 * (d j).val % 5 = j.val := by unfold d; decide
  have hζ := (Boundary.root_primitive 5 (by decide)).pow_eq_one
  have hn := Complex.norm_eq_one_of_pow_eq_one hζ (by decide)
  have hs : star (Boundary.root 5) = Boundary.root 5 ^ 4 := by
    rw [Complex.star_def, ← Complex.inv_eq_conj hn]
    apply inv_eq_of_mul_eq_one_left
    rw [← pow_succ]
    exact hζ
  have he (j : Fin 5) : star (Boundary.root 5 ^ (d j).val) = Boundary.root 5 ^ j.val := by
    rw [star_pow, hs, ← pow_mul]
    conv_lhs => arg 2; rw [← Nat.mod_add_div (4 * (d j).val) 5]
    rw [pow_add, pow_mul, hζ, one_pow, mul_one, hd]
  refine ⟨(Equiv.prodCongr (.refl _) d).trans f, fun i => star (a i), fun i => -b i,
    fun i => by rw [norm_star, ha], fun i j => ?_⟩
  change star (W (f (i, d j))) = _ ∧ -H (f (i, d j)) = _
  rw [(hf _ _).1, (hf _ _).2, star_mul, he, mul_comm]
  exact ⟨rfl, rfl⟩

variable {A B : CyclicTime 29 → ℂ} {U V : Heights} {q : ℕ}

theorem Partition.row (h : Partition 6 (completedRow A) (completed U))
    (e : Equiv.Perm (CyclicTime 29)) : Partition 6 (completedRow (A ∘ e)) (completed (U ∘ e)) :=
  h.read (Equiv.optionCongr e) (fun i => by cases i <;> rfl) (fun i => by cases i <;> rfl)

theorem Partition.mirrored (h : Partition 6 (completedRow B) (completed V)) :
    Partition 6 (completedRow (Pooled.adjoint B)) (completed (reverse V)) := by
  apply h.conjugate.read (Equiv.optionCongr (Equiv.inv _))
  · rintro (_ | i)
    · exact (star_one _).symm
    rfl
  rintro (_ | i)
  · exact neg_zero.symm
  rfl

theorem Frame.swap (h : Frame A B U V q) : Frame B A V U q := by
  refine ⟨h.second, h.first, h.rows.symm, fun t ht => ?_⟩
  exact (h.lags t ht).read (Equiv.sumComm _ _) (fun i => by cases i <;> rfl)
    (fun i => by cases i <;> rfl)

end ConductorDescent.Motion
