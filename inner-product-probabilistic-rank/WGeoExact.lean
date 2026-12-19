module

public import WGeoGrid

/-! # Exact expansion of the grid -/

public section

open Classical OAI.NumberTheory.Transcendence.Tensor

namespace WalshRank.Bridge.Grid

variable {A : Type} {r : ℕ}

private theorem sum_cross [AddCommGroup A] [Fintype A] (b : Walsh A) (f : Bool → PhaseMat A)
    (hf : ∀ x y, f false x y + f true x y = if x = 0 ∧ y = 0 then 1 else 0)
    (σ : Pair A) (v : Gate A) :
    (∑ ε : Bool, cross b (f ε) σ v) =
      if v.1.1 = v.1.2 ∧ v.2.1 = v.2.2 then b.chi v.1.2 v.2.2 else 0 := by
  rw [Fintype.sum_bool, add_comm]
  simp only [cross]
  let dx := v.1.1 + v.1.2
  let dy := v.2.1 + v.2.2
  calc
    _ = b.chi v.1.2 v.2.2 * (f false dx dy + f true dx dy) *
        b.chi dx σ.1 * b.chi dy σ.2 := by
      simp only [dx, dy, mul_add, add_mul]
    _ = _ := by
      rw [hf]
      dsimp only [dx, dy]
      rw [b.add_eq_zero_iff, b.add_eq_zero_iff]
      split
      · rename_i h
        simp [h.1, h.2, b.add_self, b.chi_zero_left]
      · simp

private def straightPath (x : Entry A r) : Path A r :=
  fun c => ((x c.2).1, (x c.1).2)

private theorem enter_straightPath (x : Entry A r) (c : Cell r) :
    enter x (straightPath x) c = straightPath x c := by
  apply Prod.ext
  · by_cases h : 0 < c.1.val <;> simp [enter, straightPath, h]
  · by_cases h : 0 < c.2.val <;> simp [enter, straightPath, h]

private theorem eq_straightPath (x : Entry A r) (w : Path A r)
    (h : ∀ c, enter x w c = w c) : w = straightPath x := by
  have first (j : Fin r) (n : ℕ) (hn : n < r) : (w (⟨n, hn⟩, j)).1 = (x j).1 := by
    induction n with
    | zero =>
      simpa [enter] using (congrArg Prod.fst (h (⟨0, hn⟩, j))).symm
    | succ n ih =>
      have hprev : n < r := Nat.lt_of_succ_lt hn
      calc
        _ = (w (⟨n, hprev⟩, j)).1 := by
          simpa [enter] using (congrArg Prod.fst (h (⟨n + 1, hn⟩, j))).symm
        _ = _ := ih hprev
  have second (i : Fin r) (n : ℕ) (hn : n < r) : (w (i, ⟨n, hn⟩)).2 = (x i).2 := by
    induction n with
    | zero =>
      simpa [enter] using (congrArg Prod.snd (h (i, ⟨0, hn⟩))).symm
    | succ n ih =>
      have hprev : n < r := Nat.lt_of_succ_lt hn
      calc
        _ = (w (i, ⟨n, hprev⟩)).2 := by
          simpa [enter] using (congrArg Prod.snd (h (i, ⟨n + 1, hn⟩))).symm
        _ = _ := ih hprev
  funext c
  rcases c with ⟨i, j⟩
  exact Prod.ext (first j i.val i.isLt) (second i j.val j.isLt)

private theorem sum_branch_score [AddCommGroup A] [Fintype A] [NeZero r]
    (b : Walsh A) (f : Bool → PhaseMat A)
    (hf : ∀ x y, f false x y + f true x y = if x = 0 ∧ y = 0 then 1 else 0)
    (σ : Path A r) (z : Ends A r) :
    (∑ e : Cell r → Bool, score (branch b f σ e) z) =
      if start z = finish z then ∏ c : Cell r, b.chi (start z c.2).1 (start z c.1).2 else 0 := by
  calc
    _ = ∑ w : Path A r, if leave w = finish z then
          (if ∀ c, enter (start z) w c = w c then ∏ c : Cell r, b.chi (w c).1 (w c).2 else 0)
        else 0 := by
      simp only [score, branch]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hend : leave w = finish z
      · simp only [hend, ite_true]
        rw [← Fintype.prod_sum (fun c ε => cross b (f ε) (σ c) (atCell (start z) w c))]
        simp only [sum_cross b f hf, atCell, ← Prod.ext_iff, Fintype.prod_ite_zero]
      · simp [hend]
    _ = _ := by
      rw [Fintype.sum_eq_single (straightPath (start z))]
      · have hleave : leave (straightPath (start z)) = start z := by
          funext i
          rfl
        simp [hleave, enter_straightPath, straightPath]
      · intro w hw
        have hmatch : ¬ ∀ c, enter (start z) w c = w c :=
          fun hm => hw (eq_straightPath (start z) w hm)
        simp only [ite_eq_right hmatch, ite_self]

private theorem chi_sum_left [AddCommGroup A] [Fintype A]
    {ι : Type} (b : Walsh A) (s : Finset ι) (x : ι → A) (y : A) :
    b.chi (∑ i ∈ s, x i) y = ∏ i ∈ s, b.chi (x i) y := by
  induction s using Finset.induction_on with
  | empty => simp [b.chi_zero_left]
  | @insert i s hi ih => simp [hi, b.add, ih]

private theorem grid_phase [AddCommGroup A] [Fintype A] (b : Walsh A) (x : Entry A r) :
    (∏ c : Cell r, b.chi (x c.2).1 (x c.1).2) =
      b.chi (∑ j, (x j).1) (∑ i, (x i).2) := by
  rw [Fintype.prod_prod_type]
  calc
    _ = ∏ i : Fin r, b.chi (∑ j, (x j).1) (x i).2 :=
      Finset.prod_congr rfl fun i _ => (chi_sum_left b Finset.univ (fun j => (x j).1) (x i).2).symm
    _ = _ := by
      rw [b.symm (∑ j, (x j).1) (∑ i, (x i).2), chi_sum_left]
      exact Finset.prod_congr rfl fun i _ => b.symm _ _

private theorem endpoint_wires (z : Ends A r) :
    (∏ i, wire A ℂ (z i).1 * wire A ℂ (z i).2) = if start z = finish z then 1 else 0 := by
  have hwire (i : Fin r) : wire A ℂ (z i).1 * wire A ℂ (z i).2 =
      if start z i = finish z i then 1 else 0 := by
    by_cases hx : (z i).1.1 = (z i).1.2 <;> by_cases hy : (z i).2.1 = (z i).2.2 <;>
      simp [wire, start, finish, Prod.ext_iff, hx, hy]
  simp only [hwire, Fintype.prod_ite_zero, Finset.prod_const_one, funext_iff]

/-- Summing over the two choices at every crossing gives the identity board. -/
theorem grid_exact {A : Type} [AddCommGroup A] [Fintype A] {r : ℕ} [NeZero r]
    (b : Walsh A) (f : Bool → PhaseMat A)
    (hf : ∀ x y, f false x y + f true x y = if x = 0 ∧ y = 0 then 1 else 0)
    (σ : Path A r) (z : Board A r) :
    (∑ e : Cell r → Bool, run b (branch b f σ e) z) = identityBoard A r z := by
  unfold run identityBoard
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  rw [sum_branch_score b f hf, grid_phase, endpoint_wires]
  by_cases h : start z.1 = finish z.1
  · simp only [h, ite_true, adjust, start, b.sq, one_mul]
  · simp [h]

end WalshRank.Bridge.Grid
