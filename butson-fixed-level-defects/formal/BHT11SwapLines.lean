module

public import BHT11SwapDensityStatement
import BHT11DirectSpikeMiss
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

public section

noncomputable section
namespace BHT11SwapDensity.Lines

variable {q : ℕ} [NeZero q]

private def avoid (u : (ZMod q)ˣ) : Finset (ZMod q) :=
  {-1, (u : ZMod q) - 1, -(u : ZMod q) - 1}

private def safe (u : (ZMod q)ˣ) : Finset (ZMod q)ˣ :=
  Finset.univ.filter fun v => (v : ZMod q) ∉ avoid u

private theorem many (u : (ZMod q)ˣ) :
    Fintype.card ((ZMod q)ˣ) - 3 ≤ (safe u).card := by
  let bad := Finset.univ.filter fun v : (ZMod q)ˣ => (v : ZMod q) ∈ avoid u
  have le : bad.card ≤ (avoid u).card :=
    Finset.card_le_card_of_injOn Units.val
      (fun _ hv => (Finset.mem_filter.mp hv).2) (fun _ _ _ _ e => Units.ext e)
  have sz : (avoid u).card ≤ 3 := by
    exact (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (Finset.card_singleton _).le 1)) 1)
  have sum : bad.card + (safe u).card = Fintype.card ((ZMod q)ˣ) := by
    unfold bad safe
    exact (Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun v : (ZMod q)ˣ => (v : ZMod q) ∈ avoid u)).trans (Finset.card_univ)
  omega

private abbrev Label (u : (ZMod q)ˣ) := (ZMod q)ˣ × ↥(safe u)

private def place (u : (ZMod q)ˣ) (v : ↥(safe u)) := 1 + (↑(v.val⁻¹) : ZMod q)
private def freq (u : (ZMod q)ˣ) (v : ↥(safe u)) := -(u : ZMod q) * (↑(v.val⁻¹) : ZMod q)

private def free (x : ZMod q) := x ≠ 0 ∧ x ≠ 1

private theorem three [Nontrivial (ZMod q)] (u : (ZMod q)ˣ)
    (hu : ¬ ((u : ZMod q) = 1 ∨ (u : ZMod q) = -1)) (v : ↥(safe u)) :
    free (place u v) ∧ free (place u v + freq u v) ∧ free (place u v - freq u v) := by
  have good := (Finset.mem_filter.mp v.property).2
  simp only [avoid, Finset.mem_insert, Finset.mem_singleton, not_or] at good
  have a : place u v * (v.val : ZMod q) = (v.val : ZMod q) + 1 := by
    rw [place, add_mul, one_mul, Units.inv_mul, add_comm]
  have b : freq u v * (v.val : ZMod q) = -(u : ZMod q) := by
    rw [freq, mul_assoc, Units.inv_mul, mul_one]
  have f (z : ZMod q) (h : z * (v.val : ZMod q) ≠ 0)
      (k : z * (v.val : ZMod q) ≠ v.val) : free z :=
    ⟨fun e => h (by rw [e, zero_mul]), fun e => k (by rw [e, one_mul])⟩
  refine ⟨f _ ?_ ?_, f _ ?_ ?_, f _ ?_ ?_⟩
  · rw [a]
    exact fun e => good.1 (eq_neg_of_add_eq_zero_left e)
  · rw [a]
    simp
  · rw [add_mul, a, b]
    intro e
    apply good.2.1
    linear_combination e
  · rw [add_mul, a, b]
    intro e
    exact hu (Or.inl (by linear_combination -e))
  · rw [sub_mul, a, b]
    intro e
    apply good.2.2
    linear_combination e
  · rw [sub_mul, a, b]
    intro e
    exact hu (Or.inr (by linear_combination e))


private def point {u : (ZMod q)ˣ} (k : Label u) (s : ZMod q) :
    ZMod q × ZMod q × ZMod q × ZMod q :=
  let x := freq u k.2
  (s, k.1, place u k.2 - s * x * (↑(k.1⁻¹) : ZMod q), x)

omit [NeZero q] in
private theorem unchanged {s y : ZMod q} (h : s = 0 → free y) : fibre s y = y := by
  by_cases hs : s = 0
  · simp only [fibre, ite_eq_left hs, Equiv.swap_apply_of_ne_of_ne (h hs).1 (h hs).2]
  · simp [fibre, hs]

private theorem along [Nontrivial (ZMod q)] {u : (ZMod q)ˣ}
    (hu : ¬ ((u : ZMod q) = 1 ∨ (u : ZMod q) = -1))
    (k : Label u) (s : ZMod q) : step 1 (point k s) = point k (s - (k.1 : ZMod q)) := by
  let x := freq u k.2
  let j := place u k.2
  let y := j - s * x * (↑(k.1⁻¹) : ZMod q)
  obtain ⟨hj, hp, hm⟩ := three u hu k.2
  have at0 : s = 0 → y = j := fun e => by simp [y, e]
  have atd (e : s - (k.1 : ZMod q) = 0) : y = j - x := by
    dsimp only [y]
    rw [sub_eq_zero.mp e, mul_comm (↑k.1 : ZMod q), mul_assoc, Units.mul_inv,
      mul_one]
  have h1 : fibre s y = y := unchanged fun e => (at0 e).symm ▸ hj
  have h2 : (fibre s).symm (y + x) = y + x :=
    (fibre s).symm_apply_eq.mpr (unchanged (s := s) (y := y+x)
      (fun e => by rw [at0 e]; exact hp)).symm
  have h3 : fibre (s - (k.1 : ZMod q)) (y+x) = y+x := unchanged fun e => by
    rw [atd e, sub_add_cancel]
    exact hj
  have h4 : fibre (s - (k.1 : ZMod q)) y = y := unchanged fun e => by rw [atd e]; exact hm
  have h5 : j - (s - (k.1 : ZMod q)) * x * (↑(k.1⁻¹) : ZMod q) = y + x := by
    dsimp only [y]
    rw [sub_mul, sub_mul, mul_comm (↑k.1 : ZMod q), mul_assoc x, Units.mul_inv, mul_one,
      sub_sub_eq_add_sub, add_sub_right_comm]
  change step 1 (s, (↑k.1 : ZMod q), y, x) = (_, _, j - _ * x * _, x)
  simp only [step, inv_one, Units.val_one, one_mul, h1, h2, h3, h4, h5, add_sub_cancel_left]

private theorem missed {u : (ZMod q)ˣ} [Nontrivial (ZMod q)]
    (hu : ¬ ((u : ZMod q) = 1 ∨ (u : ZMod q) = -1))
    (k k' : Label u) (s : ZMod q) : step u (point k 0) ≠ point k' s := by
  have h0 := (three u hu k.2).1
  have ht (v : ↥(safe u)) : place u v + (↑(u⁻¹) : ZMod q) * freq u v = 1 := by
    rw [freq, ← mul_assoc, mul_neg, Units.inv_mul, neg_mul, one_mul, place, add_neg_cancel_right]
  have ha : (fibre 0).symm (fibre 0 (place u k.2) + (↑(u⁻¹) : ZMod q) * freq u k.2) = 0 := by
    rw [unchanged (fun _ => h0), ht, fibre, ite_eq_left rfl,
      Equiv.symm_swap, Equiv.swap_apply_right]
  intro e
  simp only [step, point, zero_mul, sub_zero, ha, Prod.mk.injEq] at e
  have h := e.2.2.1
  rw [← e.1, e.2.1, zero_sub, neg_mul, neg_mul, sub_neg_eq_add] at h
  have one : (0 : ZMod q) = 1 := by
    refine h.trans ?_
    refine Eq.trans ?_ (ht k'.2)
    congr 1
    calc
      _ = (↑(u⁻¹) : ZMod q) * freq u k'.2 * ((k'.1 : ZMod q) * ↑(k'.1⁻¹)) := by ring
      _ = _ := by rw [Units.mul_inv, mul_one]
  exact zero_ne_one one


private theorem unique {u : (ZMod q)ˣ} {k l : Label u}
    (h : point k 0 = point l 0) : k = l := by
  simp only [point, zero_mul, sub_zero, place, Prod.mk.injEq, true_and, add_right_inj] at h
  exact Prod.ext (Units.ext h.1) (Subtype.ext (inv_injective (Units.ext h.2.1)))

/-- Each chosen line is invariant under the identity twist. The other twist
sends its point at zero outside every chosen line. -/
theorem separate (hq : ¬ BHT11Levels.exceptional q)
    (inj : Function.Injective (step (1 : (ZMod q)ˣ))) :
    ∃ (u : (ZMod q)ˣ) (n : ℕ), q.totient * (q.totient - 3) ≤ n ∧
      ∃ (base : Fin n → ZMod q × ZMod q × ZMod q × ZMod q)
        (line : Fin n → ZMod q × ZMod q × ZMod q × ZMod q → ℂ),
        (∀ i p, line i (step 1 p) = line i p) ∧
        (∀ i j, line i (base j) = if i = j then 1 else 0) ∧
        ∀ i j, line i (step u (base j)) = 0 := by
  have large := BHT11Direct.SpikeCheck.large hq
  let : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  obtain ⟨⟨u, hu⟩⟩ := BHT11Direct.SpikeCheck.miss hq
  let n := Fintype.card (Label u)
  let t : Fin n ≃ Label u := (Fintype.equivFin (Label u)).symm
  let line (i : Fin n) (p : ZMod q × ZMod q × ZMod q × ZMod q) : ℂ :=
    if p = point (t i) p.1 then 1 else 0
  refine ⟨u, n, ?_, fun i => point (t i) 0, line, ?_, ?_, ?_⟩
  · unfold n Label
    rw [Fintype.card_prod, Fintype.card_coe, ← ZMod.card_units_eq_totient]
    exact Nat.mul_le_mul_left _ (many u)
  · intro i p
    unfold line
    have e : (step 1 p).1 = p.1 - p.2.1 := by
      rcases p with ⟨s,d,y,x⟩
      simp only [step, inv_one, Units.val_one, one_mul]
    by_cases h : p = point (t i) p.1
    · rw [ite_eq_left h]
      apply ite_eq_left
      have a : step 1 p = step 1 (point (t i) p.1) := congrArg (step 1) h
      rw [along hu] at a
      rw [a]; rfl
    · rw [ite_eq_right h]
      apply ite_eq_right
      intro hp
      have d : p.2.1 = ((t i).1 : ZMod q) :=
        congrArg (fun x : ZMod q × ZMod q × ZMod q × ZMod q => x.2.1) hp
      apply h
      apply inj
      rw [along hu, ← d, ← e]
      exact hp
  · intro i j
    change (if point (t j) 0 = point (t i) 0 then (1 : ℂ) else 0) = _
    have e : point (t j) 0 = point (t i) 0 ↔ i = j :=
      ⟨fun h => (t.injective (unique h)).symm, fun h => by rw [h]⟩
    simp only [e]
  · intro i j
    exact ite_eq_right (missed hu (t j) (t i) _)

end BHT11SwapDensity.Lines
end
