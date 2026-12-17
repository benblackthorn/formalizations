module

public import PSRows
import PSGrowthProducts

/-! Counting row extensions using dimension growth and exceptional columns. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {a m l d q : ℕ}

private def budget (q : ℕ) (P : Submodule F (DualRow l)) : ℕ :=
  (2 * l - Module.finrank F P) / (4 * q)

private theorem budget_mono {P Q : Submodule F (DualRow l)} (h : P ≤ Q) :
    budget q Q ≤ budget q P :=
  Nat.div_le_div_right (Nat.sub_le_sub_left (Submodule.finrank_mono h) _)

private theorem budget_drop (hq : 1 ≤ q) {P Q : Submodule F (DualRow l)}
    (h : Module.finrank F P + 4 * q < Module.finrank F Q) :
    budget q Q + 1 ≤ budget q P := by
  have hdim : Module.finrank F Q ≤ 2 * l := by
    simpa only [DualRow, V, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, two_mul]
      using Q.finrank_le
  unfold budget
  rw [Nat.le_div_iff_mul_le (by omega), Nat.add_mul, one_mul]
  have := Nat.div_mul_le_self (2 * l - Module.finrank F Q) (4 * q)
  omega

private theorem budget_bound (hq : 1 ≤ q) (hl : l = a * q) {P : Submodule F (DualRow l)}
    (hp : ∀ x : V l, ∃ z : V l, (x, z) ∈ P) : budget q P ≤ a / 4 := by
  let f := (LinearMap.fst F (V l) (V l)).comp P.subtype
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨z, hz⟩ := hp x
    exact ⟨⟨(x, z), hz⟩, rfl⟩
  have hdim : l ≤ Module.finrank F P := by
    simpa only [V, Module.finrank_pi, Fintype.card_fin] using
      LinearMap.finrank_le_finrank_of_surjective hf
  calc
    budget q P ≤ l / (4 * q) := Nat.div_le_div_right (by omega)
    _ = a / 4 := by
      rw [hl, mul_comm 4, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ hq]

private def choices (P : Submodule F (DualRow l)) : Finset (DualRow l) :=
  Finset.univ.filter fun r => r ∈ orthogonalRows P

private def saving (d q : ℕ) (X Z : Fin l → V m) : ℕ :=
  2 ^ (exceptionCount d q X Z / 16)

private theorem saving_pos (X Z : Fin l → V m) : 0 < saving d q X Z :=
  Nat.pow_pos (by decide)

/-- For E exceptional columns a small increase saves ⌊E/16⌋ bits before overheads,
possibly zero. A large increase reduces the budget for future large increases. -/
private theorem one_step (hr : OneRowBound d) (hq : 1 ≤ q)
    (X Z : Fin l → V m) (P : Submodule F (DualRow l))
    (hp : ∀ x : V l, ∃ z : V l, (x, z) ∈ P) :
    (∑ r ∈ choices P, saving d q X Z ^ budget q (adjoinRow d X Z P r) * saving d q X Z)
      ≤ 2 ^ (l + 4 * q + 4) * saving d q X Z ^ budget q P := by
  let B := saving d q X Z
  let small (r : DualRow l) := Module.finrank F (adjoinRow d X Z P r) ≤
    Module.finrank F P + 4 * q
  obtain ⟨hall, hsmall⟩ := hr q X Z P hp
  have hR : (choices P).card ≤ 2 ^ l := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hall
    exact hall
  have hS : ((choices P).filter small).card * B ≤ 2 ^ (l + 4 * q + 3) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hsmall
    rw [choices, Finset.filter_filter]
    exact hsmall
  have hb : 0 < B := saving_pos X Z
  calc
    _ ≤ ∑ r ∈ choices P, ((if small r then B else 0) + 1) * B ^ budget q P := by
      apply Finset.sum_le_sum
      intro r _
      by_cases hsmallRow : small r
      · rw [ite_eq_left hsmallRow, mul_comm]
        exact Nat.mul_le_mul (Nat.le_succ B)
          (Nat.pow_le_pow_right hb (budget_mono (show P ≤ adjoinRow d X Z P r from le_sup_left)))
      · rw [ite_eq_right hsmallRow, zero_add, one_mul, ← pow_succ]
        exact Nat.pow_le_pow_right hb (budget_drop hq (lt_of_not_ge hsmallRow))
    _ = (((choices P).filter small).card * B + (choices P).card) * B ^ budget q P := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_filter]
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      have ht := hR.trans (Nat.pow_le_pow_right (by decide) (show l ≤ l + 4 * q + 3 by omega))
      rw [show l + 4 * q + 4 = l + 4 * q + 3 + 1 by rfl, pow_succ, mul_two]
      exact Nat.add_le_add hS ht

private abbrev Arrays (a l : ℕ) := (Fin l → V a) × (Fin l → V a)

private def row (j : Fin a) (p : Arrays a l) : DualRow l :=
  (fun i => p.1 i j, fun i => p.2 i j)

private theorem rows_ext {p p' : Arrays a l} (h : ∀ j, row j p = row j p') : p = p' := by
  apply Prod.ext
  · exact funext fun i => funext fun j => congrFun (congrArg Prod.fst (h j)) i
  · exact funext fun i => funext fun j => congrFun (congrArg Prod.snd (h j)) i

private def extendsInitial (d : ℕ) (e : Fin m ↪ Fin a) (X Z : Fin l → V m)
    (p : Arrays a l) : Prop :=
  project e p.1 = X ∧ project e p.2 = Z ∧ RelationAt d p.1 p.2

/-- All pairs agree off the remaining set of coordinates. Partition by one row and
weight the number of completions by the savings on the remaining rows. -/
private theorem count_remaining (hd : 2 ≤ d) (hr : OneRowBound d) (hq : 1 ≤ q)
    (e : Fin m ↪ Fin a) (X Z : Fin l → V m)
    (s : Finset (Fin a)) (hs : ∀ j ∈ s, j ∉ Set.range e)
    (P : Submodule F (DualRow l)) (hp : ∀ x : V l, ∃ z : V l, (x, z) ∈ P)
    (A : Finset (Arrays a l)) (ha : ∀ p ∈ A, extendsInitial d e X Z p)
    (hfix : ∀ p ∈ A, ∀ p' ∈ A, ∀ j ∉ s, row j p = row j p')
    (horth : ∀ p ∈ A, ∀ j ∈ s, row j p ∈ orthogonalRows P) :
    A.card * saving d q X Z ^ s.card ≤
      (2 ^ (l + 4 * q + 4)) ^ s.card * saving d q X Z ^ budget q P := by
  induction s using Finset.induction_on generalizing P A with
  | empty =>
    rw [Finset.card_empty, pow_zero, mul_one, pow_zero, one_mul]
    exact le_trans (Finset.card_le_one.mpr fun p h p' h' =>
      rows_ext fun j => hfix p h p' h' j (Finset.notMem_empty _))
      (Nat.one_le_pow _ _ (saving_pos X Z))
  | @insert k s hk ih =>
    let B := saving d q X Z
    let C : ℕ := 2 ^ (l + 4 * q + 4)
    let fiber (r : DualRow l) := A.filter fun p => row k p = r
    have hmaps : Set.MapsTo (row k) (A : Set (Arrays a l)) (choices P) := by
      intro p h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, horth p h k (Finset.mem_insert_self ..)⟩
    have hs' : ∀ j ∈ s, j ∉ Set.range e := fun j hj => hs j (Finset.mem_insert_of_mem hj)
    have hf (r : DualRow l) :
        (fiber r).card * B ^ s.card ≤ C ^ s.card * B ^ budget q (adjoinRow d X Z P r) := by
      apply ih hs' (adjoinRow d X Z P r)
      · intro x
        obtain ⟨z, hz⟩ := hp x
        exact ⟨z, (show P ≤ adjoinRow d X Z P r from le_sup_left) hz⟩
      · exact fun p h => ha p (Finset.mem_filter.mp h).1
      · intro p h p' h' j hj
        obtain ⟨hpA, heq⟩ := Finset.mem_filter.mp h
        obtain ⟨hpA', heq'⟩ := Finset.mem_filter.mp h'
        by_cases he : j = k
        · exact he.symm ▸ heq.trans heq'.symm
        · exact hfix p hpA p' hpA' j (by simp [he, hj])
      · intro p h j hj
        obtain ⟨hpA, heq⟩ := Finset.mem_filter.mp h
        obtain ⟨hx, hz, hrel⟩ := ha p hpA
        rw [← hx, ← hz, ← heq]
        exact hrel.orthogonal_adjoin hd (hs' j hj) (hs k (Finset.mem_insert_self ..))
          (fun he => hk (he ▸ hj)) (horth p hpA j (Finset.mem_insert_of_mem hj))
    rw [Finset.card_insert_of_notMem hk, pow_succ, pow_succ,
      Finset.card_eq_sum_card_fiberwise hmaps, ← mul_assoc, Finset.sum_mul, Finset.sum_mul]
    calc
      _ ≤ ∑ r ∈ choices P, C ^ s.card * (B ^ budget q (adjoinRow d X Z P r) * B) := by
        apply Finset.sum_le_sum
        intro r _
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (hf r)
      _ ≤ _ := by
        rw [← Finset.mul_sum, mul_assoc]
        exact Nat.mul_le_mul_left _ (one_step hr hq X Z P hp)

/-- Count extensions of fixed initial arrays, allowing at most one quarter of all rows
to make large increases in dimension. -/
theorem relation_extension_count (hd : 2 ≤ d) (hr : OneRowBound d)
    (hq : 1 ≤ q) (hl : l = a * q) (e : Fin m ↪ Fin a) (X Z : Fin l → V m)
    (hind : LinearIndependent F (fun i => values d (X i)))
    (A : Finset ((Fin l → V a) × (Fin l → V a)))
    (ha : ∀ p ∈ A, project e p.1 = X ∧ project e p.2 = Z ∧ RelationAt d p.1 p.2) :
    A.card * 2 ^ ((a - m) * (exceptionCount d q X Z / 16)) ≤
      2 ^ ((a - m) * (l + 4 * q + 4) + a / 4 * (exceptionCount d q X Z / 16)) := by
  let s := (Finset.univ.map e)ᶜ
  have hs (j : Fin a) : j ∈ s ↔ j ∉ Set.range e := by
    simp [s, Set.mem_range]
  let P := Submodule.span F (Set.range (productRow d X Z))
  have hp : ∀ x : V l, ∃ z : V l, (x, z) ∈ P := initial_products_surjective Z hind
  have hfix : ∀ p ∈ A, ∀ p' ∈ A, ∀ j ∉ s, row j p = row j p' := by
    intro p h p' h' j hj
    obtain ⟨i, rfl⟩ := not_not.mp (mt (hs j).mpr hj)
    obtain ⟨hx, hz, _⟩ := ha p h
    obtain ⟨hx', hz', _⟩ := ha p' h'
    exact Prod.ext (funext fun n => congrFun (congrFun (hx.trans hx'.symm) n) i)
      (funext fun n => congrFun (congrFun (hz.trans hz'.symm) n) i)
  have horth : ∀ p ∈ A, ∀ j ∈ s, row j p ∈ orthogonalRows P := by
    intro p h j hj
    obtain ⟨hx, hz, hrel⟩ := ha p h
    unfold P
    rw [← hx, ← hz]
    exact hrel.orthogonal_initial ((hs j).mp hj)
  have bound := count_remaining hd hr hq e X Z s (fun j => (hs j).mp) P hp A ha hfix horth
  have hcard : s.card = a - m := by
    simp only [s, Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [hcard] at bound
  rw [mul_comm (a - m) (exceptionCount d q X Z / 16), pow_mul]
  refine bound.trans ?_
  conv_rhs => rw [pow_add, mul_comm (a - m), pow_mul, mul_comm (a / 4), pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (saving_pos X Z) (budget_bound hq hl hp))

end PolynomialSums
