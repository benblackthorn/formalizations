module

public import ConductorDescent.Statements.Boundary
import ConductorDescent.Boundary.Energy
import ConductorDescent.Boundary.Normalization
import ConductorDescent.Boundary.Descent
import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# The inventory and ordered count

A completed normalized row over the prime alphabet is two full cycles.
This gives the inventory and hence every ratio needed to generate `μₚ`.

Every ordered pair comes from a unique normalized pair and two independent phases.
Apply this bijection in both alphabets and use equality of the normalized sets
to compare the ordered counts, including the empty case.
-/

public section

namespace ConductorDescent.Boundary

universe u

private theorem cycle_count {p : ℕ} (pp : p.Prime) {θ z : ℂ}
    (hθ : IsLetter p θ) (hz : IsLetter p z) : (cycleBag p θ).count z = 1 := by
  have nz : θ ≠ 0 := letter_ne_zero pp.ne_zero hθ
  have mem := cycle_mem pp nz (show z ^ p = θ ^ p from Eq.trans hz (Eq.symm hθ))
  have distinct : (cycleBag p θ).Nodup :=
    Multiset.Nodup.map (cycle_entry_injective pp nz) Finset.univ.nodup
  exact Multiset.nodup_iff_count_eq_one.mp distinct z mem

private theorem prime_inventory {G : Type u} [Fintype G] {p : ℕ} (pp : p.Prime) (po : Odd p)
    (n : Fintype.card G = 2 * p - 1) {A : G → ℂ} (s : rowSum A = -1) (hA : IsRow p A) :
    ∀ z ∈ roots p, occurrences A z = (if z = 1 then 1 else 2) := by
  obtain ⟨a, b, ha, hb, eq⟩ := completed_row pp.minFac_eq.symm pp po n hA s
  intro z hz
  have count : (rowBag A).count z = occurrences A z := by
    rw [rowBag, Multiset.count_map]
    simp only [occurrences, eq_comm (a := z), Finset.card, Finset.filter_val]
  have total := congrArg (Multiset.count z) eq
  rw [Multiset.count_cons, count, Multiset.count_add, cycle_count pp ha hz,
    cycle_count pp hb hz] at total
  by_cases e : z = 1 <;> simp [e] at total ⊢ <;> omega

/-! ## Counting independent phase choices -/

variable {G : Type u} [Fintype G] [Group G]

/-- The powers of the standard generator enumerate the phases without repetition. -/
private noncomputable def phaseEquiv {k : ℕ} (hk : k ≠ 0) : Fin k ≃ Phase k := by
  letI : NeZero k := ⟨hk⟩
  have R := root_primitive k hk
  let f (b : Fin k) : Phase k := ⟨root k ^ b.val, letter_pow R.pow_eq_one⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j he
    exact Fin.ext (R.pow_inj i.isLt j.isLt (congrArg Subtype.val he))
  · rintro ⟨z, hz⟩
    obtain ⟨b, hb, he⟩ := R.eq_pow_of_pow_eq_one hz
    exact ⟨⟨b, hb⟩, Subtype.ext he⟩

private abbrev Raw (k : ℕ) (G : Type u) [Fintype G] [Group G] :=
  ↥(legendrePairs k G)

private theorem finite_pairs {k : ℕ} (hk : k ≠ 0) : Finite (Raw k G) := by
  let : Finite (Phase k) := Finite.of_equiv (Fin k) (phaseEquiv hk)
  let f : Raw k G → (G → Phase k) × (G → Phase k) := fun w =>
    (fun i => ⟨w.1.1 i, w.2.1 i⟩, fun i => ⟨w.1.2 i, w.2.2.1 i⟩)
  apply Finite.of_injective f
  intro x y e
  apply Subtype.ext
  apply Prod.ext
  · exact funext fun i => congrArg (fun v : (G → Phase k) × (G → Phase k) => (v.1 i).val) e
  · exact funext fun i => congrArg (fun v : (G → Phase k) × (G → Phase k) => (v.2 i).val) e

private abbrev Normalized (k : ℕ) (G : Type u) [Fintype G] [Group G] :=
  ↥(normalizedPairs k G)

private noncomputable def phaseAction {k : ℕ} (hk : k ≠ 0)
    (v : Normalized k G × (Phase k × Phase k)) : Raw k G :=
  let ⟨w, a, b⟩ := v
  ⟨(phase a.1 w.1.1, phase b.1 w.1.2), phase_row _ a.2 _ w.2.1.1, phase_row _ b.2 _ w.2.1.2.1,
    phase_lags hk a.2 b.2 w.2.1.2.2⟩

omit [Group G] in
private theorem cancel_phases {k : ℕ} (hk : k ≠ 0) (a b : Phase k) (A B : G → ℂ)
    (s : rowSum A = -1) (t : rowSum B = -1) (h : phase a.val A = phase b.val B) :
    a = b ∧ A = B := by
  have eq := congrArg rowSum h
  rw [rowSum_phase, rowSum_phase, s, t] at eq
  have ab : a = b := Subtype.ext (by simpa using eq)
  subst b
  exact ⟨rfl, funext fun i => mul_left_cancel₀ (letter_ne_zero hk a.2) (congrFun h i)⟩

private theorem phaseAction_bijective {k p : ℕ} (hk : 1 < k) (ko : Odd k) (least : p = k.minFac)
    (n : Fintype.card G = 2 * p - 1) :
    Function.Bijective (phaseAction (G := G) ko.pos.ne') := by
  constructor
  · rintro ⟨w, a, b⟩ ⟨v, c, d⟩ hh
    have hA : phase a.1 w.1.1 = phase c.1 v.1.1 := congrArg (fun r : Raw k G => r.1.1) hh
    have hB : phase b.1 w.1.2 = phase d.1 v.1.2 := congrArg (fun r : Raw k G => r.1.2) hh
    obtain ⟨h₁, f₁⟩ := cancel_phases ko.pos.ne' a c _ _ w.2.2.1 v.2.2.1 hA
    obtain ⟨h₂, f₂⟩ := cancel_phases ko.pos.ne' b d _ _ w.2.2.2 v.2.2.2 hB
    exact Prod.ext (Subtype.ext (Prod.ext f₁ f₂)) (Prod.ext h₁ h₂)
  · rintro ⟨⟨A, B⟩, hA, hB, lag⟩
    obtain ⟨⟨a, ⟨ha, s⟩, _⟩, ⟨b, ⟨hb, t⟩, _⟩⟩ :=
      normalizing_phases hk ko least n A B hA hB lag
    let w : Normalized k G := ⟨(phase a A, phase b B),
      ⟨phase_row _ ha _ hA, phase_row _ hb _ hB, phase_lags ko.pos.ne' ha hb lag⟩, s, t⟩
    exact ⟨(w, invPhase ⟨a, ha⟩, invPhase ⟨b, hb⟩),
      Subtype.ext (Prod.ext (undo_phase ko.pos.ne' ha A) (undo_phase ko.pos.ne' hb B))⟩

/-- Undo the two normalizing phases independently. This applies also to an empty set. -/
private theorem count_by_phase {k p : ℕ} (hk : 1 < k) (ko : Odd k) (least : p = k.minFac)
    (n : Fintype.card G = 2 * p - 1) :
    (legendrePairs k G).ncard = k ^ 2 * (normalizedPairs k G).ncard := by
  let raw : (legendrePairs k G).Finite := Set.finite_coe_iff.mp (finite_pairs ko.pos.ne')
  let norm : (normalizedPairs k G).Finite := raw.subset (fun _ h => h.1)
  let : Fintype (Raw k G) := raw.fintype
  let : Fintype (Normalized k G) := norm.fintype
  let : Fintype (Phase k) := Fintype.ofEquiv (Fin k) (phaseEquiv ko.pos.ne')
  let E := Equiv.ofBijective _ (phaseAction_bijective hk ko least n)
  have num : Fintype.card (Phase k) = k := by
    simpa using (Fintype.card_congr (phaseEquiv ko.pos.ne')).symm
  change Nat.card (Raw k G) = k ^ 2 * Nat.card (Normalized k G)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Fintype.card_congr E,
    Fintype.card_prod, Fintype.card_prod, num]
  ring

/-! ## Applying descent -/

/-- The normalized sets coincide entry by entry. Solvability supplies a nontrivial
finite abelian quotient of the index group. -/
theorem normalized_eq {k p : ℕ} (hk : 1 < k) (ko : Odd k) (least : p = k.minFac)
    (n : Fintype.card G = 2 * p - 1) (ft : FeitThompson G) :
    normalizedPairs k G = normalizedPairs p G := by
  classical
  have pp : p.Prime := least ▸ Nat.minFac_prime (by omega)
  have low := pp.two_le
  have odd : Odd (Fintype.card G) := ⟨p - 1, by omega⟩
  have : Group.IsSolvable G := ft odd
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have proper := (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne
  have : Nontrivial (Group.Abelianization G) := QuotientGroup.nontrivial_iff.mpr proper
  have onto : Function.Surjective (Group.Abelianization.of : G →* Group.Abelianization G) :=
    QuotientGroup.mk'_surjective (commutator G)
  have : Finite (Group.Abelianization G) := Finite.of_surjective _ onto
  let : Fintype (Group.Abelianization G) := Fintype.ofFinite _
  ext ⟨A, B⟩
  constructor
  · rintro ⟨⟨hA, hB, lag⟩, sA, sB⟩
    obtain ⟨a, b⟩ := prime_letters (Q := Additive (Group.Abelianization G))
      hk ko least n Group.Abelianization.of onto A B hA hB sA sB lag
    exact ⟨⟨a, b, lag⟩, sA, sB⟩
  · rintro ⟨⟨hA, hB, lag⟩, sA, sB⟩
    have dvd : p ∣ k := least ▸ Nat.minFac_dvd k
    exact ⟨⟨fun i => letter_of_dvd dvd (hA i), fun i => letter_of_dvd dvd (hB i),
      lag⟩, sA, sB⟩

omit [Group G] in
/-- The ratio group of the original row is exactly `μₚ` inside the complex units. -/
private theorem ratio_group_eq {k p : ℕ} (hk : k ≠ 0) {W : G → ℂ}
    (h : HasBoundaryNormalization k p W) : ratioGroup W = rootsOfUnity p ℂ := by
  obtain ⟨a, ⟨ha, _, _⟩, row, counts⟩ := h
  have nz := letter_ne_zero hk ha
  have cancel (x y : G) : phase a W x / phase a W y = W x / W y :=
    mul_div_mul_left _ _ nz
  have full {z : ℂ} (hz : z ∈ roots p) : ∃ x, phase a W x = z := by
    have pos : 0 < occurrences (phase a W) z := by
      rw [counts _ hz]
      split <;> decide
    obtain ⟨x, hx⟩ := Finset.card_pos.mp pos
    exact ⟨x, (Finset.mem_filter.mp hx).2⟩
  unfold ratioGroup
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro z ⟨x, y, _, eq⟩
    change z ∈ rootsOfUnity p ℂ
    rw [mem_rootsOfUnity', eq, ← cancel, div_pow]
    rw [show phase a W x ^ p = 1 from row x, show phase a W y ^ p = 1 from row y, div_one]
  · intro z hz
    obtain ⟨x, hx⟩ := full ((mem_rootsOfUnity' _ _).mp hz)
    obtain ⟨y, hy⟩ := full (one_pow p : (1 : ℂ) ^ p = 1)
    have hwy : W y ≠ 0 := by
      intro e
      simp [phase, e] at hy
    exact Subgroup.subset_closure ⟨x, y, hwy, by rw [← cancel, hx, hy, div_one]⟩

/-- Normalizing before descent gives the inventory. Undoing the phases preserves
every ratio, so each original conductor equals the least prime. -/
theorem row_conclusions {k p : ℕ} (hk : 1 < k) (ko : Odd k) (least : p = k.minFac)
    (n : Fintype.card G = 2 * p - 1) (h : normalizedPairs k G = normalizedPairs p G)
    (A B : G → ℂ) (pair : (A, B) ∈ legendrePairs k G) :
    HasBoundaryNormalization k p A ∧ HasBoundaryNormalization k p B ∧
      rowConductor A = p ∧ rowConductor B = p := by
  have hk' : k ≠ 0 := by omega
  have pp : p.Prime := least ▸ Nat.minFac_prime (by omega)
  let : NeZero p := ⟨pp.ne_zero⟩
  have po := ko.of_dvd_nat (show p ∣ k from least ▸ Nat.minFac_dvd k)
  obtain ⟨hA, hB, lag⟩ := pair
  obtain ⟨⟨a, ⟨ha, sa⟩, ua⟩, ⟨b, ⟨hb, sb⟩, ub⟩⟩ :=
    normalizing_phases hk ko least n A B hA hB lag
  have norm : (phase a A, phase b B) ∈ normalizedPairs p G := by
    rw [← h]
    exact ⟨⟨phase_row _ ha _ hA, phase_row _ hb _ hB, phase_lags hk' ha hb lag⟩, sa, sb⟩
  have left : HasBoundaryNormalization k p A :=
    ⟨a, ⟨ha, sa, fun z hz sz => ua z ⟨hz, sz⟩⟩, norm.1.1,
      prime_inventory pp po n sa norm.1.1⟩
  have right : HasBoundaryNormalization k p B :=
    ⟨b, ⟨hb, sb, fun z hz sz => ub z ⟨hz, sz⟩⟩, norm.1.2.1,
      prime_inventory pp po n sb norm.1.2.1⟩
  refine ⟨left, right, ?_, ?_⟩
  · rw [rowConductor, ratio_group_eq hk' left, Complex.card_rootsOfUnity]
  · rw [rowConductor, ratio_group_eq hk' right, Complex.card_rootsOfUnity]

/-- Comparing the two independent phase counts needs no positivity assumption on
the number of pairs. -/
theorem ordered_count {k p : ℕ} (hk : 1 < k) (ko : Odd k) (least : p = k.minFac)
    (n : Fintype.card G = 2 * p - 1) (h : normalizedPairs k G = normalizedPairs p G) :
    (legendrePairs k G).ncard = (k / p) ^ 2 * (legendrePairs p G).ncard := by
  have pp : p.Prime := least ▸ Nat.minFac_prime (by omega)
  have dvd : p ∣ k := least ▸ Nat.minFac_dvd k
  have po := ko.of_dvd_nat dvd
  rw [count_by_phase hk ko least n, count_by_phase pp.one_lt po pp.minFac_eq.symm n, h,
    ← mul_assoc, ← mul_pow, Nat.div_mul_cancel dvd]

end ConductorDescent.Boundary
