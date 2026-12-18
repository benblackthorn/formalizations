module

public import ConductorDescent.Boundary.Splitting

/-!
# Cosets in the two completed rows and their lag products

The `p`th power labels each coset of the prime alphabet. If each completed row
consists of two `p`-cycles, at most two labels occur in each row.
The corrected list at any nonidentity lag therefore uses at most five. In each
nonidentity coset, the pooled lag products sum to zero and their number is a
multiple of `p`.
-/

public section

namespace ConductorDescent.Boundary

universe u

variable {G : Type u} [Fintype G]

/-- Sites of the possible second cycle outside the prime alphabet. -/
@[expose]
noncomputable def secondSites (p : ℕ) (A : G → ℂ) : Finset G :=
  Finset.univ.filter (fun x => A x ^ p ≠ 1)

private theorem first_cycle {k p : ℕ} (pp : p.Prime) {A : G → ℂ}
    (two : TwoCycles k p (1 ::ₘ rowBag A)) :
    ∃ θ η, IsLetter k η ∧ θ ^ p = 1 ∧ (1 : ℂ) ::ₘ rowBag A = cycleBag p θ + cycleBag p η := by
  obtain ⟨θ, η, hθ, hη, eq⟩ := two
  have one : (1 : ℂ) ∈ cycleBag p θ + cycleBag p η := eq ▸ Multiset.mem_cons_self ..
  rcases Multiset.mem_add.mp one with a | b
  · exact ⟨θ, η, hη, by simpa using (cycle_power pp a).symm, eq⟩
  · exact ⟨η, θ, hθ, by simpa using (cycle_power pp b).symm, eq.trans (add_comm _ _)⟩

/-- Besides the identity coset there is at most one other. When it occurs, the
list of entries in it is exactly one translated prime cycle. -/
theorem row_cosets {k p : ℕ} (pp : p.Prime) {A : G → ℂ}
    (two : TwoCycles k p (1 ::ₘ rowBag A)) :
    ∃ η, IsLetter k η ∧ (∀ x, A x ^ p = 1 ∨ A x ^ p = η ^ p) ∧
      (η ^ p ≠ 1 → (secondSites p A).val.map A = cycleBag p η) := by
  obtain ⟨θ, η, hη, fixed, eq⟩ := first_cycle pp two
  refine ⟨η, hη, ?_, ?_⟩
  · intro x
    have mem : A x ∈ (1 : ℂ) ::ₘ rowBag A :=
      Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ (Finset.mem_univ_val x))
    rw [eq] at mem
    exact (Multiset.mem_add.mp mem).imp (fun h => (cycle_power pp h).trans fixed)
      (cycle_power pp)
  · intro outside
    have part := congrArg (Multiset.filter (fun z : ℂ => z ^ p ≠ 1)) eq
    have lo : (cycleBag p θ).filter (fun z => z ^ p ≠ 1) = 0 :=
      Multiset.filter_eq_nil.mpr (fun _ hz => not_not.mpr ((cycle_power pp hz).trans fixed))
    have hi : (cycleBag p η).filter (fun z => z ^ p ≠ 1) = cycleBag p η :=
      Multiset.filter_eq_self.mpr (fun _ hz => by rw [cycle_power pp hz]; exact outside)
    simpa [secondSites, rowBag, Multiset.filter_map, Finset.filter_val, Function.comp_def,
      lo, hi] using part

variable [Group G]

/-- The part of the lag list in the coset with label `r`. -/
@[expose]
noncomputable def cosetPart (p : ℕ) (A : G → ℂ) (t : G) (r : ℂ) : Multiset ℂ :=
  (products t A).filter (fun z => z ^ p = r)

/-- The label of each lag product is the ratio of its two entry labels. -/
theorem product_power {k p : ℕ} (hk : k ≠ 0) {x y : ℂ} (hy : IsLetter k y) :
    (x * star y) ^ p = x ^ p / y ^ p := by
  rw [star_eq_inv hk hy, ← div_eq_mul_inv, div_pow]

private theorem product_label {k p : ℕ} (hk : k ≠ 0) {W : G → ℂ} (hW : IsRow k W)
    {r : ℂ} (labels : ∀ x, W x ^ p = 1 ∨ W x ^ p = r) {t : G} {z : ℂ}
    (mem : z ∈ products t W) : z ^ p = 1 ∨ z ^ p = r ∨ z ^ p = r⁻¹ := by
  unfold products rowBag at mem
  obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp mem
  rw [product_power hk (hW _)]
  have nz : W (x * t) ^ p ≠ 0 := pow_ne_zero _ (letter_ne_zero hk (hW (x * t)))
  rcases labels x with a | a <;> rcases labels (x * t) with b | b <;>
    simp [a, b]
  exact .inl (b ▸ nz)

/-- A label absent from the three possible product cosets contributes no terms. -/
theorem cosetPart_empty {k p : ℕ} (hk : k ≠ 0) {W : G → ℂ} (hW : IsRow k W)
    {r : ℂ} (labels : ∀ x, W x ^ p = 1 ∨ W x ^ p = r) {γ : ℂ}
    (h : γ ≠ 1) (same : γ ≠ r) (opposite : γ ≠ r⁻¹) (t : G) :
    cosetPart p W t γ = 0 := by
  refine Multiset.filter_eq_nil.mpr ?_
  intro z mem eq
  rcases product_label hk hW labels mem with e | e | e
  · exact h (eq.symm.trans e)
  · exact same (eq.symm.trans e)
  · exact opposite (eq.symm.trans e)

private theorem cosetPart_one {k p : ℕ} (hk : k ≠ 0) {W : G → ℂ} (hW : IsRow k W)
    {γ : ℂ} (h : γ ≠ 1) : cosetPart p W 1 γ = 0 := by
  refine Multiset.filter_eq_nil.mpr ?_
  intro z mem eq
  unfold products rowBag at mem
  obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp mem
  rw [mul_one, product_power hk (hW _), div_self (pow_ne_zero _ (letter_ne_zero hk (hW x)))]
    at eq
  exact h eq.symm

/-- The corrected list at every nonidentity lag consists of four `p`-cycles.
The five possible labels rule out a cycle longer than `2p`. -/
theorem corrected_cycles {k p : ℕ} (ko : Odd k) (least : p = k.minFac)
    (pp : p.Prime) (n : Fintype.card G = 2 * p - 1)
    {A B : G → ℂ} (hA : IsRow k A) (hB : IsRow k B) (pair : LagEquations A B)
    (first : TwoCycles k p (1 ::ₘ rowBag A)) (second : TwoCycles k p (1 ::ₘ rowBag B))
    (t : G) (ht : t ≠ 1) : FourCycles k p (products t A + products t B + {1, 1}) := by
  have hk := ko.pos.ne'
  obtain ⟨a, _, ha, _⟩ := row_cosets pp first
  obtain ⟨b, _, hb, _⟩ := row_cosets pp second
  obtain ⟨mass, parts⟩ := corrected_lag ko least pp n hA hB pair ht
  let X := products t A + products t B + {1, 1}
  let labels : Finset ℂ := {1, a ^ p, (a ^ p)⁻¹, b ^ p, (b ^ p)⁻¹}
  have few : (powerImage p X).card ≤ 5 := by
    apply (Finset.card_le_card (t := labels) ?_).trans
    · exact Finset.card_le_five
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hy)
    rcases Multiset.mem_add.mp hz with hz | hz
    · rcases Multiset.mem_add.mp hz with hz | hz
      · rcases product_label hk hA ha hz with e | e | e <;> simp [labels, e]
      · rcases product_label hk hB hb hz with e | e | e <;> simp [labels, e]
    · simp at hz
      simp [hz, labels]
  exact lag_cycles ko pp least X parts few mass

/-- At a single lag, the two corrections do not affect any nonidentity coset. -/
theorem coset_lag {k p : ℕ} (pp : p.Prime) {A B : G → ℂ} {t : G}
    (four : FourCycles k p (products t A + products t B + {1, 1}))
    {γ : ℂ} (ne : γ ≠ 1) :
    (cosetPart p A t γ).sum + (cosetPart p B t γ).sum = 0 ∧
      p ∣ (cosetPart p A t γ).card + (cosetPart p B t γ).card := by
  have result := four.slices pp γ
  have removed : ({1, 1} : Multiset ℂ).filter (fun z => z ^ p = γ) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro z hz
    simp at hz
    simp [hz, Ne.symm ne]
  simpa only [cosetPart, Multiset.filter_add, removed, add_zero, Multiset.sum_add,
    Multiset.card_add] using result

/-- In each nonidentity coset, both the sum and the count are controlled at every
lag, including the identity lag where that coset is empty. -/
theorem coset_lags {k p : ℕ} (hk : k ≠ 0) (pp : p.Prime)
    {A B : G → ℂ} (hA : IsRow k A) (hB : IsRow k B)
    (four : ∀ t ≠ (1 : G), FourCycles k p (products t A + products t B + {1, 1}))
    {γ : ℂ} (ne : γ ≠ 1) (t : G) :
    (cosetPart p A t γ).sum + (cosetPart p B t γ).sum = 0 ∧
      p ∣ (cosetPart p A t γ).card + (cosetPart p B t γ).card := by
  by_cases ht : t = 1
  · subst t
    simp [cosetPart_one hk hA ne, cosetPart_one hk hB ne]
  exact coset_lag pp (four t ht) ne

end ConductorDescent.Boundary
