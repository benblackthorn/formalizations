module

public import Cyc22Shared93Symbol

public section

open scoped BigOperators

namespace Cyc22.Shared93.Dual

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Power moment on a finite set of eleven-residue keys. -/
@[expose] def moment (E : Finset Key) (u : Key → Key) (n : ℕ) : Key :=
  ∑ x ∈ E, u x * x^n

/-- Interpolation on the actual distinct key set;
the only divisions are by x-p with x in the residual set. -/
theorem solve (E : Finset Key) (v : ℕ → Key) :
    ∃ u : Key → Key, ∀ n, n < E.card → moment E u n = v n := by
  induction E using Finset.induction_on generalizing v with
  | empty =>
    refine ⟨fun _ => 0, ?_⟩
    intro n hn
    simp at hn
  | @insert p E hp ih =>
    obtain ⟨w, hw⟩ := ih (fun i => v (i+1) - p*v i)
    let z (x : Key) := w x / (x-p)
    let u (x : Key) := if x = p then v 0 - ∑ k ∈ E, z k else z x
    have ne (x : Key) (hx : x ∈ E) : x ≠ p := fun h => hp (h ▸ hx)
    have prev (x : Key) (hx : x ∈ E) : u x = z x := ite_eq_right (ne x hx)
    have first : moment (insert p E) u 0 = v 0 := by
      have s : (∑ x ∈ E, u x*x^0) = ∑ x ∈ E, z x := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [prev x hx, pow_zero, mul_one]
      rw [moment, Finset.sum_insert hp, s, pow_zero, mul_one,
        show u p = v 0 - ∑ k ∈ E, z k by simp [u], sub_add_cancel]
    have step (n : ℕ) (hn : n < E.card) :
        moment (insert p E) u (n+1) - p*moment (insert p E) u n =
        v (n+1) - p*v n := by
      have eq : moment E w n = v (n+1) - p*v n := hw n hn
      rw [← eq]
      unfold moment
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert hp,
        show u p*p^(n+1)-p*(u p*p^n) = 0 by rw [pow_succ]; ring, zero_add]
      apply Finset.sum_congr rfl
      intro x hx
      have div : u x * (x-p) = w x := by
        rw [prev x hx, show z x = w x / (x-p) by rfl, div_eq_mul_inv, mul_assoc,
          inv_mul_cancel₀ (sub_ne_zero.mpr (ne x hx)),
          mul_one]
      calc
        _ = (u x*(x-p))*x^n := by rw [pow_succ]; ring
        _ = _ := by rw [div]
    refine ⟨u, ?_⟩
    intro n hn
    rw [Finset.card_insert_of_notMem hp] at hn
    induction n with
    | zero => exact first
    | succ i prev =>
      have e := step i (by omega)
      rw [prev (by omega)] at e
      calc
        _ = (moment (insert p E) u (i+1) - p*v i) + p*v i := by ring
        _ = _ := by rw [e, sub_add_cancel]

/-- Chosen weights selecting a single factorial-scaled moment. -/
noncomputable def dual (E : Finset Key) (i : ℕ) : Key → Key :=
  Classical.choose (solve E (fun n => if n=i then Jet.fact i else 0))

theorem dual_at (E : Finset Key) (i n : ℕ) (hn : n < E.card) :
    moment E (dual E i) n = if n=i then Jet.fact i else 0 :=
  Classical.choose_spec (solve E (fun k => if k=i then Jet.fact i else 0)) n hn

/-- Evaluating monomials on at least m distinct original keys gives
a free system, also when some other bit duplicates a key. -/
theorem mono_free {J : Type} {m : ℕ} (E : Finset Key) (hm : m ≤ E.card)
    (read : J → Key) (seen : ∀ x ∈ E, ∃ t : J, read t = x) :
    Change.free (Finset.range m) (fun i t => read t ^ i) := by
  intro v hv i hi
  obtain ⟨u, hu⟩ := solve E (fun n => if n=i then 1 else 0)
  calc
    _ = ∑ j ∈ Finset.range m, if j=i then v j else 0 := by simp [hi]
    _ = ∑ j ∈ Finset.range m, v j * moment E u j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [hu j (by omega)]
      by_cases h : j=i <;> simp [h]
    _ = ∑ x ∈ E, u x * ∑ j ∈ Finset.range m, v j * x^j := by
      simp only [moment, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      obtain ⟨t, rfl⟩ := seen x hx
      have h : (∑ j ∈ Finset.range m, v j * read t ^ j) = 0 := hv t
      rw [h, mul_zero]

end Cyc22.Shared93.Dual
