module

public import PSSeventhDegree

/-! In at least seven variables, two binary cubics vanishing at zero have another common zero. -/

public section
namespace PolynomialSums.Seventh

variable {n : ℕ}

/-- Flip a coordinate missing from both monomials. -/
private theorem mon_pair_sum (hn : 7 ≤ n) (s t : Term n 3) (a b : F) :
    ∑ x : V n, (a * mon x s.val) * (b * mon x t.val) = 0 := by
  have h : (s.val ∪ t.val).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (Finset.card_union_le _ _) (lt_of_le_of_lt
      (Nat.add_le_add s.property t.property) hn)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  simp only [Finset.mem_union, not_or] at hi
  let u : V n := Pi.single i 1
  have miss (x : V n) (r : Finset (Fin n)) (hr : i ∉ r) : mon (x + u) r = mon x r := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := fun h => hr (h ▸ hj)
    simp [u, Pi.single_eq_of_ne hji]
  refine Finset.sum_involution (fun x _ => x + u) ?_ ?_
    (fun _ _ => Finset.mem_univ _) (fun x _ => by
      ext j
      simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero])
  · intro x _
    rw [miss x _ hi.1, miss x _ hi.2, CharTwo.add_self_eq_zero]
  · intro x _ _ h
    have hu : x i + u i = x i + 0 := (congrFun h i).trans (add_zero _).symm
    have h0 := add_left_cancel hu
    simp [u] at h0

private theorem cubic_indicator (f : Coeff n 3) :
    ∃ g : Coeff n 3, ∀ x, eval g x = 1 + eval f x := by
  let c : Term n 3 := ⟨∅, by simp⟩
  refine ⟨Pi.single c 1 + f, fun x => ?_⟩
  simp only [eval, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  simp [Pi.single_apply, c, mon]

/-- The number of common zeros is even. Zero itself is one. -/
theorem common_zero {n : ℕ} {K : Type} [Field K] [Algebra F K]
    (e : V n ≃ₗ[F] K) (hn : 7 ≤ n) (P Q : K →ₗ[F] F) :
    ∃ v : K, v ≠ 0 ∧ P (v ^ 7) = 0 ∧ Q (v ^ 7) = 0 := by
  obtain ⟨p, hp⟩ := degree_three e P
  obtain ⟨q, hq⟩ := degree_three e Q
  obtain ⟨f, hf⟩ := cubic_indicator p
  obtain ⟨g, hg⟩ := cubic_indicator q
  have even : (∑ x : V n, eval f x * eval g x) = 0 := by
    simp only [eval, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun s _ => mon_pair_sum hn s t (f s) (g t)
  by_contra! h
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) (fun x _ hx => ?_)] at even
  · simp [hf, hg, hp, hq] at even
  · rw [hf, hg, hp, hq]
    have bin : ∀ a : F, a = 0 ∨ a = 1 := by decide
    rcases bin (P ((e x) ^ 7)) with ha | ha
    · rcases bin (Q ((e x) ^ 7)) with hb | hb
      · exact (h _ (e.map_ne_zero_iff.mpr hx) ha hb).elim
      · rw [hb, CharTwo.add_self_eq_zero, mul_zero]
    · rw [ha, CharTwo.add_self_eq_zero, zero_mul]

end PolynomialSums.Seventh
