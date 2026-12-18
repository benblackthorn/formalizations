module

public import ConductorDescent.Interval.Small.LargeOdd
import ConductorDescent.Interval.AssemblyBags

/-!
# At most one ratio of prime order between two blocks

The blocks lie in cycles of distinct prime lengths q and r.
Their qr-th powers differ.
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

variable {S T U V : Finset G} {t : G}

variable [Group G]

private theorem cuts_add (hk : k ≠ 0) (row : IsRow k A)
    (qp : q.Prime) (rp : r.Prime) (ne : q ≠ r)
    (l : Block A q S) (u : Block A r T) (h : Packing k (rowBag (correctedList A B t)) L)
    (out : ∀ x ∈ S, ∀ y ∈ T, ∀ m : ℕ, m.Prime → (A x / A y) ^ m = 1 → x ∈ U ∧ y ∈ V) :
    cuts S T t + 2 ≤ L.length + cuts U V t := by
  let W := S.filter fun x => x * t ∈ T
  let bad := U.filter fun x => x * t ∈ V
  have inj := cross_inj hk row qp rp ne l u t
  have le := keep_cost (S := W \ bad) hk h (fun x => A x * star (A (x * t)))
    (fun x _ => Multiset.mem_map.mpr ⟨.inl (some x), mem_univ_val _, rfl⟩)
    (fun m mp => (inj m mp).mono sdiff_subset)
    (fun x hx m hm => by
      obtain ⟨inside, no⟩ := mem_sdiff.mp hx
      obtain ⟨sx, ty⟩ := mem_filter.mp inside
      rw [star_eq_inv hk (row _), ← div_eq_mul_inv]
      exact fun eq => no (mem_filter.mpr (out x sx (x * t) ty m (h.part hm).1 eq)))
  rw [Assembly.corrected, Multiset.count_add] at le
  have two : ({1, 1} : Multiset ℂ).count 1 = 2 := by simp
  rw [two] at le
  change W.card + 2 ≤ L.length + bad.card
  have bound : W.card ≤ (W \ bad).card + bad.card := by
    refine (card_le_card (show W ⊆ W \ bad ∪ bad from ?_)).trans (card_union_le _ _)
    exact fun _ hx => mem_union.mpr (or_iff_not_imp_right.mpr fun miss => mem_sdiff.mpr ⟨hx, miss⟩)
  omega

theorem far_marks (hk : k ≠ 0) (row : IsRow k A)
    (qp : q.Prime) (rp : r.Prime) (ne : q ≠ r)
    (dis : Disjoint S T) (l : Block A q S) (u : Block A r T)
    (diff : ∀ x ∈ S, ∀ y ∈ T, A x ^ (q * r) ≠ A y ^ (q * r)) :
    ∃ bad : G → ℕ, (∑ t ∈ univ.erase 1, cuts S T t) = S.card * T.card ∧
      (∑ t ∈ univ.erase 1, bad t) ≤ 1 ∧
      ∀ (B : G → ℂ) t L, Packing k (rowBag (correctedList A B t)) L →
        cuts S T t + 2 ≤ L.length + bad t := by
  obtain ⟨U, us, s, a⟩ := keep_sites hk row qp rp ne l u
  obtain ⟨V, vt, v, b⟩ := keep_sites hk row rp qp ne.symm u l
  have exceptional (x) (hx : x ∈ S) (y) (hy : y ∈ T) (p : ℕ) (pp : p.Prime)
      (eq : (A x / A y) ^ p = 1) : x ∈ S \ U ∧ y ∈ T \ V := by
    have miss (dvd : p ∣ q * r) : False := by
      have common : (A x / A y) ^ (q * r) = 1 := by
        obtain ⟨w, hw⟩ := dvd
        rw [hw, pow_mul, eq, one_pow]
      rw [div_pow] at common
      exact diff x hx y hy ((div_eq_one_iff_eq
        (pow_ne_zero _ (letter_ne_zero hk (row _)))).mp common)
    refine ⟨mem_sdiff.mpr ⟨hx, fun h => miss ?_⟩, mem_sdiff.mpr ⟨hy, fun h => miss ?_⟩⟩
    · rw [a x h y hy p pp eq]
      exact dvd_mul_right _ _
    rw [b y h x hx p pp (by rw [← inv_div, inv_pow, eq, inv_one])]
    exact dvd_mul_left _ _
  have zero : cuts S T 1 = 0 := by
    have empty : S.filter (fun x => x * 1 ∈ T) = ∅ := eq_empty_iff_forall_notMem.mpr
      fun x h => disjoint_left.mp dis (mem_filter.mp h).1 (by simpa using (mem_filter.mp h).2)
    rw [cuts, empty, card_empty]
  have one : (S \ U).card * (T \ V).card ≤ 1 := by
    rw [card_sdiff_of_subset us, card_sdiff_of_subset vt]
    exact Nat.mul_le_mul (show S.card - U.card ≤ 1 by omega) (show T.card - V.card ≤ 1 by omega)
  refine ⟨cuts (S \ U) (T \ V), ?_, ?_,
    fun _ _ _ h => cuts_add hk row qp rp ne l u h exceptional⟩
  · rw [← cuts_sum, ← sum_erase_add _ _ (mem_univ 1), zero, add_zero]
  rw [← cuts_sum, ← sum_erase_add _ _ (mem_univ 1)] at one
  omega

theorem far_blocks (hk : k ≠ 0) (row : IsRow k A)
    (qp : q.Prime) (rp : r.Prime) (ne : q ≠ r)
    (dis : Disjoint S T) (l : Block A q S) (u : Block A r T)
    (diff : ∀ x ∈ S, ∀ y ∈ T, A x ^ (q * r) ≠ A y ^ (q * r))
    (bound : ∀ t : G, t ≠ 1 → ∃ L, Packing k (rowBag (correctedList A B t)) L ∧ L.length ≤ m + 2) :
    S.card * T.card ≤ (Fintype.card G - 1) * m + 1 := by
  obtain ⟨bad, sum, small, pay⟩ := far_marks hk row qp rp ne dis l u diff
  have at_lag (t : G) (ht : t ∈ univ.erase 1) : cuts S T t ≤ m + bad t := by
    obtain ⟨L, pack, size⟩ := bound t (mem_erase.mp ht).1
    have := pay B t L pack
    omega
  have high := sum_le_sum at_lag
  rw [sum, sum_add_distrib, sum_const, card_erase_of_mem (mem_univ _), card_univ,
    smul_eq_mul] at high
  omega

end ConductorDescent.Interval.Small
