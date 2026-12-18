module

public import ConductorDescent.Applications.PentagonRead
public import ConductorDescent.Applications.PureAt
import ConductorDescent.Applications.CycleOccurrences
import ConductorDescent.Boundary.Roots

/-!
# From a split pair to integer constraints

Multiplicity is constant at fixed fifth power in every split
list. Removing the correction at lag zero accounts for the
normalization of the integer equations.
-/

public section

namespace ConductorDescent.Pentagon

variable {q : ℕ} [NeZero q] {ζ : ℂ} {u v : Word q} {A B : CyclicTime 24 → ℂ}

theorem occurrences_of_read (hζ : IsPrimitiveRoot ζ (5*q)) (h : Reads ζ u A)
    (d : Digit q) : occurrences (completedRow A) (read ζ d) = number u d + mark d := by
  have he : 1 = read ζ d ↔ d = 0 := by
    rw [← read_zero (q := q) ζ, (read_injective hζ).eq_iff, eq_comm]
  rw [occurrences_sum, Fintype.sum_option, add_comm, ← Multiplicative.ofAdd.sum_comp]
  simp only [completedRow, Option.elim_none, Option.elim_some, he, number, mark]
  refine congrArg (fun k => k + (if d = 0 then 1 else 0)) ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  change (if A (Multiplicative.ofAdd i) = read ζ d then 1 else 0 : ℕ) =
    if u i = d then 1 else 0
  simp only [h i, (read_injective hζ).eq_iff]

omit [NeZero q] in
private theorem same (hζ : IsPrimitiveRoot ζ (5*q))
    {d e : Digit q} (h : 5*d = 5*e) :
    read ζ d ^ 5 = read ζ e ^ 5 := by rw [← read_fifth hζ, ← read_fifth hζ, h]

theorem Reads.complete (hζ : IsPrimitiveRoot ζ (5*q)) (h : Reads ζ u A)
    (ha : SplitsIntoCycles 5 5 (completedRow A)) : Complete u := by
  intro d e hd
  rw [← occurrences_of_read hζ h, ← occurrences_of_read hζ h]
  exact same_fifth_count ha (same hζ hd)

private theorem products (hζ : IsPrimitiveRoot ζ (5*q)) (h : Reads ζ u A) (t : ZMod 24) :
    Reads ζ (fun i => u i-u (i-t))
      (fun i => A i * star (A (i * Multiplicative.ofAdd (-t)))) := by
  intro i
  change A (Multiplicative.ofAdd i) * star (A (Multiplicative.ofAdd (i + -t))) = _
  rw [← sub_eq_add_neg, h i, h (i-t), read_difference hζ]

private theorem merged (hζ : IsPrimitiveRoot ζ (5*q)) (ha : Reads ζ u A) (hb : Reads ζ v B)
    {t : ZMod 24} (ht : t ≠ 0) (d : Digit q) :
    (occurrences (correctedList A B (Multiplicative.ofAdd (-t))) (read ζ d) : ℤ) =
      level u t d + level v t d := by
  let lag := Multiplicative.ofAdd (-t)
  have he : occurrences (correctedList A B lag) (read ζ d) =
      occurrences (completedRow fun i => A i * star (A (i * lag))) (read ζ d) +
      occurrences (completedRow fun i => B i * star (B (i * lag))) (read ζ d) := by
    simp only [occurrences_sum, Fintype.sum_sum_type, correctedList, Sum.elim_inl, Sum.elim_inr]
    rfl
  unfold lag at he
  rw [he, occurrences_of_read hζ (products hζ ha t), occurrences_of_read hζ (products hζ hb t)]
  rw [Nat.cast_add, level, level, show mark t = 0 from ite_eq_right ht,
    Nat.cast_zero, mul_zero, zero_mul, sub_zero, sub_zero]

theorem pooled_of_split (hζ : IsPrimitiveRoot ζ (5*q)) (ha : Reads ζ u A) (hb : Reads ζ v B)
    (hp : SplitPair 5 A B) : Pooled u v := by
  intro t d e hd
  by_cases ht : t = 0
  · simp only [ht, level_zero]
  have hn : Multiplicative.ofAdd (-t) ≠ 1 := by simpa using ht
  rw [← merged hζ ha hb ht, ← merged hζ ha hb ht, same_fifth_count (hp.2.2.2.2 _ hn) (same hζ hd)]

theorem Criterion.pureAt (h : Criterion q) : PureAt q := by
  intro A B hp ha hb
  have hζ := Boundary.root_primitive (5*q) (NeZero.ne _)
  obtain ⟨u, hu⟩ := readable hζ ha
  obtain ⟨v, hv⟩ := readable hζ hb
  obtain ⟨hx, hy⟩ := h u v (hu.complete hζ hp.2.2.1) (hv.complete hζ hp.2.2.2.1)
    (pooled_of_split hζ hu hv hp)
  exact ⟨hu.pure hζ hx, hv.pure hζ hy⟩

end ConductorDescent.Pentagon
