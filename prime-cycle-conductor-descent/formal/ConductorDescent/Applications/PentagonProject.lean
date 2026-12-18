module

public import ConductorDescent.Applications.PentagonMap
public import ConductorDescent.Applications.CensusWords
import Mathlib.Algebra.Field.ZMod

/-!
# The projected fifth-root pair

When q is prime to five, reduction of the full digits modulo
five sends every pentagon to a complete set of residues. This
gives the ordinary fifth-root census constraints.
-/

public section

namespace ConductorDescent.Pentagon

/-- Read the residue of an exponent modulo five. -/
@[expose]
def reduce (q : ℕ) : Digit q →+* Digit 1 :=
  ZMod.castHom (dvd_mul_right 5 q) (ZMod 5)

variable {q : ℕ}

theorem reduce_transfer (hq : q.Coprime 5) : Transfer (reduce q) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hn : (q : ZMod 5) ≠ 0 :=
    fun h => (Nat.prime_five.coprime_iff_not_dvd.mp hq.symm)
      ((ZMod.natCast_eq_zero_iff _ _).mp h)
  refine ⟨map_zero _, fun b c _ => ?_⟩
  let x : ZMod 5 := (c-b)/q
  refine ⟨(q : Digit q) * x.val, ?_, fun d => ?_⟩
  · rw [← mul_assoc, ← Nat.cast_ofNat (R := Digit q) (n := 5),
      ← Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have he : reduce q ((q : Digit q) * x.val) = c-b := by
    rw [map_mul, map_natCast, map_natCast]
    change (q : ZMod 5) * x.val = c-b
    rw [ZMod.natCast_zmod_val, mul_div_cancel₀ _ hn]
  rw [map_add, he, add_sub_left_comm, add_eq_left, sub_eq_zero]

private theorem same (a b : Digit 1) : 5*a = 5*b := by
  revert a b
  decide

private theorem total (u : Word 1) : ∑ d, fixed u d = 25 := by
  simp only [fixed, Finset.sum_add_distrib, number]
  rw [Finset.sum_comm]
  simp only [mark, Fintype.sum_ite_eq, Fintype.sum_ite_eq', Finset.sum_const, Finset.card_univ,
    ZMod.card, smul_eq_mul, mul_one]

private theorem single {u : Word 1} (h : Complete u) : Census.Balanced u := by
  intro d
  have he (x : Digit 1) : fixed u x = fixed u d := h _ _ (same x d)
  have hh := total u
  rw [Finset.sum_congr rfl (fun i _ => he i), Finset.sum_const, Finset.card_univ, ZMod.card,
    smul_eq_mul] at hh
  rw [Census.count, Finset.card_filter]
  change fixed u d = 5
  omega

theorem projected_valid {u v : Word 1} (hu : Complete u) (hv : Complete v)
    (h : Pooled u v) : Census.Valid (u,v) := by
  refine ⟨single hu, single hv, fun t ht d => ?_⟩
  let a := differences u (-t)
  let b := differences v (-t)
  have he (x : Digit 1) : fixed a x + fixed b x = fixed a d + fixed b d :=
    pooled_iff.mp h _ (neg_ne_zero.mpr ht) _ _ (same x d)
  have hh := congrArg₂ (· + ·) (total a) (total b)
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun i _ => he i),
    Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hh
  have hm : fixed a d + fixed b d = 10 := by omega
  have hd (w : Word 1) : fixed (differences w (-t)) d =
      Census.count (Census.difference w t) d + mark d := by
    rw [Census.count, Finset.card_filter]
    simp only [fixed, differences, sub_neg_eq_add, number, Census.difference]
    rfl
  unfold a b at hm
  rw [hd, hd] at hm
  change Census.count (Census.difference u t) d + Census.count (Census.difference v t) d +
    (if d = 0 then 2 else 0) = 10
  unfold mark at hm
  by_cases hz : d = 0
  · rw [ite_eq_left hz] at hm ⊢
    omega
  rw [ite_eq_right hz] at hm ⊢
  omega

theorem source_valid [NeZero q] (hq : q.Coprime 5) {u v : Word q}
    (hu : Complete u) (hv : Complete v) (h : Pooled u v) :
    Census.Valid (reduce q ∘ u, reduce q ∘ v) := by
  have hf := reduce_transfer hq
  exact projected_valid (hf.complete hu) (hf.complete hv)
    (hf.pooled h (fun _ _ => map_sub _ _ _) (fun _ _ => map_sub _ _ _))

end ConductorDescent.Pentagon
