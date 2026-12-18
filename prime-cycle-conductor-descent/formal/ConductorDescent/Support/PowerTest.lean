module

public import ConductorDescent.Statements.RangeAgreement
import ConductorDescent.Support.Cycles.Lists
import ConductorDescent.Support.UniformLengths
import ConductorDescent.Further.Range.Collapse
import ConductorDescent.Applications.ProjectedEnergy

/-!
# The power sum attached to the given list of cycles
-/

public section

namespace ConductorDescent

open Boundary ConductorDescent.Interval Interval.Time Further.Range Finset
open scoped Classical

universe u

variable {k p r : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

private theorem evaluated {U : List CycleData} {X : Multiset ℂ}
    (h : Decomposes k X U) (all : ∀ c ∈ U, c.1 = r) :
    X.card = U.length * r ∧ (X.map (· ^ r)).sum = r * (U.map fun c => c.2 ^ r).sum := by
  induction U generalizing X with
  | nil => rw [h.2]; simp
  | cons c U ih =>
    obtain ⟨cp, _, _, Y, rfl, tail⟩ := Decomposes.cons_iff.mp h
    obtain ⟨eq, rest⟩ := List.forall_mem_cons.mp all
    subst r
    obtain ⟨len, sum⟩ := ih tail rest
    have same : (cycleBag c.1 c.2).map (· ^ c.1) =
        (cycleBag c.1 c.2).map (fun _ => c.2 ^ c.1) :=
      Multiset.map_congr rfl fun _ hz => cycle_power cp hz
    rw [Multiset.card_add, card_cycleBag, len, List.length_cons, Nat.succ_mul, add_comm]
    refine ⟨rfl, ?_⟩
    rw [Multiset.map_add, Multiset.sum_add, same, Multiset.map_const', card_cycleBag,
      Multiset.sum_replicate, nsmul_eq_mul, sum, List.map_cons, List.sum_cons, mul_add]

private theorem energy_of_absence {L : G → List CycleData} (hk : 0 < k)
    (ha : IsRow k A) (hb : IsRow k B) (rp : r.Prime) (split : LagLists k A B L)
    (miss : ∀ t : G, t ≠ 1 → ∀ c ∈ L t, c.1 ≠ r) :
    let a := rowSum (fun x => A x ^ r)
    let b := rowSum (fun x => B x ^ r)
    b * star b + a * star a = 2 := by
  have vanish (t : G) (ht : t ∈ univ.erase 1) :
      ((rowBag (correctedList A B t)).map (· ^ r)).sum = 0 := by
    have ne := (mem_erase.mp ht).1
    have D := (split t ne).restrict_lengths (P := (· ≠ r)) (miss t ne)
    exact D.powered fun _ cp _ h => (Nat.coprime_primes rp cp).mpr h.symm
  have ident := projected_identity hk ha hb r
  rw [sum_eq_zero vanish, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_ofNat] at ident
  intro a b
  rw [add_comm, Complex.star_def, Complex.mul_conj, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  exact sub_eq_zero.mp ident.symm

theorem positive_power_test :
  ∀ (G : Type u) [Group G] [Fintype G] (k p : ℕ), LargeRange k p (Fintype.card G) →
    ∀ s : ℕ, s.Prime → s ∣ k →
    ∀ A : G → ℂ, IsRow k A → rowSum A = 1 → ∀ U, SignedPacking k A U →
    (∀ c ∈ U, c.1 = s) →
      let W := (U.map fun c => c.2 ^ s).sum
      0 < U.length ∧ U.length < p ∧ W ≠ 0 ∧
      rowSum (fun i => A i ^ s) = 1 + s * W ∧
      ∀ B : G → ℂ, IsRow k B → ∀ L, LagLists k A B L →
        ∃ t, t ≠ 1 ∧ ∃ c ∈ L t, c.1 = s := by
  rintro G _ _ k p ⟨hk, least, lo, size, small⟩ s sp sd A ha pos U dec all W
  rcases dec with ⟨neg, _⟩ | ⟨_, X, eq, cov⟩
  · rw [pos] at neg
    norm_num at neg
  have ps := least.trans_le (Nat.minFac_le_of_dvd sp.two_le sd)
  have kp : 0 < k := by omega
  have short : Fintype.card G < p ^ 2 := by have := small.short lo; omega
  have plus : Plus k s A := ⟨pos, X, by rw [Multiset.singleton_add, eq],
    cov.restrict_lengths all⟩
  obtain ⟨w, hw, wn, sum⟩ := collapse kp least ps sp size short plus
  obtain ⟨card, pow⟩ := evaluated cov all
  have len := congrArg Multiset.card eq
  rw [card_rowBag, Multiset.card_cons, card] at len
  have sw : rowSum (fun x => A x ^ s) = 1 + s * W := by
    have h : rowSum (fun x => A x ^ s) = ((rowBag A).map (· ^ s)).sum := by
      rw [rowBag, Multiset.map_map]
      rfl
    rw [h, eq, Multiset.map_cons, Multiset.sum_cons, one_pow, pow]
  have same : W = w := mul_left_cancel₀ (Nat.cast_ne_zero.mpr sp.ne_zero)
    (add_left_cancel (sw.symm.trans sum))
  refine ⟨?_, ?_, same ▸ wn, sw, ?_⟩
  · apply Nat.pos_of_ne_zero
    intro he
    rw [he, zero_mul] at len
    omega
  · by_contra! big
    have := Nat.mul_le_mul big ps
    rw [sq] at short
    omega
  intro B hb L split
  by_contra! miss
  have mem {C : G → ℂ} (row : IsRow k C) :
      rowSum (fun x => C x ^ s) ∈ AddSubgroup.closure (roots k) :=
    AddSubgroup.sum_mem _ (fun i _ => AddSubgroup.subset_closure (letter_pow (row i)))
  exact integral_gap kp (by omega : 3 ≤ s) (mem hb) (mem ha) hw wn sum
    (energy_of_absence kp ha hb sp split miss)

theorem positive_power_test_statement : PositivePowerTest.{u} := positive_power_test

end ConductorDescent
