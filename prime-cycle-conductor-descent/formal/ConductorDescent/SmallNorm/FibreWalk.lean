module

public import ConductorDescent.SmallNorm.FibreCounts

/-!
# Coverage of the finite traversal

When the next actual symbol is admitted, a successful check on
the current prefix entails a successful check on the longer
prefix. At length ten the predicate tested is exactly the
one on the complete word.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

open Finset

universe u

variable {k n : ℕ} {t : Fin 18} {H : ℕ → ℂ} {U : Fin 10 → ℂ} {W : Fin 10 → ℕ}
  {G : Type u} [Group G] [Fintype G] {e : Fin 10 ≃ G} {d : Bool}

private def initial (W : Fin 10 → ℕ) (n : ℕ) : ℕ :=
  ∑ i, if i.val < n then W i * 16 ^ i.val else 0

private theorem extend (W : Fin 10 → ℕ) (i : Fin 10) :
    initial W (i.val + 1) = initial W i.val + W i * 16 ^ i.val := by
  conv_rhs => rw [← Fintype.sum_ite_eq i (fun j => W j * 16 ^ j.val)]
  rw [initial, initial, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  split_ifs <;> omega

private theorem finish (a : Encoding k t U W H) (o : Ordered t W) (f : ℕ → Bool)
    (n : ℕ) (low : n ≤ 10)
    (h : walk (seed t) f n (remain W (10 - n)) (initial W (10 - n)) = true) :
    f (initial W 10) = true := by
  induction n with
  | zero => exact h
  | succ n ih =>
    let i : Fin 10 := ⟨9 - n, by omega⟩
    have eq : 10 - (n + 1) = i.val := by change _ = 9 - n; omega
    rw [eq, walk_succ, List.all_eq_true] at h
    have yes := h (W i) (admitted a o i)
    apply ih (by omega)
    rw [show 10 - n = i.val + 1 by change _ = 9 - n + 1; omega,
      ← remain_next, extend]
    exact yes

theorem traversal (a : Encoding k t U W H) (o : Ordered t W) (f : ℕ → Bool)
    (h : walk (seed t) f 9 ((seed t).counts - 16 ^ (seed t).head) (seed t).head = true) :
    (∀ i : Fin 10, Time.digit (number 16 W) i.val = W i) ∧
      Spells (seed t).groups H U (number 16 W) ∧ f (number 16 W) = true := by
  have one : initial W 1 = (seed t).head := by
    simp [initial, a.head]
  have rest : remain W 1 = (seed t).counts - 16 ^ (seed t).head := by
    simpa [a.head, remain_start a] using (remain_next W 0).symm
  have eq : initial W 10 = number 16 W := by
    simp [initial, number, mul_comm (W _)]
  have read (i : Fin 10) : Time.digit (number 16 W) i.val = W i := by
    have small (i : Fin 10) : W i < 16 := by
      have := a.small i
      have := a.bases.bound
      omega
    rw [Time.digit, Nat.shiftRight_eq_div_pow, pow_mul, show (2 : ℕ) ^ 4 = 16 by decide,
      read_number small i]
  refine ⟨read, ?_, ?_⟩
  · intro i
    rw [read]
    exact ⟨a.small i, a.value i⟩
  rw [← eq]
  apply finish a o _ 9 (by decide)
  rw [show 10 - 9 = 1 from rfl, one, rest]
  exact h

theorem traversed (a : Encoding k t U W H) (o : Ordered t W)
    (h : check (seed t) d = true) :
    ∃ w, Spells (seed t).groups H U w ∧ test d (seed t).groups w = true := by
  obtain ⟨_, sp, ok⟩ := traversal a o (test d (seed t).groups) h
  exact ⟨_, sp, ok⟩

theorem tested {A : G → ℂ} (c : Clock d e) (odd : Odd k) (dvd : 3 ∣ k)
    (p : Inventory k (Boundary.rowBag A)) (all : ∀ i, check (seed i) d = true) :
    ∃ x m H w, Bases k m H ∧ Spells m H (based e x A) w ∧ test d m w = true := by
  obtain ⟨x, t, W, H, enc⟩ := encoding c odd p
  obtain ⟨V, K, a, o⟩ := ordered enc dvd
  obtain ⟨w, sp, h⟩ := traversed a o (all t)
  exact ⟨x, _, _, _, a.bases, sp, h⟩

end ConductorDescent.SmallNorm.Time.Ten.Fibre
