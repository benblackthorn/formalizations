module

public import ConductorDescent.Statements.CyclicPairs
import ConductorDescent.Interval.Cyclic
import Mathlib.Data.ZMod.Basic

/-!
# Moving inside a class

The generating moves on normalized cyclic pairs are reversible. For the
alphabet power use the inverse unit modulo the alphabet order. Thus it
suffices to check closure under the forward moves on a proposed list.
-/

public section

namespace ConductorDescent.Interval.ClassMoves

variable {k n : ℕ} [NeZero n]

theorem self (P : ↥(normalizedPairs k (CyclicTime n))) : P.val ∈ cyclicClass k P :=
  ⟨P, Relation.EqvGen.refl P, rfl⟩

theorem normalized {P : ↥(normalizedPairs k (CyclicTime n))} {Q : CyclicPair n}
    (h : Q ∈ cyclicClass k P) : Q ∈ normalizedPairs k (CyclicTime n) := by
  obtain ⟨q, _, rfl⟩ := h
  exact q.2

/-- Append one generating move to a path from the given starting pair. -/
theorem advance (hk : 0 < k) (hn : 1 < n) {P : ↥(normalizedPairs k (CyclicTime n))}
    {Q R : CyclicPair n} (h : Q ∈ cyclicClass k P)
    (step : CyclicMove k Q R) : R ∈ cyclicClass k P := by
  obtain ⟨q, he, rfl⟩ := h
  have hr := cyclic_operations k n hk hn q.val q.2 R step
  exact ⟨⟨R, hr⟩, Relation.EqvGen.trans _ _ _ he (Relation.EqvGen.rel _ _ step), rfl⟩

theorem same_class (P Q : ↥(normalizedPairs k (CyclicTime n))) (h : Q.val ∈ cyclicClass k P) :
    cyclicClass k Q = cyclicClass k P := by
  obtain ⟨q, he, eq⟩ := h
  have : q = Q := Subtype.ext eq
  subst q
  ext R
  constructor
  · rintro ⟨r, qr, rfl⟩
    exact ⟨r, Relation.EqvGen.trans _ _ _ he qr, rfl⟩
  · rintro ⟨r, pr, rfl⟩
    exact ⟨r, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ he) pr, rfl⟩

private theorem inverse_power (hk : 0 < k) {m : ℕ} (cop : m.Coprime k) :
    ∃ l : ℕ, l.Coprime k ∧ ∀ z ∈ roots k, (z ^ m) ^ l = z := by
  let : NeZero k := ⟨hk.ne'⟩
  let u := ZMod.unitOfCoprime m cop
  let l := (↑(u⁻¹) : ZMod k).val
  have one : m * l ≡ 1 [MOD k] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one, ← ZMod.coe_unitOfCoprime m cop]
    change (u : ZMod k) * ↑(↑(u⁻¹) : ZMod k).val = 1
    rw [ZMod.natCast_zmod_val, Units.mul_inv]
  refine ⟨l, ZMod.val_coe_unit_coprime u⁻¹, fun z hz => ?_⟩
  rw [← pow_mul, pow_eq_pow_of_modEq one hz, pow_one]

/-- Reverse a move on a normalized input. -/
theorem reverse (hk : 0 < k) {P Q : CyclicPair n} (hP : P ∈ normalizedPairs k (CyclicTime n))
    (step : CyclicMove k P Q) : CyclicMove k Q P := by
  rcases step with ⟨u, v, rfl⟩ | ⟨σ, rfl⟩ | ⟨m, cop, rfl⟩ | rfl | rfl | rfl
  · exact .inl ⟨u⁻¹, v⁻¹, Prod.ext (funext fun x => by simp) (funext fun x => by simp)⟩
  · exact .inr (.inl ⟨σ.symm, by simp [Function.comp_def]⟩)
  · obtain ⟨l, hl, back⟩ := inverse_power hk cop
    exact .inr (.inr (.inl ⟨l, hl, Prod.ext (funext fun x => (back _ (hP.1.1 x)).symm)
      (funext fun x => (back _ (hP.1.2.1 x)).symm)⟩))
  · exact .inr (.inr (.inr (.inl rfl)))
  · exact .inr (.inr (.inr (.inr (.inl (by simp)))))
  · exact .inr (.inr (.inr (.inr (.inr (by simp)))))

/-- A list containing the start and closed under each move contains
the entire class, including paths traversed backwards. -/
theorem class_subset (hk : 0 < k) {P : ↥(normalizedPairs k (CyclicTime n))}
    {S : Set (CyclicPair n)} (start : P.val ∈ S)
    (closed : ∀ Q ∈ normalizedPairs k (CyclicTime n), Q ∈ S →
      ∀ R, CyclicMove k Q R → R ∈ S) : cyclicClass k P ⊆ S := by
  rintro _ ⟨Q, path, rfl⟩
  have keep : P.val ∈ S ↔ Q.val ∈ S := by
    clear start
    induction path with
    | rel a b step =>
      exact ⟨fun h => closed _ a.2 h _ step, fun h => closed _ b.2 h _ (reverse hk a.2 step)⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ left right => exact left.trans right
  exact keep.mp start

end ConductorDescent.Interval.ClassMoves
