module

public import ConductorDescent.Interval.MixedRows
import ConductorDescent.Interval.ClassMoves
import ConductorDescent.Interval.Counting
import Mathlib.Data.ZMod.Basic

/-!
# Closure of the mixed list

An automorphism is multiplication by the image of the generator. It
therefore acts through the four possible time multipliers in the table.
Reducing the common alphabet power modulo fifteen gives the other table
action. To reach every entry from the representative, the four powers
of two suffice, and they are units for every odd alphabet.
-/

public section

namespace ConductorDescent.Interval.Mixed

open ClassMoves

variable {k : ℕ} {ξ : ℂ}

private theorem time_multiplier (σ : CyclicTime 8 ≃* CyclicTime 8) :
    ∃ m : Fin 8, (∃ y : Fin 8, y * m = 1) ∧
      ∀ x : Fin 8, σ (Multiplicative.ofAdd x) = Multiplicative.ofAdd (x * m) := by
  have powers : ∀ x y : Fin 8, Multiplicative.ofAdd (α := ZMod 8) y ^ x.val =
      Multiplicative.ofAdd (α := ZMod 8) (x * y) := by
    intro x y
    exact (ofAdd_nsmul x.val (show ZMod 8 from y)).symm.trans
      (congrArg (Multiplicative.ofAdd (α := ZMod 8))
        ((nsmul_eq_mul _ _).trans (congrArg (· * (show ZMod 8 from y))
          (ZMod.natCast_zmod_val (show ZMod 8 from x)))))
  let g : CyclicTime 8 := Multiplicative.ofAdd 1
  let m : Fin 8 := (σ g).toAdd
  have he (x : Fin 8) : σ (Multiplicative.ofAdd x) = Multiplicative.ofAdd (x * m) := by
    have hg : g ^ x.val = Multiplicative.ofAdd x := (powers x 1).trans
      (congrArg (Multiplicative.ofAdd (α := ZMod 8)) (mul_one x))
    exact (congrArg σ hg.symm).trans ((map_pow σ g x.val).trans (powers x m))
  obtain ⟨y, hy⟩ := σ.surjective g
  exact ⟨m, ⟨y.toAdd, congrArg Multiplicative.toAdd ((he y.toAdd).symm.trans hy)⟩, he⟩

private theorem time_action (h : IsPrimitiveRoot ξ 15) (σ : CyclicTime 8 ≃* CyclicTime 8) :
    ∃ d : Fin 4, ∃ i : Placement, ∀ b j,
      base ξ b j ∘ σ = place i (base ξ b (j + d)) := by
  obtain ⟨m, unit, image⟩ := time_multiplier σ
  obtain ⟨d, i, eq⟩ := code_time m unit
  refine ⟨d, i, fun b j => funext fun x => ?_⟩
  rw [placed_value h, Function.comp_apply, show σ x = _ from image x.toAdd]
  exact congrArg (fun z : Fin 15 => ξ ^ z.val) (eq b j x.toAdd)

private theorem power_action (h : IsPrimitiveRoot ξ 15) {m : ℕ} (cop : m.Coprime 15) :
    ∃ d : Fin 4, ∃ i : Placement, ∀ b j,
      (fun x => base ξ b j x ^ m) = place i (base ξ b (j + d)) := by
  let n : Fin 15 := ⟨m % 15, Nat.mod_lt _ (by decide)⟩
  have unit : n.val.Coprime 15 := by
    simpa only [ZMod.coe_unitOfCoprime, ZMod.val_natCast, n] using
      ZMod.val_coe_unit_coprime (ZMod.unitOfCoprime m cop)
  obtain ⟨d, i, eq⟩ := code_powers n unit
  refine ⟨d, i, fun b j => funext fun x => ?_⟩
  rw [placed_value h, pow_eq_pow_of_modEq (Nat.mod_modEq m 15).symm (base_letters h b j x)]
  unfold base
  rw [← pow_mul, ← pow_mod_orderOf ξ, ← h.eq_orderOf]
  exact congrArg (fun z : Fin 15 => ξ ^ z.val) (eq b j x.toAdd)

/-- Every generator of the equivalence preserves the list. -/
theorem stable (h : IsPrimitiveRoot ξ 15) (dv : 15 ∣ k)
    {P Q : CyclicPair 8} (hp : P ∈ orbit ξ) (step : CyclicMove k P Q) : Q ∈ orbit ξ := by
  obtain ⟨⟨⟨b, j⟩, u, v⟩, rfl⟩ := hp
  rcases step with ⟨s, t, rfl⟩ | ⟨σ, rfl⟩ | ⟨m, cop, rfl⟩ | rfl | rfl | rfl
  · exact ⟨((b, j), _, _), Prod.ext (translate_place u _ s).symm (translate_place v _ t).symm⟩
  · obtain ⟨d, i, eq⟩ := time_action h σ
    have each (a : Bool) (l : Placement) : ∃ l',
        place l (base ξ a j) ∘ σ = place l' (base ξ a (j + d)) := by
      rw [place_time, eq]
      exact place_place _ _ _
    obtain ⟨u', eu⟩ := each b u
    obtain ⟨v', ev⟩ := each (!b) v
    exact ⟨((b, j + d), u', v'), Prod.ext eu.symm ev.symm⟩
  · obtain ⟨d, i, eq⟩ := power_action h (cop.of_dvd_right dv)
    have each (a : Bool) (l : Placement) : ∃ l',
        (fun x => place l (base ξ a j) x ^ m) = place l' (base ξ a (j + d)) := by
      rw [place_power, eq]
      exact place_place _ _ _
    obtain ⟨u', eu⟩ := each b u
    obtain ⟨v', ev⟩ := each (!b) v
    exact ⟨((b, j + d), u', v'), Prod.ext eu.symm ev.symm⟩
  · exact ⟨((!b, j), v, u), by simp [pair]⟩
  · exact ⟨((b, j), _, v), Prod.ext (adjoint_place u _).symm rfl⟩
  · exact ⟨((b, j), u, (!v.1, -v.2)), Prod.ext rfl (adjoint_place v (base ξ (!b) j)).symm⟩

/-- The common powers of two reach the entire list, even if the alphabet
has more prime factors than three and five. -/
private theorem reachable (h : IsPrimitiveRoot ξ 15) (ko : Odd k)
    {P : ↥(normalizedPairs k (CyclicTime 8))}
    (start : (eightRow ξ Eight.left, eightRow ξ Eight.right) ∈ cyclicClass k P) :
    orbit ξ ⊆ cyclicClass k P := by
  rintro _ ⟨⟨⟨b, j⟩, u, v⟩, rfl⟩
  let A := fun a : Bool => eightRow ξ (if a then Eight.right else Eight.left)
  have order : (A b, A (!b)) ∈ cyclicClass k P := by
    cases b
    · exact start
    · exact advance ko.pos (by decide) start (.inr (.inr (.inr (.inl rfl))))
  have power : (fun x => A b x ^ (2 ^ j.val), fun x => A (!b) x ^ (2 ^ j.val)) ∈
      cyclicClass k P := advance ko.pos (by decide) order
    (.inr (.inr (.inl ⟨_, (Nat.coprime_two_left.mpr ko).pow_left j.val, rfl⟩)))
  have roots : (base ξ b j, base ξ (!b) j) ∈ cyclicClass k P := by
    rw [base_origin h, base_origin h]
    exact place_both ko.pos power _ _
  exact place_both ko.pos roots u v

/-- The 2048 entries form one full class containing the printed representative. -/
theorem orbit_class (h : IsPrimitiveRoot ξ 15) (ko : Odd k) (dv : 15 ∣ k) :
    orbit ξ ∈ cyclicClasses k 8 ∧ (eightRow ξ Eight.left, eightRow ξ Eight.right) ∈ orbit ξ := by
  let P : ↥(normalizedPairs k (CyclicTime 8)) :=
    ⟨_, normalized_mono dv (Eight.mixed_pair h).1⟩
  have incl : orbit ξ ⊆ cyclicClass k P := reachable h ko (self P)
  obtain ⟨Q, hq⟩ : (orbit ξ).Nonempty := Set.range_nonempty _
  let q : ↥(normalizedPairs k (CyclicTime 8)) := ⟨Q, normalized (incl hq)⟩
  have eq : cyclicClass k P = orbit ξ := by
    refine Set.Subset.antisymm ?_ incl
    rw [← same_class P q (incl hq)]
    exact class_subset ko.pos hq (fun _ _ hit _ step => stable h dv hit step)
  exact ⟨⟨P, eq⟩, eq ▸ self P⟩

end ConductorDescent.Interval.Mixed
