module

public import ConductorDescent.SmallNorm.SevenProfiles
public import ConductorDescent.SmallNorm.BlockFamilies

/-!
# Reading the two incidence matrices on actual roots

Changing the origin and generator of the seventh roots puts
the difference triple at the normalized indices zero, one and
three. The same change of generator indexes the argument of
the time moment.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

variable {D : Multiset ℂ} {four : Bool} {S : Finset (Fin 7)}

/-- An affine coordinate system for the marked seventh roots. -/
structure SevenFrame (D : Multiset ℂ) (four : Bool) where
  /-- Seventh root at each affine coordinate in the normalized marking. -/
  label : Fin 7 → ℂ
  /-- Seventh-root multiplier realizing the specified coordinate shift. -/
  step : Fin 7 → ℂ
  legal : AllLetters 7 D
  root : ∀ i, label i ∈ roots 7
  move : ∀ j, step j ∈ roots 7
  cover : ∀ z ∈ roots 7, ∃ i, label i = z
  add : ∀ i j, step j * label i = label (i + j)
  count : ∀ i, (D.count (label i) : ℤ) = mark four i

theorem SevenFrame.sub (F : SevenFrame D four) (i j : Fin 7) :
    (F.step j)⁻¹ * F.label i = F.label (i - j) := by
  have nz := letter_ne_zero (by decide : 7 ≠ 0) (F.move j)
  rw [inv_mul_eq_iff_eq_mul₀ nz, F.add, sub_add_cancel]

private theorem count_seventh (T : Finset (Fin 7)) (i : Fin 7) :
    (seventhBag T).count (root 7 ^ i.val) = if i ∈ T then 1 else 0 := by
  have hit : root 7 ^ i.val ∈ seventhBag T ↔ i ∈ T := by
    constructor
    · intro h
      obtain ⟨j, hj, eq⟩ := Multiset.mem_map.mp h
      have same : j = i := Fin.ext ((root_primitive 7 (by decide)).pow_inj j.isLt i.isLt eq)
      exact same ▸ hj
    intro h
    exact Multiset.mem_map.mpr ⟨i, h, rfl⟩
  split
  · rename_i yes
    exact Multiset.count_eq_one_of_mem (seventh_block _).1 (hit.mpr yes)
  rename_i no
  exact Multiset.count_eq_zero.mpr fun h => no (hit.mp h)

private theorem frame (T : Finset (Fin 7)) (triple : DifferenceTriple T)
    (four : Bool) (eq : S = if four then Tᶜ else T) :
    Nonempty (SevenFrame (seventhBag S) four) := by
  obtain ⟨x, d, nd, shape⟩ := triple.shape
  let e := fun i : Fin 7 => x + i * d
  have bij : Function.Bijective e := by
    apply Finite.injective_iff_bijective.mp
    have cancel : ∀ a i j : Fin 7, a ≠ 0 → i * a = j * a → i = j := by decide
    exact fun i j h => cancel d i j nd (add_left_cancel h)
  have hr := root_primitive 7 (by decide)
  refine ⟨(fun i => root 7 ^ (e i).val), (fun j => root 7 ^ (j * d).val),
    seventh_letters (dvd_refl _) _, (fun _ => letter_pow hr.pow_eq_one),
    (fun _ => letter_pow hr.pow_eq_one), ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, hi, h⟩ := hr.eq_pow_of_pow_eq_one hz
    obtain ⟨j, eq⟩ := bij.2 ⟨i, hi⟩
    exact ⟨j, by rw [eq]; exact h⟩
  · intro i j
    have sum : e (i + j) = e i + j * d := by simp [e, add_mul, add_assoc]
    rw [sum, mul_comm, ← pow_add, ← pow_mod_orderOf, ← hr.eq_orderOf]
    rfl
  intro i
  have test : e i ∈ T ↔ i = 0 ∨ i = 1 ∨ i = 3 := by
    have h : T = {e 0, e 1, e 3} := by simp [e, shape]
    rw [h, mem_insert, mem_insert, mem_singleton, bij.1.eq_iff, bij.1.eq_iff, bij.1.eq_iff]
  rw [count_seventh, eq]
  cases four <;> simp only [Bool.false_eq_true, ite_false, ite_true, mem_compl, test, mark]
  all_goals split <;> simp_all

theorem triple_frame (triple : DifferenceTriple S) :
    Nonempty (SevenFrame (seventhBag S) false) := frame _ triple false rfl

theorem four_frame (part : SeventhPart S) (card : S.card = 4) :
    Nonempty (SevenFrame (seventhBag S) true) ∧ DifferenceTriple Sᶜ := by
  obtain ⟨T, triple, _, rfl | rfl⟩ := part
  · have := triple.1
    omega
  exact ⟨frame _ triple true rfl, by rwa [compl_compl]⟩

end ConductorDescent.SmallNorm
