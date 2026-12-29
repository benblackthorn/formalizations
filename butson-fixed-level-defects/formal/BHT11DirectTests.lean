module

public import BHT11DirectCycle

public section

noncomputable section
namespace BHT11Direct
variable {q : ℕ}

private theorem unit_zero (u : (ZMod q)ˣ) (x : ZMod q) :
    (u : ZMod q) * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have inv : (↑(u⁻¹) : ZMod q) * (u : ZMod q) = 1 := by simp
    calc
      _ = (↑(u⁻¹) : ZMod q) * ((u : ZMod q)*x) := by rw [← mul_assoc, inv, one_mul]
      _ = _ := by rw [h, mul_zero]
  · intro h
    rw [h, mul_zero]

/-- The intercept avoids zero and both signs of the column step. -/
@[expose] def ClearLine (a u : (ZMod q)ˣ) (ℓ : ZMod q) : Prop :=
  ℓ ≠ 0 ∧ ℓ ≠ jump a u ∧ ℓ ≠ -jump a u

private theorem left_clear {a u : (ZMod q)ˣ} {ℓ : ZMod q} (h : ClearLine a u ℓ) :
    ℓ + jump a u ≠ 0 := by
  intro e
  apply h.2.2
  calc
    _ = ℓ + jump a u - jump a u := by ring
    _ = _ := by rw [e]; ring

theorem pointwise (a b u : (ZMod q)ˣ) (ℓ s : ZMod q) (h : ClearLine a u ℓ) :
    edge a b u s (line a b ℓ s) = 0 := by
  have miss (v t : ZMod q) (ne : ℓ + t ≠ 0) :
      spike v (line a b ℓ v + t) = 0 := by
    by_cases e : v = 0
    · subst v
      simp [line,spike,hit,ne]
    · simp [spike,e]
  have z : ℓ + 0 ≠ 0 := by rw [add_zero]; exact h.1
  have m : ℓ + -jump a u ≠ 0 := by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr h.2.1
  have A := miss s (jump a u) (left_clear h)
  have B := miss (s+jump b u) 0 z
  have C := miss s 0 z
  have D := miss (s+jump b u) (-jump a u) m
  rw [add_zero, line_step] at B
  rw [add_zero] at C
  rw [line_step, show line a b ℓ s + jump a u + -jump a u = line a b ℓ s by ring] at D
  rw [edge, A, B, C, D]
  ring

variable [NeZero q]

/-- Sum the rectangle exponents along a complete traversal of the line. -/
@[expose] def total (a b u : (ZMod q)ˣ) (ℓ s : ZMod q) : ZMod q :=
  ∑ t : ZMod q, edge a b u (patrol b u s t) (line a b ℓ (patrol b u s t))

theorem total_zero (two : (2 : ZMod q) ≠ 0) (a b u : (ZMod q)ˣ) (ℓ s : ZMod q) :
    total a b u ℓ s = 0 ↔ ClearLine a u ℓ := by
  have one : (1 : ZMod q) ≠ 0 := by
    intro e
    apply two
    rw [← mul_one (2 : ZMod q), e, mul_zero]
  have nz : jump a u ≠ 0 := by
    intro h
    apply one
    apply (unit_zero (a*u⁻¹) 1).mp
    rw [mul_one]
    exact h
  have twice : jump a u + jump a u ≠ 0 := by
    intro h
    apply two
    apply (unit_zero (a*u⁻¹) 2).mp
    change jump a u * 2 = 0
    rw [show jump a u * 2 = jump a u + jump a u by ring, h]
  have h0 : hit (0 : ZMod q) = 1 := ite_eq_left rfl
  have hp : hit (jump a u) = 0 := ite_eq_right nz
  have hm : hit (-jump a u) = 0 := ite_eq_right (neg_ne_zero.mpr nz)
  constructor
  · intro h
    rw [total, period, unit_zero] at h
    refine ⟨?_,?_,?_⟩
    · intro e
      subst ℓ
      rw [zero_add, zero_sub, hp, h0, hm, mul_one, zero_sub, add_zero] at h
      exact (neg_ne_zero.mpr two) h
    · intro e
      subst ℓ
      have e2 : hit (jump a u + jump a u) = 0 := ite_eq_right twice
      rw [e2,hp,sub_self,h0,mul_zero,sub_zero,zero_add] at h
      exact one h
    · intro e
      subst ℓ
      have ne : -jump a u - jump a u ≠ 0 := by
        intro f
        apply twice
        rw [show jump a u + jump a u = -(-jump a u - jump a u) by ring, f, neg_zero]
      have e2 : hit (-jump a u - jump a u) = 0 := ite_eq_right ne
      rw [neg_add_cancel,h0,hm,e2,mul_zero,sub_zero,add_zero] at h
      exact one h
  · intro h
    have z (v : ZMod q) := pointwise a b u ℓ v h
    simp only [total, z, Finset.sum_const_zero]

theorem joint_zero (two : (2 : ZMod q) ≠ 0) (a b : (ZMod q)ˣ) (ℓ s : ZMod q) :
    (∀ u : (ZMod q)ˣ, total a b u ℓ s = 0) ↔
      ℓ ≠ 0 ∧ ∀ v : (ZMod q)ˣ, ℓ ≠ (v : ZMod q) ∧ ℓ ≠ -(v : ZMod q) := by
  constructor
  · intro h
    refine ⟨((total_zero two a b 1 ℓ s).mp (h 1)).1, ?_⟩
    intro v
    let u := (a⁻¹ * v)⁻¹
    have j : jump a u = (v : ZMod q) := by
      unfold jump u
      rw [inv_inv]
      change (a : ZMod q) * ((↑(a⁻¹) : ZMod q) * (v : ZMod q)) = _
      rw [← mul_assoc]
      simp
    have e := ((total_zero two a b u ℓ s).mp (h u)).2
    rw [j] at e
    exact e
  · rintro ⟨nz,h⟩ u
    exact (total_zero two a b u ℓ s).mpr ⟨nz,h (a*u⁻¹)⟩

end BHT11Direct
