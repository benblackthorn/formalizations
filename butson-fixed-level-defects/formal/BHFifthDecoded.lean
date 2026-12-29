module

public import BHFifthStatement
public import BHP12ModelChange

import BHFifthTrace
import BHFifthChange
import BHFifthCases
import BHFifthMoments
import BHFifthNormalize
import BHP12DecoderRows

/-! Read the order and the joint defect from the cyclic defect on the
complete list of representative profiles. Normalization makes any
affinely equivalent block outputs literally equal. -/

public section

namespace Butson.Fifth.Arrangement

open DirectionLaw DirectionLaw.Optimizer DirectionLaw.Optimizer.Decoder
open Equiv
local notation "Z" => ZMod 5

noncomputable section

/-- The three types of representatives together with their order bounds. -/
theorem profiles (π : Family 5) :
    (Quintic.R π 1 = 145 ∧ Quintic.S π 1 = 145 ∧ cyclic π = 5 ∧ Related plain π) ∨
    (Quintic.R π 1 = 113 ∧ Quintic.S π 1 = 89 ∧ cyclic π = 10 ∧ Related Quintic.J π) ∨
    (77 ≤ Quintic.R π 1 ∧ Quintic.R π 1 ≤ 89 ∧ Quintic.S π 1 = 69 ∧ 40 ≤ cyclic π) := by
  rcases decoded π with e | e | ⟨r,e⟩
  · obtain ⟨a,b⟩ := Orbit.preserved e
    exact Or.inl ⟨a.trans Orbit.fourier.2.1, b.trans Orbit.fourier.2.2,
      (same_sizes e).1.trans Orbit.fourier.1,e⟩
  · have g : Related Quintic.J π := by rw [literal]; exact e
    obtain ⟨a,b⟩ := Orbit.preserved g
    exact Or.inr (Or.inl ⟨a.trans power_moments.2.1, b.trans power_moments.2.2.1,
      (same_sizes e).1.trans exceptional_orders.1,g⟩)
  · obtain ⟨a,b⟩ := Orbit.preserved e
    obtain ⟨hr,hs,horder⟩ := Orbit.checked r
    right
    right
    rw [a,b,hr,hs,(same_sizes e).1]
    refine ⟨?_,?_,rfl,horder⟩ <;> cases r <;> norm_num [Orbit.modelCount]

private theorem equal_outputs (π : Normalized) {μ : Family 5} (σ : Perm Z)
    (A : Zˣ) (B : Z) (c : Z → Zˣ) (b : Z → Z)
    (h : ∀ k t, π.val k t = (c k).val * μ (A.val*k+B) (σ t) + b k)
    {i j : Z} (e : μ (A.val*i+B) = μ (A.val*j+B)) : π.val i = π.val j := by
  apply unique (π.property.2 i) (π.property.2 j)
  let r := c i * (c j)⁻¹
  refine ⟨r.val, b i - r.val*b j, ?_, ?_⟩
  · intro hu
    have k := r.val_inv
    rw [hu,zero_mul] at k
    exact (by decide : (0 : Z) ≠ 1) k
  · have cancel : r.val * (c j).val = (c i).val := by
      change (c i).val * (c j).inv * (c j).val = _
      rw [mul_assoc,(c j).inv_val,mul_one]
    intro t
    rw [h i, h j, e, mul_add, ← mul_assoc, cancel]
    ring

private theorem constant (π : Normalized) (g : Related plain π.val) : π.val = plain := by
  obtain ⟨σ,A,B,c,b,e⟩ := g
  funext i
  exact (equal_outputs π (μ := plain) σ A B c b e (i := i) (j := 0) rfl).trans
    π.property.1

private theorem four_one (π : Normalized) (g : Related Quintic.J π.val)
    (ord : cyclic π.val = 10) :
    ∃ k : Z, ∃ σ : Perm Z, ¬Quintic.affine (π.val k) σ ∧ ∀ i, i ≠ k → π.val i = σ := by
  obtain ⟨σ,A,B,c,b,e⟩ := g
  let f := fibre A B
  let k := f.symm 1
  let j := f.symm 0
  have other (i : Z) (hi : i ≠ k) : π.val i = π.val j := by
    have neq : A.val*i+B ≠ 1 := fun h => hi (f.injective (h.trans (f.apply_symm_apply 1).symm))
    have z : A.val*j+B = 0 := f.apply_symm_apply 0
    exact equal_outputs π (μ := Quintic.J) σ A B c b e (i := i) (j := j)
      (by simp only [Quintic.J, z, ite_eq_right neq, ite_eq_right (by decide : (0 : Z) ≠ 1)])
  refine ⟨k,π.val j, ?_, other⟩
  intro h
  have every (i : Z) : π.val i = π.val j := by
    by_cases hi : i = k
    · subst i
      exact unique (π.property.2 k) (π.property.2 j) h
    · exact other i hi
  have eq : π.val = plain := funext fun i =>
    ((every i).trans (every 0).symm).trans π.property.1
  rw [eq, Orbit.fourier.1] at ord
  contradiction

/-- For normalized arrangements the exceptional type actually repeats four blocks. -/
theorem classified (π : Normalized) :
    (cyclic π.val = 5 ∧ π.val = plain) ∨
    (cyclic π.val = 10 ∧ ∃ k : Z, ∃ σ : Perm Z,
      ¬Quintic.affine (π.val k) σ ∧ ∀ i, i ≠ k → π.val i = σ) ∨
    40 ≤ cyclic π.val := by
  rcases profiles π.val with ⟨_,_,h,e⟩ | ⟨_,_,h,e⟩ | ⟨_,_,_,h⟩
  · exact Or.inl ⟨h,constant π e⟩
  · exact Or.inr (Or.inl ⟨h,four_one π e h⟩)
  · exact Or.inr (Or.inr h)

end

end Butson.Fifth.Arrangement
