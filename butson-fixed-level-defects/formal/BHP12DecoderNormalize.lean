module

public import BHP12ModelChange
public import BHP12ModelTests

public section

/- One common row permutation, not one permutation per colour.
   All nonzero scalars have explicit inverses in ZMod 5. -/
noncomputable section

namespace Butson.DirectionLaw.Optimizer.Decoder
local notation "Z" => (ZMod 5)
/-- Regard a nonzero quintic residue as a unit using its cube for the inverse. -/
@[expose] def unitAt (x : Z) (h : x ≠ 0) : Zˣ :=
  let e : ∀ a : Z, a ≠ 0 → a*(a*a*a) = 1 ∧ a*a*a*a = 1 := by decide
  ⟨x,x*x*x,(e x h).1,(e x h).2⟩

/-- A common input permutation and a blockwise affine output change relate two directions. -/
@[expose] def At (f g σ : Equiv.Perm Z) : Prop :=
  ∃ c : Zˣ, ∃ b : Z, ∀ s : Z, f s = c.val * g (σ s) + b

theorem pack (π τ : Family 5) (σ : Equiv.Perm Z) (A : Zˣ) (B : Z)
    (h : ∀ k, At (τ k) (π (A.val*k + B)) σ) : Related π τ := by
  let c (k : Z) := Classical.choose (h k)
  let b (k : Z) := Classical.choose (Classical.choose_spec (h k))
  exact ⟨σ,A,B,c,b,fun k => Classical.choose_spec (Classical.choose_spec (h k))⟩

theorem joined {π τ ν : Family 5} (h : Related π τ) (g : Related τ ν) :
    Related π ν := by
  obtain ⟨σ,A,B,c,b,h⟩ := h
  obtain ⟨ρ,U,V,d,e,g⟩ := g
  refine ⟨ρ.trans σ,A*U,A.val*V+B,
    fun k => d k * c (U.val*k+V),fun k => (d k).val * b (U.val*k+V)+e k,?_⟩
  intro k s
  change ν k s = ((d k).val*(c (U.val*k+V)).val) *
    π (A.val*U.val*k+(A.val*V+B)) (σ (ρ s)) + ((d k).val*b (U.val*k+V)+e k)
  rw [g k s,h (U.val*k+V) (ρ s)]
  have a : A.val*(U.val*k+V)+B = A.val*U.val*k+(A.val*V+B) := by ring
  rw [a]
  ring

theorem five : ∀ i : Z, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide

theorem neutral : ∀ x : Z, direction .a x = x := by decide

/-- Recover the direction of a normalized permutation from the images of two and three. -/
private def pick (x y : Z) : Hue :=
  if x = 2 then (if y = 3 then .a else .b)
  else if x = 3 then (if y = 2 then .c else .d)
  else if y = 2 then .e else .f

private theorem tail : ∀ x y z : Z,
    x ≠ 0 → x ≠ 1 → y ≠ 0 → y ≠ 1 → z ≠ 0 → z ≠ 1 →
    x ≠ y → y ≠ z → x ≠ z →
    direction (pick x y) 2 = x ∧ direction (pick x y) 3 = y ∧
    direction (pick x y) 4 = z := by decide

private theorem six (p : Equiv.Perm Z) (p0 : p 0 = 0) (p1 : p 1 = 1) :
    ∃ hue : Hue, ∀ s, p s = direction hue s := by
  have x0 (i : Z) (h : i ≠ 0) : p i ≠ 0 :=
    fun e => h (p.injective (e.trans p0.symm))
  have x1 (i : Z) (h : i ≠ 1) : p i ≠ 1 :=
    fun e => h (p.injective (e.trans p1.symm))
  have ij (i j : Z) (h : i ≠ j) : p i ≠ p j :=
    fun e => h (p.injective e)
  have t := tail (p 2) (p 3) (p 4)
    (x0 2 (by decide)) (x1 2 (by decide)) (x0 3 (by decide)) (x1 3 (by decide))
    (x0 4 (by decide)) (x1 4 (by decide))
    (ij 2 3 (by decide)) (ij 3 4 (by decide)) (ij 2 4 (by decide))
  have head (hue : Hue) : direction hue 0 = 0 ∧ direction hue 1 = 1 := by
    cases hue <;> decide
  let hue := pick (p 2) (p 3)
  refine ⟨hue,?_⟩
  intro i
  rcases five i with e|e|e|e|e <;> subst i
  · exact p0.trans (head hue).1.symm
  · exact p1.trans (head hue).2.symm
  · exact t.1.symm
  · exact t.2.1.symm
  · exact t.2.2.symm

theorem normalize (f σ : Equiv.Perm Z) : ∃ hue : Hue, At f (direction hue) σ := by
  let p := σ.symm.trans f
  have nz : p 1 - p 0 ≠ 0 :=
    fun e => (by decide : (1 : Z) ≠ 0) (p.injective (sub_eq_zero.mp e))
  let c := unitAt (p 1-p 0) nz
  let L := fibre c (p 0)
  let r := p.trans L.symm
  have r0 : r 0 = 0 := by
    change L.symm (p 0) = 0
    apply L.injective
    rw [Equiv.apply_symm_apply]
    change p 0 = c.val*0 + p 0
    rw [mul_zero,zero_add]
  have r1 : r 1 = 1 := by
    change L.symm (p 1) = 1
    apply L.injective
    rw [Equiv.apply_symm_apply]
    change p 1 = (p 1-p 0)*1 + p 0
    rw [mul_one,sub_add_cancel]
  obtain ⟨hue,h⟩ := six r r0 r1
  refine ⟨hue,c,p 0,?_⟩
  intro s
  change f s = L (direction hue (σ s))
  rw [← h]
  change f s = L (L.symm (f (σ.symm (σ s))))
  rw [Equiv.apply_symm_apply,Equiv.symm_apply_apply]

end Butson.DirectionLaw.Optimizer.Decoder
