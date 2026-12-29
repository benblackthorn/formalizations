module

public import Order25LinesStatement
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

public section

/- At a fixed key a midpoint permutation is either plain or cubic centered at
   that very key. This is a local five-letter calculation. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.General
open LegendrePairs.Order25.Lines (F)
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- The images of k−1, k and k+1 form an arithmetic progression. -/
@[expose]
def Mid (f : F → F) (k : F) : Prop := f (k+1)+f (k-1)=2*f k
/-- The function is an affine permutation with nonzero slope. -/
@[expose]
def Plain (f : F → F) : Prop := ∃ a b : F, a ≠ 0 ∧ ∀ x, f x = a*x+b
/-- The function is an affine output change of the cube centered at k. -/
@[expose]
def Bent (f : F → F) (k : F) : Prop := ∃ a b : F, a ≠ 0 ∧ ∀ x, f x = a*(x-k)^3+b

variable {f : F → F} {k : F}

/-- The forward difference between the values at k+1 and k. -/
def slope (f : F → F) (k : F) : F := f (k+1)-f k
/-- When f(k+1) ≠ f(k), translation to origin k and rescaling send the first two outputs to
zero and one. -/
def gauge (f : F → F) (k x : F) : F := (f (k+x)-f k) * (slope f k)⁻¹

theorem slope_ne (i : Function.Injective f) (k : F) : slope f k ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  exact (show ∀ x : F, x+1 ≠ x by decide) k (i h)

theorem pin (i : Function.Injective f) (k : F) (x : F) :
    f (k+x) = slope f k * gauge f k x + f k := by
  rw [gauge,mul_left_comm,mul_inv_cancel₀ (slope_ne i k),mul_one,sub_add_cancel]

theorem gauge_spec (i : Function.Injective f) (k : F) :
    Function.Injective (gauge f k) ∧ gauge f k 0 = 0 ∧ gauge f k 1 = 1 := by
  refine ⟨?_,by simp [gauge],?_⟩
  · intro x y e
    exact add_left_cancel (show k+x=k+y from i (by rw [pin i k x,pin i k y,e]))
  · exact mul_inv_cancel₀ (slope_ne i k)

theorem under_affine {f g : F → F} {a b : F} (n : a ≠ 0)
    (e : ∀ x, f x = a*g x+b) (k : F) : Mid f k ↔ Mid g k := by
  have d : f (k+1)+f (k-1)-2*f k = a*(g (k+1)+g (k-1)-2*g k) := by
    rw [e,e,e]
    ring
  unfold Mid
  rw [← sub_eq_zero,d,mul_eq_zero,or_iff_right n,sub_eq_zero]

theorem pin_mid (i : Function.Injective f) (m : Mid f k) : Plain f ∨ Bent f k := by
  obtain ⟨inj,g₀,g₁⟩ := gauge_spec i k
  have g₄ : gauge f k (-1) = -1 := by
    have eq := (under_affine (f := fun x => f (k+x)) (slope_ne i k) (pin i k) 0).mp
      (show Mid (fun x => f (k+x)) 0 by simpa [Mid,sub_eq_add_neg] using m)
    simp only [Mid,zero_add,zero_sub,g₁,g₀,mul_zero] at eq
    exact (show ∀ a : F, 1+a=0 → a= -1 by decide) _ eq
  have picks (x : F) (h₀ : x ≠ 0) (h₁ : x ≠ 1) (h₄ : x ≠ -1) :
      gauge f k x ≠ 0 ∧ gauge f k x ≠ 1 ∧ gauge f k x ≠ -1 :=
    ⟨fun e => h₀ (inj (e.trans g₀.symm)),fun e => h₁ (inj (e.trans g₁.symm)),
      fun e => h₄ (inj (e.trans g₄.symm))⟩
  have pick := (show ∀ a b : F, (a ≠ 0 ∧ a ≠ 1 ∧ a ≠ -1) →
      (b ≠ 0 ∧ b ≠ 1 ∧ b ≠ -1) → a ≠ b →
      (a=2 ∧ b= -2) ∨ (a=2^3 ∧ b=(-2)^3) by decide)
      _ _ (picks 2 (by decide) (by decide) (by decide))
      (picks (-2) (by decide) (by decide) (by decide))
      (fun e => (by decide : (2:F) ≠ -2) (inj e))
  have atPoint (x : F) : f x = slope f k*gauge f k (x-k)+f k := by
    simpa only [show k+(x-k)=x by ring] using pin i k (x-k)
  have all : ∀ x : F, x=0 ∨ x=1 ∨ x= -1 ∨ x=2 ∨ x= -2 := by decide
  rcases pick with ⟨p,q⟩|⟨p,q⟩
  · have linear (x : F) : gauge f k x=x := by
      rcases all x with rfl|rfl|rfl|rfl|rfl
      · exact g₀
      · exact g₁
      · exact g₄
      · exact p
      · exact q
    left
    refine ⟨slope f k,f k-slope f k*k,slope_ne i k,?_⟩
    intro x
    rw [atPoint x,linear]
    ring
  · have cubic (x : F) : gauge f k x=x^3 := by
      rcases all x with rfl|rfl|rfl|rfl|rfl
      · exact g₀.trans (by decide)
      · exact g₁.trans (by decide)
      · exact g₄.trans (by decide)
      · exact p
      · exact q
    right
    refine ⟨slope f k,f k,slope_ne i k,?_⟩
    intro x
    rw [atPoint x,cubic]

theorem any_mid (i : Function.Injective f) : ∃ k, Mid f k := by
  let g := gauge f 0
  obtain ⟨inj,g₀,g₁⟩ := gauge_spec i 0
  have fresh (x : F) (h₀ : x ≠ 0) (h₁ : x ≠ 1) : g x ≠ 0 ∧ g x ≠ 1 :=
    ⟨fun e => h₀ (inj (e.trans g₀.symm)),fun e => h₁ (inj (e.trans g₁.symm))⟩
  have distinct (x y : F) (h : x ≠ y) : g x ≠ g y := fun e => h (inj e)
  have test := (show ∀ x y z : F, (x ≠ 0 ∧ x ≠ 1) → (y ≠ 0 ∧ y ≠ 1) →
      (z ≠ 0 ∧ z ≠ 1) → x ≠ y → y ≠ z → z ≠ x →
      1+z=2*0 ∨ x+0=2*1 ∨ y+1=2*x ∨ z+x=2*y ∨ 0+y=2*z by decide)
    _ _ _ (fresh 2 (by decide) (by decide)) (fresh 3 (by decide) (by decide))
    (fresh 4 (by decide) (by decide)) (distinct 2 3 (by decide))
    (distinct 3 4 (by decide)) (distinct 4 2 (by decide))
  have eq (x : F) : f x = slope f 0*g x+f 0 := by
    simpa only [zero_add] using pin i 0 x
  have zero : g 0=0 := g₀
  have one : g 1=1 := g₁
  suffices ∃ k, Mid g k by
    obtain ⟨k,m⟩ := this
    exact ⟨k,(under_affine (slope_ne i 0) eq k).mpr m⟩
  rcases test with e|e|e|e|e
  · refine ⟨0,?_⟩
    change g 1 + g 4 = 2*g 0
    rwa [one,zero]
  · refine ⟨1,?_⟩
    change g 2 + g 0 = 2*g 1
    rwa [one,zero]
  · refine ⟨2,?_⟩
    change g 3 + g 1 = 2*g 2
    rwa [one]
  · exact ⟨3,e⟩
  · refine ⟨4,?_⟩
    change g 0 + g 3 = 2*g 4
    rwa [zero]


end LegendrePairs.Order25.FifthCensus.GapPair.Projected.General
end
