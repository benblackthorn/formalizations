module

public import Cyc22TinyAdjusted
public import Cyc22TinyTransfer

public section

noncomputable section
namespace Cyc22Tiny11.Orbit

open scoped BigOperators Classical

/-- Indices consisting of a layer bit, a key and a translation residue. -/
abbrev Index := Bool × F × F

variable {L K : Type} [Field L] [Field K]

private theorem wrap : ∀ a b : F,
    a.val+b.val = (a+b).val ∨ a.val+b.val = (a+b).val+11 := by decide

theorem plus (w : L) (period : w^11 = 1) (a b : F) :
    power w (a+b) = power w a * power w b := by
  unfold power
  rw [← pow_add]
  rcases wrap a b with h | h
  · rw [h]
  · rw [h,pow_add,period,mul_one]

/-- Translation equivalence on the eleven-element field. -/
@[expose] def move (u : F) : Equiv.Perm F :=
  ⟨fun t => t+u,fun t => t-u,fun t => add_sub_cancel_right t u,fun t => sub_add_cancel t u⟩

theorem mean (w : L) (period : w^11 = 1) (live : w ≠ 1) :
    (∑ h : F, power w h) = 0 := by
  by_contra nz
  apply live
  apply mul_left_cancel₀ nz
  rw [mul_one,Finset.sum_mul]
  calc
    _ = ∑ h : F, power w (move 1 h) := by
      refine Finset.sum_congr rfl fun h _ => ?_
      change power w h * w = power w (h+1)
      have e : power w 1 = w := by
        rw [power,show (1 : F).val = 1 by decide,pow_one]
      rw [plus w period,e]
    _ = _ := Equiv.sum_comp (move 1) (power w)

/-- With a false site present, c₀=x₀+x₁ and c₁=−2x₁. A missing true site
    contributes zero. With no false site, both original labels are kept. -/
@[expose] def tune (V : Layers) (x : Bool → F → L) (b : Bool) (t : F) : L :=
  if V false t then
    (if b then -(x true t + x true t) else x false t + x true t)
  else x b t

/-- Orbit entries obtained by modulating a layer value by the translation character. -/
@[expose] def orbit (w : L) (V : Layers) (x : Bool → F → L) (i : Index) : L :=
  power w i.2.2 * tune V x i.1 i.2.1

theorem tune_off (V : Layers) (x : Bool → F → L)
    (off : ∀ b t, ¬ V b t → x b t = 0) (b : Bool) (t : F) (h : ¬ V b t) :
    tune V x b t = 0 := by
  cases b with
  | false => simp [tune,h,off false t h]
  | true => simp [tune,off true t h]

theorem orbit_live (e : ℤ →+* L) (inj : Function.Injective e) (w : L)
    (V : Layers) (x : Bool → F → L) (nx : x ≠ 0) : orbit w V x ≠ 0 := by
  have nz : (2 : L) ≠ 0 := by
    intro h
    have eq : e 2 = e 0 := by
      rw [show (2 : ℤ) = 1+1 by decide,map_add,map_one,map_zero,← two_mul,h,zero_mul]
    exact (show (2 : ℤ) ≠ 0 by decide) (inj eq)
  intro gone
  have empty (b : Bool) (t : F) : tune V x b t = 0 := by
    have h : power w 0 * tune V x b t = 0 := congrFun gone (b,t,0)
    rw [power,show (0 : F).val = 0 by decide,pow_zero,one_mul] at h
    exact h
  apply nx
  funext b t
  change x b t = 0
  by_cases h : V false t
  · have vanish : 2 * x true t = 0 := by
      rw [two_mul]
      have summ : -(x true t + x true t) = 0 := by
        simpa only [tune, h, ite_true] using empty true t
      exact neg_eq_zero.mp summ
    have val := (mul_eq_zero.mp vanish).resolve_left nz
    cases b with
    | false => simpa [tune,h,val] using empty false t
    | true => exact val
  · simpa [tune,h] using empty b t

/-- The pre-adjustment signed row on the two original time bits. -/
@[expose] def piece (w : L) (x : Bool → F → L) (b : Bool) (a t : F) : L :=
  entry w a t * x false t +
    (if b then -(entry w a t * x true t) else entry w a t * x true t)

/-- The same shift for both bits and the same phase for all sites. -/
@[expose] def shifted (V : Layers) (Y : Index → K) (b : Bool) (a t h : F) : K :=
  Y (false,t,h+a*t) +
    (if V false t then (if b then Y (true,t,h+a*t) else 0)
     else Y (true,t,h+a*t))

end Cyc22Tiny11.Orbit
end
