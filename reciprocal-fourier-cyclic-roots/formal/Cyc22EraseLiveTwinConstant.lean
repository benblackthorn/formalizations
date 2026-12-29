module

public import Cyc22EraseLiveTwinShape

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
open scoped BigOperators Classical
open Split (layer)
open Tern (OnRow Agree offset)

/-- Power moment of the product of the two pair polynomials on the middle triple. -/
@[expose] def price (a : Row) (j : ℕ) := ∑ x ∈ a.m.keys, a.p.poly x*a.r.poly x*x^j

/-- Vanishing of the zeroth and first weighted moments. -/
abbrev Flat (a : Row) : Prop := price a 0 = 0 ∧ price a 1 = 0

variable {q : ℂ} {X Y : Finset G} {a : Row} {s t : Key → Key}

theorem zero_price (sh : Shape X a) (hit : OnRow X s t)
    (k : Key) (nz : k ≠ 0) (eqn : ∀ x, t x = k*a.p.poly x) (j : ℕ) (lt : j<2) :
    price a j = 0 := by
  let W := fun x => s x + t x
  let v := cut a.r.a (cut a.r.b W)
  have core : mu v j = 0 := by
    dsimp only [v,W]
    rw [mu_cut,mu_cut,mu_cut]
    simp only [hit.base (j+1+1) (Nat.succ_lt_succ (Nat.succ_lt_succ lt)),
      hit.base (j+1) (Nat.lt_succ_of_lt (Nat.succ_lt_succ lt)),
      hit.base j (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt lt)),mul_zero,sub_zero]
  have off (x : Key) (skip : x ∉ a.m.keys) : v x = 0 := by
    by_cases yes : x ∈ a.r.keys
    · have e := a.r.root yes
      change (x-a.r.a)*((x-a.r.b)*W x) = 0
      rw [← mul_assoc,show (x-a.r.a)*(x-a.r.b) = 0 from e,zero_mul]
    · have z : W x = 0 := hit.plus x (by rw [(regions sh).2]; simp [yes,skip])
      simp only [v,cut,z,mul_zero]
  apply cancel (2*k) _ (fun z => nz (cancel 2 _ (by decide) z))
  calc
    _ = ∑ x ∈ a.m.keys, v x*x^j := by
      rw [price,Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro x hx
      dsimp only [v,cut,W,Two.poly]
      rw [masked sh hit hx,eqn x]
      unfold Two.poly
      ring
    _ = ∑ x : Key, v x*x^j := by
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro x _ hx
      rw [off x hx,zero_mul]
    _ = 0 := core

theorem alternative (hq : IsPrimitiveRoot q 22) (live : Live q X Y)
    (sh : Shape X a) (ok : a.Proper) (col : (layer Y true).card = 4) :
    Agree Y ∨ Flat a := by
  obtain ⟨count,row⟩ := row_sizes sh ok
  rcases offset hq live row col with yes|⟨s,t,hit,lo,drop⟩
  · exact Or.inl yes
  obtain ⟨k,nz,e⟩ := lower_digit live.1 count sh.plus hit lo drop
  exact Or.inr ⟨zero_price sh hit k nz e 0 (by decide),zero_price sh hit k nz e 1 (by decide)⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
end
