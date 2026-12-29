module

public import RFT41C14SixSignalPair

public section

/- Marked equality uses the two actual strict keys of Y. The repeated slot drops out only after
both opposite phases are present. No normalization of q beyond the common ψ = -q. -/
open RF.T41.Fourteen.Rows.Four renaming wave_ne → wave_live

noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton RF.T41.Fourteen.Rows.Four

variable {ψ : ℂ} {Y : Finset I} {h x y a b i j k : I}

theorem marked_diff (hp : IsPrimitiveRoot ψ 7) (Y : Finset I)
    (h : I) (F : I → ℂ) (i j : I) :
    marked ψ Y h F i - marked ψ Y h F j =
      ∑ u ∈ Y, F u*(wave ψ ((u-h)*i) - wave ψ ((u-h)*j)) := by
  unfold marked rowSum
  rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro u _
  rw [mul_assoc,mul_assoc,← join hp,← join hp,
    show u*i + -(h*i) = (u-h)*i by ring,
    show u*j + -(h*j) = (u-h)*j by ring,mul_sub]

theorem odd_live (hp : IsPrimitiveRoot ψ 7) {r : I} (nz : r ≠ 0) :
    oddWave ψ r ≠ 0 := by
  apply sub_ne_zero.mpr
  apply distinct hp
  intro e
  apply mul_ne_zero (show (2:I) ≠ 0 by decide) nz
  linear_combination e

theorem shifted_away (s : a+b=2*h) (ik : i ≠ k) (xa : x ≠ a) (xb : x ≠ b) :
    ((x-h)*(i-k))^2 ≠ ((a-h)*(i-k))^2 := by
  have nd := sub_ne_zero.mpr ik
  apply distinct_sq
  · intro eq
    have p := mul_right_cancel₀ nd eq
    exact xa (by linear_combination p)
  · intro eq
    rw [← add_mul] at eq
    have p := (mul_eq_zero.mp eq).resolve_right nd
    exact xb (by linear_combination p - s)

theorem marked_pair (hp : IsPrimitiveRoot ψ 7)
    (s : a+b=2*h) (t : i+j=2*k) (ik : i ≠ k)
    (ya : a ∉ Y) (yb : b ∉ Y)
    (hy : Y={h,x,y}) (xh : x ≠ h) (yh : y ≠ h) (xy : x ≠ y) :
    marked ψ Y h (Five.gen ψ a b k i j k) i =
    marked ψ Y h (Five.gen ψ a b k i j k) j ↔ x+y=2*h := by
  have ah : a ≠ h := fun e => ya (by rw [e,hy]; simp)
  have xa : x ≠ a := fun e => ya (by rw [← e,hy]; simp)
  have xb : x ≠ b := fun e => yb (by rw [← e,hy]; simp)
  have ya' : y ≠ a := fun e => ya (by rw [← e,hy]; simp)
  have yb' : y ≠ b := fun e => yb (by rw [← e,hy]; simp)
  have nd := sub_ne_zero.mpr ik
  have nr := mul_ne_zero (sub_ne_zero.mpr ah) nd
  have nz := mul_ne_zero (sub_ne_zero.mpr xh) nd
  have nw := mul_ne_zero (sub_ne_zero.mpr yh) nd
  have zw : (x-h)*(i-k) ≠ (y-h)*(i-k) := by
    intro eq
    have e := mul_right_cancel₀ nd eq
    exact xy (by linear_combination e)
  have criterion := signal_iff hp nr nz nw zw
    (shifted_away s ik xa xb) (shifted_away s ik ya' yb')
  have hn : h ∉ ({x,y} : Finset I) := by simp [xh.symm,yh.symm]
  have xn : x ∉ ({y} : Finset I) := by simp [xy]
  have nzfac := mul_ne_zero (odd_live hp nr) (wave_live hp (-(h*k)))
  rw [← sub_eq_zero,marked_diff hp,hy,Finset.sum_insert hn,Finset.sum_insert xn,
    Finset.sum_singleton,sub_self,zero_mul,zero_mul,sub_self,mul_zero,zero_add,
    signal_at hp s t x,signal_at hp s t y,← mul_add]
  constructor
  · intro eq
    have e := criterion.mp ((mul_eq_zero.mp eq).resolve_left nzfac)
    rw [← add_mul] at e
    have p := (mul_eq_zero.mp e).resolve_right nd
    linear_combination p
  · intro opposed
    apply mul_eq_zero.mpr
    right
    apply criterion.mpr
    linear_combination (i-k)*opposed

end RF.T41.Fourteen.Rows.Six
