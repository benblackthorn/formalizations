module

public import RFT41C14SixPrice
public import RFT41C14SevenGuard
public import RFT41C14SixPacked

public section

/- The centering is in the fourth-moment functional, not a physical change of root or a
separately chosen chart. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton RF.T41.Fourteen.Rows.Four

variable {ψ : ℂ} {P M Y : Finset I} {h i j k n p : I}

/-- Power sum over the second layer centred at the given position. -/
@[expose] def powerY := @RF.T41.Fourteen.Rows.Seven.moment

theorem ticket_test (Y : Finset I) (u : I → I) (a : I) (d : ℕ) :
    moment (ticket Y u) a d = ∑ x ∈ Y,(u x-a)^d := by
  simp only [moment,ticket,Int.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [Finset.sum_eq_single (u x)]
  · simp
  · intro z _ ne
    rw [ite_eq_right ne.symm,Int.cast_zero,zero_mul]
  · simp

theorem ticket_center (Y : Finset I) (h i n : I) (d : ℕ) :
    moment (ticket Y (exponentAt h i n)) (h*n) d =
      powerY Y h d*(n-i)^d := by
  rw [ticket_test]
  unfold powerY RF.T41.Fourteen.Rows.Seven.moment
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro x _
  have e : exponentAt h i n x - h*n = (x-h)*(n-i) := by
    unfold exponentAt
    ring
  rw [e,mul_pow]

theorem marked_moment (Y : Finset I) (h i k n : I) (d : ℕ) :
    moment (diff Y h i k n) (h*n) d =
      powerY Y h d*((n-i)^d-(n-k)^d) := by
  have eq : moment (diff Y h i k n) (h*n) d =
      moment (ticket Y (exponentAt h i n)) (h*n) d -
      moment (ticket Y (exponentAt h k n)) (h*n) d := by
    simp only [moment,diff,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
  rw [eq,ticket_center,ticket_center,mul_sub]

theorem live_entry (hp : IsPrimitiveRoot ψ 7) (one : Pᶜ={h})
    (ni : n≠i) (nk : n≠k) :
    borderEntry ψ P Y h i k n= -2*rowSum ψ Y (atom ψ h i k) n := by
  rw [borderEntry,shot,spike hp (apart_from one),ite_eq_right ni,ite_eq_right nk]
  ring

theorem both_live (hp : IsPrimitiveRoot ψ 7) (one : Pᶜ={h})
    (g : Gaps M i j k) (mn : n ∈ M) (mp : p ∈ M) :
    borderDet ψ P Y h i j k n p=0 ↔
    rowSum ψ Y (atom ψ h i k) n * rowSum ψ Y (atom ψ h j k) p =
    rowSum ψ Y (atom ψ h j k) n * rowSum ψ Y (atom ψ h i k) p := by
  have ni : n≠i := fun e => g.out.1 (e ▸ mn)
  have nj : n≠j := fun e => g.out.2.1 (e ▸ mn)
  have nk : n≠k := fun e => g.out.2.2 (e ▸ mn)
  have pi' : p≠i := fun e => g.out.1 (e ▸ mp)
  have pj : p≠j := fun e => g.out.2.1 (e ▸ mp)
  have pk : p≠k := fun e => g.out.2.2 (e ▸ mp)
  rw [borderDet,live_entry hp one ni nk,live_entry hp one pj pk,
    live_entry hp one nj nk,live_entry hp one pi' pk]
  constructor
  · intro e
    apply mul_left_cancel₀ (by norm_num : (4:ℂ)≠0)
    linear_combination e
  · intro e
    linear_combination 4*e

theorem fourth_diff (Y : Finset I) (h i j k n p : I) :
    moment (paired (diff Y h i k n) (diff Y h j k p)) (h*n+h*p) 4 -
    moment (paired (diff Y h j k n) (diff Y h i k p)) (h*n+h*p) 4 =
    12*(k-i)*(k-j)*(i-j)*(n-p)*(powerY Y h 2 ^ 2 - powerY Y h 1 * powerY Y h 3) := by
  rw [paired_fourth,paired_fourth]
  simp only [marked_moment,pow_zero,sub_self,mul_zero,zero_mul,zero_add,add_zero]
  ring

theorem necessary02 (hp : IsPrimitiveRoot ψ 7) (one : Pᶜ={h})
    (g : Gaps M i j k) (mn : n ∈ M) (mp : p ∈ M) (np : n≠p)
    (zero : borderDet ψ P Y h i j k n p=0) :
    powerY Y h 2 ^ 2 = powerY Y h 1 * powerY Y h 3 := by
  have mult := (both_live hp one g mn mp).mp zero
  simp only [← diff_wave hp] at mult
  have eq := paired_injective hp (f := diff Y h i k n) (g := diff Y h j k p)
    (v := diff Y h j k n) (w := diff Y h i k p)
    (by simp only [diff_mass,zero_mul]) mult
  have e := fourth_diff Y h i j k n p
  rw [eq,sub_self] at e
  have live := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (show (12:I)≠0 by decide) (sub_ne_zero.mpr g.ik.symm))
    (sub_ne_zero.mpr g.jk.symm)) (sub_ne_zero.mpr g.ij)) (sub_ne_zero.mpr np)
  exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left live)

end RF.T41.Fourteen.Rows.Six
