module

public import Order25LinesStatement
public import Order25RowIncidence
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod

/-! Show that a combination of two distinct normalized directions with both coefficients
nonzero cannot be a multiple of another direction. -/

public section

namespace Order25.RowIncidence.Geometry

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

private theorem unit_at_one (π : Directions) (k : F) : dir π k 1 ≠ 0 := by
  intro h
  exact one_ne_zero ((π k).injective (sub_eq_zero.mp h))

/-- Unique representative of the physical permutation direction with values 0,1 at 0,1. -/
@[expose]
def ray (π : Directions) (k : F) : Equiv.Perm F where
  toFun s := (dir π k 1)⁻¹ * dir π k s
  invFun t := (π k).symm (dir π k 1 * t + π k 0)
  left_inv s := by
    change (π k).symm (dir π k 1 * ((dir π k 1)⁻¹ * dir π k s) + π k 0) = s
    rw [← mul_assoc, mul_inv_cancel₀ (unit_at_one π k), one_mul]
    unfold dir
    rw [sub_add_cancel, Equiv.symm_apply_apply]
  right_inv t := by
    change (dir π k 1)⁻¹ * (π k ((π k).symm (dir π k 1 * t + π k 0)) - π k 0) = t
    rw [Equiv.apply_symm_apply, add_sub_cancel_right, ← mul_assoc,
      inv_mul_cancel₀ (unit_at_one π k), one_mul]

theorem ray_zero (π : Directions) (k : F) : ray π k 0 = 0 := by
  change (dir π k 1)⁻¹ * (π k 0 - π k 0) = 0
  rw [sub_self, mul_zero]

theorem ray_one (π : Directions) (k : F) : ray π k 1 = 1 :=
  inv_mul_cancel₀ (unit_at_one π k)

theorem dir_ray (π : Directions) (k s : F) :
    dir π k s = dir π k 1 * ray π k s := by
  change dir π k s = dir π k 1 * ((dir π k 1)⁻¹ * dir π k s)
  rw [← mul_assoc, mul_inv_cancel₀ (unit_at_one π k), one_mul]

theorem constant_iff (π : Directions) :
    (∀ k, ray π k = ray π 0) ↔ Common π := by
  constructor
  · intro h k
    refine ⟨dir π 0 1 * (dir π k 1)⁻¹,
      mul_ne_zero (unit_at_one π 0) (inv_ne_zero (unit_at_one π k)), ?_⟩
    intro s
    rw [mul_assoc]
    change dir π 0 s = dir π 0 1 * ray π k s
    rw [h k]
    exact dir_ray π 0 s
  · intro h k
    obtain ⟨c,_,hc⟩ := h k
    apply Equiv.ext
    intro s
    apply mul_left_cancel₀ (unit_at_one π 0)
    calc
      dir π 0 1 * ray π k s = c * dir π k s := by
        rw [hc 1, mul_assoc, ← dir_ray]
      _ = dir π 0 1 * ray π 0 s := (hc s).symm.trans (dir_ray π 0 s)

private def total (f : F → F) : F := f 0 + f 1 + f 2 + f 3 + f 4
private def dot (f g : F → F) : F := total (fun x => f x * g x)

private theorem total_eq (f : F → F) : total f = ∑ t : Fin 5, f t :=
  (Fin.sum_univ_five (show Fin 5 → F from f)).symm

private theorem reindex (p : Equiv.Perm F) (f : F → F) :
    total (fun t => f (p t)) = total f := by
  rw [total_eq, total_eq]
  exact Equiv.sum_comp (show Equiv.Perm (Fin 5) from p) (show Fin 5 → F from f)

private theorem vanishing (p : Equiv.Perm F) : total p = 0 ∧ dot p p = 0 := by
  constructor
  · exact (reindex p id).trans (by decide : total id = 0)
  · exact (reindex p (fun t => t * t)).trans
      (by decide : total (fun t => t * t) = 0)

private theorem scalar_cut (f : F → F) (h0 : f 0 = 0) (h1 : f 1 = 0)
    (sum : total f = 0) (ip : dot id f = 0) (sq : dot f f = 0) :
    ∀ s : F, f s = 0 := by
  simp only [dot,total,id_eq,h0,h1,mul_zero,zero_add] at sum ip sq
  have b : f 2 = f 4 := by
    calc
      _ = 3 * (f 2 + f 3 + f 4) - (2 * f 2 + 3 * f 3 + 4 * f 4) + f 4 := by ring
      _ = _ := by rw [sum, ip]; ring
  have c : f 3 = -2 * f 4 := by
    calc
      _ = (2 * f 2 + 3 * f 3 + 4 * f 4) - 2 * (f 2 + f 3 + f 4) - 2 * f 4 := by ring
      _ = _ := by rw [sum, ip]; ring
  have d : f 4 = 0 := by
    have h : 6 * (f 4 * f 4) = 0 := by
      rw [b,c] at sq
      calc
        _ = f 4 * f 4 + (-2 * f 4) * (-2 * f 4) + f 4 * f 4 := by ring
        _ = _ := sq
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
      (by decide : (6:F) ≠ 0))).elim id id
  have cover : ∀ t : F, t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 := by decide
  intro s
  rcases cover s with e|e|e|e|e
  · rw [e,h0]
  · rw [e,h1]
  · rw [e,b,d]
  · rw [e,c,d,mul_zero]
  · rw [e,d]

private theorem rigid (p q : Equiv.Perm F) (p0 : p 0 = 0) (p1 : p 1 = 1)
    (q0 : q 0 = 0) (q1 : q 1 = 1) (h : dot p q = 0) : p = q := by
  let f (s : F) := q (p.symm s) - s
  have point (t : F) : f (p t) = q t - p t := by
    unfold f
    rw [Equiv.symm_apply_apply]
  have a : total f = 0 := by
    rw [← reindex p f]
    simp only [point]
    calc
      _ = total q - total p := by unfold total; ring
      _ = _ := by rw [(vanishing p).1, (vanishing q).1, sub_self]
  have b : dot id f = 0 := by
    unfold dot
    rw [← reindex p]
    simp only [point,id_eq]
    calc
      _ = dot p q - dot p p := by unfold dot total; ring
      _ = _ := by rw [h, (vanishing p).2, sub_self]
  have c : dot f f = 0 := by
    unfold dot
    rw [← reindex p]
    simp only [point]
    calc
      _ = dot q q - 2 * dot p q + dot p p := by unfold dot total; ring
      _ = _ := by rw [(vanishing p).2, (vanishing q).2, h]; ring
  have z := scalar_cut f (by simpa only [p0,q0,sub_self] using point 0)
      (by simpa only [p1,q1,sub_self] using point 1) a b c
  apply Equiv.ext
  intro s
  exact (sub_eq_zero.mp ((point s).symm.trans (z (p s)))).symm

/-- Any third permutation line through two genuinely used directions forces them equal. -/
theorem no_three (π : Directions) (i j k a b c : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ s, a * ray π i s + b * ray π j s = c * ray π k s) :
    ray π i = ray π j := by
  let p := ray π i
  let q := ray π j
  let r := ray π k
  have test : (2*a*b) * dot p q = 0 := by
    let v (s : F) := a * p s + b * q s
    have hv : v = fun s => c * r s := funext h
    calc
      _ = dot v v - a^2 * dot p p - b^2 * dot q q := by unfold dot total v; ring
      _ = c^2 * dot r r - a^2 * dot p p - b^2 * dot q q := by
        rw [hv]
        unfold dot total
        ring
      _ = _ := by rw [(vanishing p).2, (vanishing q).2, (vanishing r).2]; ring
  have nz : 2*a*b ≠ 0 := mul_ne_zero (mul_ne_zero (by decide : (2:F) ≠ 0) ha) hb
  exact rigid p q (ray_zero π i) (ray_one π i) (ray_zero π j) (ray_one π j)
    ((mul_eq_zero.mp test).resolve_left nz)

end Order25.RowIncidence.Geometry
