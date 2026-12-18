module

public import ConductorDescent.Statements.CrossingRectangles
import ConductorDescent.Support.Base

/-!
# Products in a rectangle of two prime cycles
-/

public section

namespace ConductorDescent

open Boundary Finset
open scoped Classical

variable {k a b : ℕ} {x y x' y' : ℂ} {S T : Finset ℂ}

theorem ratio_order (pa : a.Prime) (ny : y ≠ 0)
    (h : x ^ a = y ^ a) (ne : x ≠ y) : orderOf (x / y) = a := by
  have : Fact a.Prime := ⟨pa⟩
  exact orderOf_eq_prime (by rw [div_pow, h, div_self (pow_ne_zero _ ny)])
    (mt (div_eq_one_iff_eq ny).mp ne)

theorem diagonal_order (pa : a.Prime) (pb : b.Prime) (ab : a ≠ b)
    (nx : x' ≠ 0) (ny : y ≠ 0)
    (hx : x ^ a = x' ^ a) (hy : y ^ b = y' ^ b)
    (dx : x ≠ x') (dy : y ≠ y') :
    orderOf (x / y / (x' / y')) = a * b := by
  have ex := ratio_order pa nx hx dx
  have ey := ratio_order pb ny hy.symm dy.symm
  rw [div_div_div_comm, div_eq_mul_inv (x / x'), inv_div]
  rw [(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime, ex, ey]
  rw [ex, ey]
  exact (Nat.coprime_primes pa pb).mpr ab

theorem pin_powers (co : a.Coprime b) (ny : y ≠ 0)
    (ha : x ^ a = y ^ a) (hb : x ^ b = y ^ b) : x = y := by
  apply (div_eq_one_iff_eq ny).mp
  apply orderOf_eq_one_iff.mp
  exact Nat.eq_one_of_dvd_coprimes co
    (orderOf_dvd_of_pow_eq_one (by rw [div_pow, ha, div_self (pow_ne_zero _ ny)]))
    (orderOf_dvd_of_pow_eq_one (by rw [div_pow, hb, div_self (pow_ne_zero _ ny)]))

theorem rectangle_nodup (co : a.Coprime b) (s : CycleBlock id a S) (t : CycleBlock id b T)
    (sn : ∀ z ∈ S, z ≠ 0) (tn : ∀ z ∈ T, z ≠ 0) : (ratioList S T).Nodup := by
  refine (Multiset.nodup_map_iff_inj_on (S ×ˢ T).nodup).mpr ?_
  rintro ⟨x, y⟩ h ⟨w, z⟩ g he
  obtain ⟨xs, yt⟩ := mem_product.mp (mem_val.mp h)
  obtain ⟨ws, zt⟩ := mem_product.mp (mem_val.mp g)
  change x / y = w / z at he
  have e : x / w = y / z :=
    (div_eq_div_iff (sn w ws) (tn z zt)).mpr
      (((div_eq_div_iff (tn y yt) (tn z zt)).mp he).trans (mul_comm _ _))
  have ha : x ^ a = w ^ a := s.2.2 x xs w ws
  have hb : y ^ b = z ^ b := t.2.2 y yt z zt
  have hw : x = w := by
    apply pin_powers co (sn w ws) ha
    apply (div_eq_one_iff_eq (pow_ne_zero _ (sn w ws))).mp
    rw [← div_pow, e, div_pow, hb, div_self (pow_ne_zero _ (tn z zt))]
  have hz : y = z := (div_eq_one_iff_eq (tn z zt)).mp
    (e.symm.trans (by rw [hw, div_self (sn w ws)]))
  exact Prod.ext hw hz

theorem ratio_pair {z : ℂ} : z ∈ ratioList S T ↔ ∃ x ∈ S, ∃ y ∈ T, x / y = z := by
  constructor
  · intro h
    obtain ⟨⟨x, y⟩, hp, rfl⟩ := Multiset.mem_map.mp h
    exact ⟨x, (mem_product.mp (mem_val.mp hp)).1, y, (mem_product.mp (mem_val.mp hp)).2, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact Multiset.mem_map.mpr ⟨(x, y), mem_val.mpr (mem_product.mpr ⟨hx, hy⟩), rfl⟩

theorem common_power (s : CycleBlock id a S) (t : CycleBlock id b T) :
    ∀ x ∈ ratioList S T, ∀ y ∈ ratioList S T, x ^ (a * b) = y ^ (a * b) := by
  intro z hz w hw
  obtain ⟨x, xs, y, yt, rfl⟩ := ratio_pair.mp hz
  obtain ⟨u, us, v, vt, rfl⟩ := ratio_pair.mp hw
  have ha : x ^ a = u ^ a := s.2.2 x xs u us
  have hb : y ^ b = v ^ b := t.2.2 y yt v vt
  rw [div_pow, div_pow, pow_mul, pow_mul u, ha, Nat.mul_comm, pow_mul y, pow_mul v, hb]

theorem ratio_count (P : ℂ → Prop) [DecidablePred P] (S T : Finset ℂ) :
    ((ratioList S T).filter P).card = ((S ×ˢ T).filter fun v => P (v.1 / v.2)).card := by
  rw [ratioList, Multiset.filter_map, Multiset.card_map]
  rfl

/-- Let a and b be primes, possibly equal, and suppose z = x/y with z^(ab) = 1.
The order of z is composite exactly when z^a ≠ 1 and z^b ≠ 1. -/
theorem composite_ratio (pa : a.Prime) (pb : b.Prime) (ny : y ≠ 0)
    (h : (x / y) ^ (a * b) = 1) :
    compositeOrder (x / y) ↔ x ^ a ≠ y ^ a ∧ x ^ b ≠ y ^ b := by
  have test (n : ℕ) : orderOf (x / y) ∣ n ↔ x ^ n = y ^ n := by
    rw [orderOf_dvd_iff_pow_eq_one, div_pow, div_eq_one_iff_eq (pow_ne_zero _ ny)]
  constructor
  · rintro ⟨gt, np⟩
    have f (n : ℕ) (p : n.Prime) (e : x ^ n = y ^ n) : False := by
      have he := ((Nat.dvd_prime p).mp ((test n).mpr e)).resolve_left gt.ne'
      exact np (he.symm ▸ p)
    exact ⟨f _ pa, f _ pb⟩
  · rintro ⟨na, nb⟩
    have ne : x / y ≠ 1 := fun eq => na (congrArg (· ^ a) ((div_eq_one_iff_eq ny).mp eq))
    refine ⟨nontrivial_order (Nat.mul_pos pa.pos pb.pos) h ne, fun p => ?_⟩
    exact ((p.dvd_mul.mp (orderOf_dvd_of_pow_eq_one h)).elim
      (fun d => na ((test a).mp d)) (fun d => nb ((test b).mp d)))

end ConductorDescent
