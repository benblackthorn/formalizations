module

public import RFT21KoszulDescendInterface

public section

/- Read the degree-one relation at the distinguished letter. We
   deliberately put that row first in f, irrespective of when it
   is imposed in the quotient. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Koszul

variable {R : Type*} [CommRing R] {n : ℕ}

/-- All-false index of the degree-zero basis vector. -/
@[expose] def base : (k : ℕ) → Bits k
  | 0 => ()
  | k+1 => (false,base k)

/-- Unit chain concentrated in degree zero. -/
@[expose] def vac : (k : ℕ) → Chain R k
  | 0 => fun _ => 1
  | k+1 => pack (vac k) 0

theorem vac_at (k : ℕ) : vac (R:=R) k (base k) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem vac_low (k : ℕ) : lo (vac (R:=R) (k+1)) = vac k := rfl
theorem vac_high (k : ℕ) : hi (vac (R:=R) (k+1)) = 0 := rfl

theorem vac_cycle (f : Fin n → R) : diff f (vac n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply pair_ext
    · rw [diff_lo,vac_low,vac_high,ih,smul_zero,add_zero,map_zero]
    · rw [diff_hi,vac_high,map_zero,neg_zero,map_zero]

theorem marked (a : Fin (n+1) → R) :
    hi (hom a (vac (n+1))) (base n) = a 0 := by
  rw [hom_hi,vac_low,vac_high,map_zero,sub_zero]
  change a 0 * vac n (base n) = _
  rw [vac_at,mul_one]

/-- Sequence with the specified new first term. -/
@[expose] def prepend (a : R) (v : Fin n → R) : Fin (n+1) → R :=
  Fin.cases a v

theorem dot_cons (f : Fin (n+1) → R) (a : R) (v : Fin n → R) :
    dot f (prepend a v) = f 0 * a + dot (tail f) v := by
  have t : tail (prepend a v) = v := funext fun _ => rfl
  rw [dot,t]; rfl

theorem boundary_base (f : Fin n → R) (z : Chain R n) :
    ∃ v : Fin n → R, dot f v = diff f z (base n) := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := ih (tail f) (lo z)
    refine ⟨prepend (hi z (base n)) v,?_⟩
    rw [dot_cons,hv]
    change _ = lo (diff f z) (base n)
    rw [diff_lo,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_comm]

theorem syzygy {J : Ideal R} {f : Fin (n+1) → R}
    (w : Witness f J (n+1)) (a : Fin (n+1) → R) (hz : dot f a ∈ J) :
    ∃ v : Fin n → R, a 0 + dot (tail f) v ∈ J := by
  have cycle : Inside J (diff f (hom a (vac (n+1)))) := by
    have h := contraction f a (vac (n+1))
    rw [vac_cycle,map_zero,add_zero] at h
    rw [h]
    intro i
    change dot f a * vac (n+1) i ∈ J
    rw [mul_comm]
    exact J.smul_mem _ hz
  obtain ⟨z,_,hz'⟩ := degree_one w _ (hom_above a _ (floor_zero _)) cycle
  obtain ⟨v,hv⟩ := boundary_base (tail f) (hi z)
  have rel : hi (hom a (vac (n+1))) (base n) - hi (diff f z) (base n) ∈ J :=
    hz' (true,base n)
  rw [marked,diff_hi,Pi.neg_apply,sub_neg_eq_add,← hv] at rel
  exact ⟨v,rel⟩

end Koszul
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
