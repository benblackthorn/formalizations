module

public import Order25LinesPhysical

/-! Show that ordinary equivalence preserves the row translation property. -/

public section

namespace Order25.RowIncidence.Physical
open LegendrePairs.Order25.Lines (Square PhysicalOrd RowArm)
open scoped ComplexConjugate

private theorem reverse_phase {x : ℂ} (hx : x * conj x = 1) :
    conj x * conj (conj x) = 1 := by
  rw [show conj (conj x) = x by simp,mul_comm]
  exact hx

private theorem pair_phase {x y : ℂ} (hx : x * conj x = 1) (hy : y * conj y = 1) :
    (x*y) * conj (x*y) = 1 := by
  rw [map_mul,mul_mul_mul_comm,hx,hy,one_mul]

theorem ordinary_reverse {H G : Square} (h : PhysicalOrd H G) : PhysicalOrd G H := by
  obtain ⟨R,S,a,b,ha,hb,e⟩ := h
  refine ⟨R.symm,S.symm,fun i => conj (a (R.symm i)),fun j => conj (b (S.symm j)),
    (fun i => reverse_phase (ha _)),(fun j => reverse_phase (hb _)),?_⟩
  intro i j
  rw [e,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  calc
    H i j = H i j * (a (R.symm i) * conj (a (R.symm i))) *
        (b (S.symm j) * conj (b (S.symm j))) := by rw [ha (R.symm i),hb (S.symm j),mul_one,mul_one]
    _ = _ := by ring

/-- Row gain a changes the orbit scalar but cannot change whether
the multiplier on the column labels is nonconstant. -/
theorem push_arm {H G : Square} (h : PhysicalOrd H G) (r : RowArm H) : RowArm G := by
  obtain ⟨R,S,a,b,ha,hb,e⟩ := h
  obtain ⟨T,u,v,hu,hv,⟨x,y,hxy⟩,p⟩ := r
  let U := R.trans (T.trans R.symm)
  refine ⟨U,fun i => a (U i) * conj (a i) * u (R i), fun j => v (S j),
    (fun i => pair_phase (pair_phase (ha _) (reverse_phase (ha i))) (hu _)),
    (fun j => hv _),⟨S.symm x,S.symm y,?_⟩,?_⟩
  · simpa only [Equiv.apply_symm_apply] using hxy
  · intro i j
    have t : R (U i) = T (R i) := R.apply_symm_apply _
    rw [e,t,p,e]
    calc
      H (R i) (S j) * u (R i) * v (S j) * a (U i) * b j =
          H (R i) (S j) * u (R i) * v (S j) * a (U i) * b j *
          (a i * conj (a i)) := by rw [ha i,mul_one]
      _ = _ := by ring

theorem arm_iff {H G : Square} (h : PhysicalOrd H G) : RowArm H ↔ RowArm G :=
  ⟨push_arm h,push_arm (ordinary_reverse h)⟩

end Order25.RowIncidence.Physical
