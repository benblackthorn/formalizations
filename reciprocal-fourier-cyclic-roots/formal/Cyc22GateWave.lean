module

public import Cyc22GateMotion

public section

/- A same-root kernel test at every mask, including erased masks.
   The twist acts on the vector and the labelled entries simultaneously. -/
noncomputable section
namespace Cyc22.LengthInterface.Boundary.Gate

variable {w z : ℂ} {a b : Step} {σ : ℂ ≃+* ℂ}
  {f g : G → ℂ}

private theorem tiny (σ : ℂ ≃+* ℂ) (c : ℂ) : σ c = 0 ↔ c = 0 := by
  constructor
  · intro h
    exact σ.injective (h.trans (map_zero σ).symm)
  · intro h
    rw [h,map_zero]

theorem carry (hz : IsPrimitiveRoot z 22) (A V : Finset G)
    (law : ∀ i j, coeff z (act a i) (act b j) =
      row z a b i * σ (coeff w i j) * col z a b j)
    (vec : ∀ j, col z a b j * g (act b j) = σ (f j)) :
    (Fault w A V f ↔ Fault z (move a A) (move b V) g) ∧ (f = 0 ↔ g = 0) := by
  have hzv (j : G) : f j = 0 ↔ g (act b j) = 0 := by
    have nc : col z a b j ≠ 0 := coeff_ne hz _ _
    rw [← tiny σ,← vec j,mul_eq_zero, or_iff_right nc]
  have hzw (i : G) : wave w f i = 0 ↔ wave z g (act a i) = 0 := by
    have h : wave z g (act a i) = row z a b i * σ (wave w f i) := by
      unfold wave
      rw [← (act b).sum_comp (fun j => coeff z (act a i) j * g j),
        map_sum,Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [law i j, mul_assoc (row z a b i * _) (col z a b j),vec j,map_mul,mul_assoc]
    have nr : row z a b i ≠ 0 := coeff_ne hz _ _
    rw [h,mul_eq_zero,or_iff_right nr,tiny]
  constructor
  · constructor
    · intro hf
      constructor
      · intro k
        obtain ⟨j,rfl⟩ := (act b).surjective k
        rw [moved,← hzv]
        exact hf.1 j
      · intro k
        obtain ⟨i,rfl⟩ := (act a).surjective k
        rw [moved,← hzw]
        exact hf.2 i
    · intro hg
      exact ⟨fun j hj => (hzv j).mpr (hg.1 _ (mt (moved b V j).mp hj)),
        fun i hi => (hzw i).mpr (hg.2 _ ((moved a A i).mpr hi))⟩
  · constructor
    · intro h
      funext k
      obtain ⟨j,rfl⟩ := (act b).surjective k
      exact (hzv j).mp (congrFun h j)
    · intro h
      funext j
      exact (hzv j).mpr (congrFun h (act b j))

theorem clear_move (hz : IsPrimitiveRoot z 22) (align : Aligned w z a b) (A V : Finset G) :
    Clear w A V ↔ Clear z (move a A) (move b V) := by
  obtain ⟨σ,law⟩ := factors hz align
  constructor
  · intro h g hg
    let f : G → ℂ := fun j => σ.symm (col z a b j * g (act b j))
    obtain ⟨r,e⟩ := carry (f := f) (g := g) hz A V law
      (fun j => (σ.apply_symm_apply _).symm)
    exact e.mp (h _ (r.mpr hg))
  · intro h f hf
    let g : G → ℂ := fun j =>
      (col z a b ((act b).symm j))⁻¹ * σ (f ((act b).symm j))
    have v (j : G) : col z a b j * g (act b j) = σ (f j) := by
      have nc : col z a b j ≠ 0 := coeff_ne hz _ _
      dsimp only [g]
      rw [Equiv.symm_apply_apply,← mul_assoc,mul_inv_cancel₀ nc,one_mul]
    obtain ⟨r,e⟩ := carry hz A V law v
    exact e.mpr (h _ (r.mp hf))

end Cyc22.LengthInterface.Boundary.Gate
end
