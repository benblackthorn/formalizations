module

public import Cyc22EraseRankLine

public section

/- Reflection is on the OUTPUT label of the first positive wave,
   with the exact factor 1/22. The same q is used twice. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving
open scoped BigOperators Classical

variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

variable {q : ℂ} {k : ↥(roster q)} {h w a : G → ℂ}

/-- Normalized reflected signal evaluated at a selected column. -/
@[expose] def toLive (q : ℂ) (k : ↥(roster q)) (v : G → ℂ) (i : ↥(k.val.2)) : ℂ :=
  reflected q v i.val

theorem toLive_null
    (inverse : ∀ v : G → ℂ, fwd q (reflected q v) = v)
    (k : ↥(roster q)) (v : G → ℂ)
    (time : ∀ i ∈ A q k, v i = 0) (freq : ∀ j ∈ B q k, fwd q v j = 0) :
    toLive q k v ∈ LinearMap.ker (liveMap q k) := by
  change (subFourier q (A q k) k.val.2).mulVec
    (fun i => reflected q v i.val) = 0
  funext i
  rw [block_read q _ _ _ (reflected_support q k.val.2 v freq) i,inverse v]
  exact time i.val i.property

theorem toLive_nonzero
    (inverse : ∀ v : G → ℂ, fwd q (reflected q v) = v)
    (k : ↥(roster q)) (x : G → ℂ) (freq : ∀ j ∈ B q k, fwd q x j = 0)
    (L : G) (nz : x L ≠ 0) : toLive q k x ≠ 0 := by
  intro z
  have zero (i : G) : reflected q x i = 0 := by
    by_cases hi : i ∈ k.val.2
    · exact congrFun z ⟨i,hi⟩
    · exact reflected_support q k.val.2 x freq i hi
  apply nz
  rw [← congrFun (inverse x) L]
  simp [fwd,zero]

theorem fromLive_scale
    (inverse : ∀ v : G → ℂ, fwd q (reflected q v) = v)
    (k : ↥(roster q)) (v x : G → ℂ)
    (fv : ∀ j ∈ B q k, fwd q v j = 0) (fx : ∀ j ∈ B q k, fwd q x j = 0)
    (c : ℂ) (rel : ∀ i, toLive q k v i = c*toLive q k x i) :
    ∀ i, v i = c*x i := by
  have allSlots (i : G) : reflected q v i = c*reflected q x i := by
    by_cases hi : i ∈ k.val.2
    · exact rel ⟨i,hi⟩
    · rw [reflected_support q k.val.2 v fv i hi,
        reflected_support q k.val.2 x fx i hi,mul_zero]
  intro j
  rw [← congrFun (inverse v) j,← congrFun (inverse x) j]
  simp only [fwd,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [allSlots i,mul_left_comm]

theorem Germ.primal_of_live (m : Germ R q k h w)
    (inverse : ∀ v : G → ℂ, fwd q (reflected q v) = v)
    (L : G) (nz : wave q w L ≠ 0) : PrimalLine q k w := by
  intro v time freq
  have xn := toLive_nonzero inverse k (wave q w) m.target_zero L nz
  have xk := toLive_null inverse k (wave q w) (fun i hi => (m.timeSet i).mpr hi)
    m.target_zero
  have vk := toLive_null inverse k v time freq
  obtain ⟨c,hc⟩ := live_kernel_line q k _ _ xn xk vk
  exact ⟨c,fromLive_scale inverse k v (wave q w) freq m.target_zero c hc⟩

end Cyc22.LengthInterface.Erasure.Moving
end
