module

public import Cyc22RadialForm

public section

/- The difference of directions belongs to the MOVED kernel:
   its support is in Aᶜ, and its transform is zero on B = −Vᶜ. -/
namespace Cyc22.LengthInterface.Boundary.Flux

variable {q : ℂ} {A V : Finset G} {h w a b : Vec}

theorem padded (hv : V.card = 11) (s : Lines q A V h w) :
    Fault q A V w ∧ w ≠ 0 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j hj
    by_contra hn
    exact hj ((s.2.1 j).mp hn)
  · intro i hi
    by_contra hn
    exact (Finset.mem_compl.mp ((s.2.2.2 i).mp hn)) hi
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < V.card by rw [hv]; decide)
  intro e
  exact ((s.2.1 j).mpr hj) (congrFun e j)

theorem difference (hq : IsPrimitiveRoot q 22) (s : Lines q A V h w)
    (da : Direction q A V h a) (db : Direction q A V h b) :
    Fault q (freqZeros V) Aᶜ (fun i => b i - a i) := by
  have u := units hq s
  constructor
  · intro i hi
    have mem : i ∈ A := by
      by_contra no
      exact hi (Finset.mem_compl.mpr no)
    exact sub_eq_zero.mpr (mul_left_cancel₀ (u.1 i mem)
      ((db.1 i mem).trans (da.1 i mem).symm))
  intro j hj
  rw [wave_diff]
  exact sub_eq_zero.mpr (mul_left_cancel₀ (u.2.1 j hj)
    ((db.2 j hj).trans (da.2 j hj).symm))

theorem gauge (hq : IsPrimitiveRoot q 22) (live : Live q A V)
    (s : Lines q A V h w) (da : Direction q A V h a) (db : Direction q A V h b) :
    ∃ c : ℂ, ∀ i, b i = a i + c * wave q w i := by
  have moved : Live q (freqZeros V) Aᶜ := (turn_iff hq (A,V)).mp live
  have rk : (subFourier q (freqZeros V) Aᶜ).rank + 1 = (Aᶜ).card := by
    rw [moved.2.2.1,moved.2.1]
  obtain ⟨ft,ne⟩ := padded moved.2.1 (moving_lines hq s)
  let d : Vec := fun i => b i - a i
  by_cases hd : d = 0
  · refine ⟨0,fun i => ?_⟩
    have e : b i - a i = 0 := congrFun hd i
    rw [zero_mul,add_zero]
    exact sub_eq_zero.mp e
  have fd : Fault q (freqZeros V) Aᶜ d := difference hq s da db
  obtain ⟨c,_,e⟩ := proportional rk ft ne fd hd
  refine ⟨c,fun i => ?_⟩
  rw [e i]
  change b i = a i + (b i - a i)
  ring

end Cyc22.LengthInterface.Boundary.Flux
