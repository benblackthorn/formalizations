module

public import Cyc22LiveClean

public section

/- Rank ten selects a single line, not a scalar normalization.
   The four supports still require all four erasure conditions. -/
noncomputable section
namespace Cyc22.LengthInterface.Boundary

variable {q : ℂ} {A V : Finset G} {f : G → ℂ}

theorem to_fault (hf : ExactSupport f V) (hw : ExactSupport (wave q f) Aᶜ) :
    Fault q A V f := by
  constructor
  · intro i hi
    by_contra n
    exact hi ((hf i).mp n)
  · intro i hi
    by_contra n
    exact (Finset.mem_compl.mp ((hw i).mp n)) hi

theorem solid_of_full (hv : V.card = 11) (hr : (subFourier q A V).rank = 10)
    (hf : ExactSupport f V) (hw : ExactSupport (wave q f) Aᶜ) : Solid q A V := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < V.card by rw [hv]; decide)
  have nf : f ≠ 0 := fun e => (hf i).mpr hi (congrFun e i)
  have hk := to_fault hf hw
  refine ⟨⟨f,nf,hk⟩, ?_⟩
  intro g ng hg
  obtain ⟨c,nc,e⟩ := proportional (q := q) (A := A) (V := V) (by rw [hr,hv]) hk nf hg ng
  have he : g = fun j => c * f j := (funext e).symm
  rw [he]
  constructor
  · intro j
    exact (show c * f j ≠ 0 ↔ f j ≠ 0 by simp [nc]).trans (hf j)
  · intro j
    rw [wave_scale]
    exact (show c * wave q f j ≠ 0 ↔ wave q f j ≠ 0 by simp [nc]).trans (hw j)

theorem live_solid (q : ℂ) (ha : A.card = 11) (hv : V.card = 11) :
    Live q A V ↔ Solid q A V ∧ Solid q V A := by
  constructor
  · rintro ⟨_, _, hr, h, w, hh, hw, eh, ew⟩
    exact ⟨solid_of_full hv hr hw ew, solid_of_full ha ((swap_rank q A V).trans hr) hh eh⟩
  · rintro ⟨r,l⟩
    obtain ⟨w,nw,fw⟩ := r.1
    obtain ⟨h,nh,fh⟩ := l.1
    obtain ⟨hw,ew⟩ := r.2 w nw fw
    obtain ⟨hh,eh⟩ := l.2 h nh fh
    exact ⟨ha,hv,solid_rank hv r,h,w,hh,hw,eh,ew⟩

theorem live_iff (hq : IsPrimitiveRoot q 22) (ha : A.card = 11) (hv : V.card = 11) :
    Live q A V ↔ (subFourier q A V).rank = 10 ∧ Safe q A V ∧ Safe q V A ∧
      Safe q Vᶜ Aᶜ ∧ Safe q Aᶜ Vᶜ := by
  rw [live_solid q ha hv, solid_iff hq ha hv, solid_iff hq hv ha, swap_rank q A V]
  constructor
  · rintro ⟨⟨hr,y,w⟩,_,x,z⟩
    exact ⟨hr,x,y,z,w⟩
  · rintro ⟨hr,x,y,z,w⟩
    exact ⟨⟨hr,y,w⟩,hr,x,z⟩

end Cyc22.LengthInterface.Boundary
end
