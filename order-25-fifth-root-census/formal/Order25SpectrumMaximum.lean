module

public import Order25SpectrumSeparate

public section

/- The same physical comparison transports each field. Outside Fourier, only the
   upper bound of the all-board off-Fourier theorem is used. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

open SixTables (member)
open Spectra (scope gaps spectral best rationalAt wins)

theorem read_six (A : EMatrix) (h : scope A) :
    (GapData.angular A 1).charpoly = fourier ↔ ∃ n : Fin 6, Compare A (member n) := by
  rw [← positive_angle]
  rcases h.2 with hr | hc
  · exact spectral_cover h.1 (Or.inl hr)
  · exact spectral_cover h.1 (Or.inr ((physical_column A).mpr hc))

theorem by_index (i : Fin 6) :
    signed phase (member i) ≤ 80 ∧ (signed phase (member i) = 80 ↔ wins i) := by
  obtain ⟨r,q⟩ := marked_ranks i
  unfold signed
  rw [r,q]
  exact (show ∀ i : Fin 6, ((96 : ℕ) : ℤ) - (rationalAt i : ℤ) ≤ 80 ∧
    (((96 : ℕ) : ℤ) - (rationalAt i : ℤ) = 80 ↔ wins i) by decide) i

theorem not_fourier {A : EMatrix} (h : scope A)
    (off : (GapData.angular A 1).charpoly ≠ fourier) : signed phase A ≤ 48 := by
  have bound := physical_maximum.1
  rw [positive_values] at bound
  exact bound.2 ⟨A,⟨h.1,h.2,off⟩,rfl⟩

theorem bounded (A : EMatrix) (h : scope A) : signed phase A ≤ 80 := by
  by_cases e : (GapData.angular A 1).charpoly = fourier
  · obtain ⟨i,m⟩ := (read_six A h).mp e
    rw [compare_signed m (physical_complete h.1)]
    exact (by_index i).1
  · exact (not_fourier h e).trans (by decide)

theorem maximum : IsGreatest gaps 80 := by
  refine ⟨⟨member 1,eligible_row 1,(by_index 1).2.mpr (Or.inl rfl)⟩,?_⟩
  rintro z ⟨A,h,rfl⟩
  exact bounded A h

theorem winners (A : EMatrix) (h : scope A) :
    signed phase A = 80 ↔ ∃ n : Fin 6, wins n ∧ Compare A (member n) := by
  constructor
  · intro top
    have spec : (GapData.angular A 1).charpoly = fourier := by
      by_contra off
      have low := not_fourier h off
      rw [top] at low
      exact (by decide : ¬((80:ℤ) ≤ 48)) low
    obtain ⟨i,m⟩ := (read_six A h).mp spec
    have eq := compare_signed m (physical_complete h.1)
    exact ⟨i,(by_index i).2.mp (eq.symm.trans top),m⟩
  · rintro ⟨i,w,m⟩
    exact (compare_signed m (physical_complete h.1)).trans ((by_index i).2.mpr w)

theorem best_row {i : Fin 6} (h : wins i) : best (member i) :=
  ⟨eligible_row i,(by_index i).2.mpr h⟩

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
end
