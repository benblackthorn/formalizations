module

public import Order25SpectrumFibres

public section

/- The representatives are actual slots from the same ordered table. Only the
   six small index implications use finite decisions. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

open SixTables (member)
open Spectra (spectral best wins merge)

/-- Select the four gap-80 rows of the six-row spectrum table. -/
def four (i : Fin 4) : Fin 6 := i.succ.castSucc
/-- Select one gap-80 representative per class after adjoining transpose. -/
def three (i : Fin 3) : Fin 6 := four i.castSucc
/-- Omit the second single-cubic row, which transpose identifies with the first. -/
def five (i : Fin 5) : Fin 6 := if i=4 then 5 else i.castSucc

theorem six_classes : Spectra.count spectral Compare = 6 := by
  apply count_by spectral Compare compare_reverse compare_join member (fun i => (indexed i).1)
  · intro A h
    exact (read_six A h.1).mp h.2
  · exact fun i j => (ordinary_index i j).mp

theorem four_classes : Spectra.count best Compare = 4 := by
  have v : ∀ i : Fin 4, wins (four i) := by decide
  apply count_by best Compare compare_reverse compare_join
    (fun i => member (four i)) (fun i => best_row (v i))
  · intro A h
    obtain ⟨n,w,m⟩ := (winners A h.1).mp h.2
    obtain ⟨i,e⟩ := (show ∀ n : Fin 6, wins n → ∃ i, n=four i by decide) n w
    rw [e] at m
    exact ⟨i,m⟩
  · intro i j e
    exact (show ∀ i j : Fin 4, four i=four j → i=j by decide)
      i j ((ordinary_index _ _).mp e)

theorem five_classes : Spectra.count spectral Spectra.join = 5 := by
  apply count_by spectral Spectra.join wide_reverse wide_join
    (fun i => member (five i)) (fun i => (indexed _).1)
  · intro A h
    obtain ⟨n,m⟩ := (read_six A h.1).mp h.2
    obtain ⟨i,e⟩ := (show ∀ n : Fin 6, ∃ i, merge n (five i) by decide) n
    exact ⟨i,wide_join (A:=A) (B:=member n) (C:=member (five i))
      (Or.inl m) ((wide_index _ _).mpr e)⟩
  · intro i j e
    exact (show ∀ i j : Fin 5, merge (five i) (five j) → i=j by decide)
      i j ((wide_index _ _).mp e)

theorem three_classes : Spectra.count best Spectra.join = 3 := by
  have v : ∀ i : Fin 3, wins (three i) := by decide
  apply count_by best Spectra.join wide_reverse wide_join
    (fun i => member (three i)) (fun i => best_row (v i))
  · intro A h
    obtain ⟨n,w,m⟩ := (winners A h.1).mp h.2
    obtain ⟨i,e⟩ := (show ∀ n : Fin 6, wins n → ∃ i, merge n (three i) by decide) n w
    exact ⟨i,wide_join (A:=A) (B:=member n) (C:=member (three i))
      (Or.inl m) ((wide_index _ _).mpr e)⟩
  · intro i j e
    exact (show ∀ i j : Fin 3, merge (three i) (three j) → i=j by decide)
      i j ((wide_index _ _).mp e)

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
end
