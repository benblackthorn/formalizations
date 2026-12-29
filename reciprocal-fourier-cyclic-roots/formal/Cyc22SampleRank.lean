module

public import Cyc22SignedBins
public import Cyc22ElevenRank

public section

/- Local certificate theorem for one original signed square.  The
   existential witnesses below must be supplied with all product cells.
   No determinant enumeration, lift oracle or rank assumption. -/
namespace Cyc22.Eleven

variable {K : Type} [Field K] {n r : ℕ}

/-- Certified factorization of the matrix through the specified intermediate size. -/
@[expose]
def Upper [DecidableEq K] (s : ℕ) (M : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ (U : Matrix (Fin n) (Fin s) K) (V : Matrix (Fin s) (Fin n) K),
    ∀ i j, productCell M U V i j = true

/-- Existence of a left inverse verified entry by entry. -/
@[expose]
def Live [DecidableEq K] (P : Matrix (Fin r) (Fin r) K) : Prop :=
  ∃ W : Matrix (Fin r) (Fin r) K, ∀ i j, productCell 1 W P i j = true

private theorem upper_rank [DecidableEq K] {M : Matrix (Fin n) (Fin n) K}
    (h : Upper r M) : M.rank ≤ r := by
  obtain ⟨U, V, ok⟩ := h
  exact checked_bound M U V ok

private theorem live_det [DecidableEq K] {P : Matrix (Fin r) (Fin r) K}
    (h : Live P) : P.det ≠ 0 := by
  obtain ⟨W, ok⟩ := h
  exact checked_inverse P W ok

variable {z : K} {x : D → ZMod 90971} {y : D → ZMod 91081}
  {u : ZMod 90971} {v : ZMod 91081}

private theorem sample_agrees {I : Type} [Fintype I] [DecidableEq I]
    (hz : geom z = 0) (hx : Good x u) (hy : Good y v) (A : Matrix I I Mark) :
    Agrees z x y (sample A z).det (fun k => (sample A (x k)).det)
      (fun k => (sample A (y k)).det) (bins A) :=
  ⟨expansion A hz, fun k => expansion A (hx.root k), fun k => expansion A (hy.root k)⟩

theorem sample_rank (hz : geom z = 0) (hi : Independent z)
    (hx : Good x u) (hy : Good y v) (A : Matrix (Fin n) (Fin n) Mark)
    (size : n ≤ 11) (ρ κ : Fin r → Fin n)
    (live : (∃ k, Live ((sample A (x k)).submatrix ρ κ)) ∨
            (∃ k, Live ((sample A (y k)).submatrix ρ κ)))
    (hp : r < n → ∀ k, Upper r (sample A (x k)))
    (hq : r < n → ∀ k, Upper r (sample A (y k))) :
    (sample A z).rank = r := by
  refine exact_rank hz hi hx hy (sample A z) (fun k => sample A (x k))
    (fun k => sample A (y k)) ρ κ ?_ ?_ ?_
    (fun hr k => upper_rank (hp hr k)) (fun hr k => upper_rank (hq hr k))
  · exact ⟨bins (A.submatrix ρ κ), sample_agrees hz hx hy (A.submatrix ρ κ)⟩
  · rcases live with ⟨k, h⟩ | ⟨k, h⟩
    · exact Or.inl ⟨k, live_det h⟩
    · exact Or.inr ⟨k, live_det h⟩
  · intro hr i j
    let B := A.submatrix (append ρ i) (append κ j)
    have count : Fintype.card (Fin r ⊕ Fin 1) ≤ 11 := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      omega
    exact ⟨bins B, small_bins B count, sample_agrees hz hx hy B⟩

end Cyc22.Eleven
