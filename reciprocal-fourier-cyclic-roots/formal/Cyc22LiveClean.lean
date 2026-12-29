module

public import Cyc22LiveOpposite
public import Mathlib.Data.Finset.Erase
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

public section

/- One exact erasure family at a time. Safe q U V tests rows of U. -/
noncomputable section
namespace Cyc22.LengthInterface.Boundary

/-- Every nonzero null signal has full support on the prescribed column set. -/
@[expose] def Clean (q : ℂ) (A V : Finset G) : Prop :=
  ∀ f, f ≠ 0 → Fault q A V f → ExactSupport f V

/-- Exact signal and Fourier supports for every nonzero null signal. -/
@[expose] def Whole (q : ℂ) (A V : Finset G) : Prop :=
  ∀ f, f ≠ 0 → Fault q A V f →
    ExactSupport f V ∧ ExactSupport (wave q f) Aᶜ

/-- Existence of a nonzero null signal with exact supports for all such signals. -/
@[expose] def Solid (q : ℂ) (A V : Finset G) : Prop :=
  (∃ f, f ≠ 0 ∧ Fault q A V f) ∧ Whole q A V

/-- Rank at least ten after each single row deletion. -/
@[expose] def Safe (q : ℂ) (A V : Finset G) : Prop :=
  ∀ i ∈ A, 10 ≤ (subFourier q (A.erase i) V).rank

variable {q : ℂ} {A V : Finset G} {f : G → ℂ}

theorem half_compl (ha : A.card = 11) : (Aᶜ).card = 11 := by
  rw [Finset.card_compl, ha, ZMod.card]

theorem clean_iff (q : ℂ) (A : Finset G) (hv : V.card = 11) :
    Clean q A V ↔ Safe q V A := by
  constructor
  · intro h j hj
    rw [swap_rank q A (V.erase j)]
    by_contra hb
    have hr : (subFourier q A (V.erase j)).rank < (V.erase j).card := by
      rw [Finset.card_erase_of_mem hj, hv]
      exact lt_of_not_ge hb
    obtain ⟨f,nf,hf⟩ := (deficient q A (V.erase j)).mp hr
    have hs : On V f := fun k hk => hf.1 k (fun e => hk (Finset.erase_subset j V e))
    exact ((h f nf ⟨hs,hf.2⟩ j).mpr hj) (hf.1 j (by simp))
  · intro h f nf hf j
    constructor
    · intro ne
      by_contra hn
      exact ne (hf.1 j hn)
    · intro hj he
      have hs : On (V.erase j) f := by
        intro k hk
        by_cases e : k = j
        · rw [e, he]
        exact hf.1 k (fun m => hk (Finset.mem_erase.mpr ⟨e,m⟩))
      have hr := (deficient q A (V.erase j)).mpr ⟨f,nf,hs,hf.2⟩
      rw [Finset.card_erase_of_mem hj, hv] at hr
      have ht := h j hj
      rw [swap_rank q A (V.erase j)] at ht
      exact (not_lt_of_ge ht) hr

theorem lower (hv : V.card = 11) (s : Safe q V A) :
    10 ≤ (subFourier q A V).rank := by
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < V.card by rw [hv]; decide)
  have hm : (subFourier q (V.erase j) A).rank ≤ (subFourier q V A).rank :=
    Matrix.rank_submatrix_le (subFourier q V A)
      (fun i : ↥(V.erase j) => ⟨i.val, Finset.erase_subset j V i.property⟩)
      (id : ↥A → ↥A)
  rw [swap_rank q A V] at hm
  exact (s j hj).trans hm

theorem whole_iff (hq : IsPrimitiveRoot q 22) (A V : Finset G) :
    Whole q A V ↔ Clean q A V ∧ Clean q Vᶜ Aᶜ := by
  constructor
  · intro h
    refine ⟨fun f nf hf => (h f nf hf).1, ?_⟩
    intro g ng hg
    have hm : g ∈ {g | Fault q Vᶜ Aᶜ g} := hg
    rw [← opposite_image hq A V] at hm
    obtain ⟨f,hf,rfl⟩ := hm
    have nf : f ≠ 0 := by
      intro e
      apply ng
      rw [e]
      funext i
      simp [N, wave]
    intro i
    exact (conj_ne _).trans ((h f nf hf).2 i)
  · rintro ⟨h1,h2⟩ f nf hf
    refine ⟨h1 f nf hf, ?_⟩
    intro i
    exact (conj_ne _).symm.trans (h2 _ (N_ne hq nf) (opposite hq hf) i)

theorem solid_rank (hv : V.card = 11) (s : Solid q A V) :
    (subFourier q A V).rank = 10 := by
  have hl := lower hv ((clean_iff q A hv).mp (fun f nf hf => (s.2 f nf hf).1))
  have hu := (deficient q A V).mpr s.1
  rw [hv] at hu
  exact le_antisymm (Nat.le_of_lt_succ hu) hl

theorem solid_iff (hq : IsPrimitiveRoot q 22) (ha : A.card = 11) (hv : V.card = 11) :
    Solid q A V ↔ (subFourier q A V).rank = 10 ∧ Safe q V A ∧ Safe q Aᶜ Vᶜ := by
  have hw : Whole q A V ↔ Safe q V A ∧ Safe q Aᶜ Vᶜ := by
    rw [whole_iff hq, clean_iff q A hv, clean_iff q Vᶜ (half_compl ha)]
  constructor
  · intro s
    exact ⟨solid_rank hv s, hw.mp s.2⟩
  · rintro ⟨hr,hs⟩
    exact ⟨(deficient q A V).mp (by rw [hr,hv]; decide), hw.mpr hs⟩

end Cyc22.LengthInterface.Boundary
end
