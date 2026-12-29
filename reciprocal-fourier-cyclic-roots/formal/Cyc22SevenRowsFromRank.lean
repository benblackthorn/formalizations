module

public import Cyc22SevenColumns
public import Cyc22CapPhysical

/-!
# Lift the actual prime channels back to all the physical columns
-/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming parity_cases → bit_cases

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- An extracted seven-plus-one relation. Its rows are the original CRT labels. -/
structure Rows (q : C22ProjectiveRoot) (U V : Shore) where
  /-- Seven row residues on the majority side. -/
  M : Finset F
  card : M.card = 7
  /-- Parity shared by the seven majority row sites. -/
  α : Fin 2
  /-- Single row site of the opposite parity. -/
  j : Fin 22
  opposite : α.val + (c22ActualSiteParity j).val = 1
  inside : ∀ x ∈ M, c22ActualSiteAtCRT α x ∈ U
  single : j ∈ U
  /-- Signal giving coefficients on the seven majority rows. -/
  A : Signal
  /-- Complex coefficient of the isolated opposite row. -/
  B : ℂ
  nontrivial : B ≠ 0 ∨ ∃ x ∈ M, A x ≠ 0
  zero : ∀ c ∈ V, entrySum q M (c22ActualSiteAtCRT α) j A B c = 0

private theorem on_support (q : C22ProjectiveRoot) (M : Finset F)
    (P : Signal) (hP : Within M P) (v : F) :
    layerPrice q P v = ∑ x ∈ M, P x * capWave q (x*v) := by
  calc
    _ = ∑ x ∈ M, P x * capWave q (v*x) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      have h : P x = 0 := by by_contra hn; exact hx (hP x hn)
      rw [h, zero_mul]
    _ = _ := Finset.sum_congr rfl (fun x _ => by rw [mul_comm v x])

private theorem unroll (q : C22ProjectiveRoot) (M : Finset F)
    (P Q : Signal) (hP : Within M P) (y : F) (hQ : Within {y} Q)
    (α β : Fin 2) (c : Fin 22) :
    entrySum q M (c22ActualSiteAtCRT α) (c22ActualSiteAtCRT β y) P (Q y) c =
      (-1 : ℂ)^(α.val*(c22ActualSiteParity c).val) * layerPrice q P (c22ActualSiteResidue c)
      + (-1 : ℂ)^(β.val*(c22ActualSiteParity c).val) *
        layerPrice q Q (c22ActualSiteResidue c) := by
  rw [entrySum, on_support q M P hP, on_support q _ Q hQ, Finset.sum_singleton,
    Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro x _
    rw [original_entry, c22ActualSiteAtCRT_parity, c22ActualSiteAtCRT_residue]
    ring
  · rw [original_entry, c22ActualSiteAtCRT_parity, c22ActualSiteAtCRT_residue]
    ring

private theorem oriented_rows (q : C22ProjectiveRoot) (U V : Shore) (α β : Fin 2)
    (hop : α.val + β.val = 1) (hm : (keys U α).card = 7) (hn : (keys U β).card = 1)
    (P Q : Signal) (hP : Within (keys U α) P) (hQ : Within (keys U β) Q)
    (even : Zeros (keys V 0) (ft q (P+Q))) (odd : Zeros (keys V 1) (ft q (P-Q)))
    (hnt : ¬ (P = 0 ∧ Q = 0)) : Nonempty (Rows q U V) := by
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hn
  have hi : c22ActualSiteAtCRT β y ∈ U := mem_keys.mp (by rw [hy]; simp)
  rw [hy] at hQ
  refine ⟨⟨keys U α, hm, α, c22ActualSiteAtCRT β y, ?_, fun _ hx => mem_keys.mp hx,
    hi, P, Q y, ?_, ?_⟩⟩
  · rw [c22ActualSiteAtCRT_parity]
    exact hop
  · by_cases hs : Q y = 0
    · right
      by_contra he
      apply hnt
      constructor
      · funext x
        change P x = 0
        by_contra hx
        exact he ⟨x, hP x hx, hx⟩
      · funext x
        change Q x = 0
        by_contra hx
        exact hx ((congrArg Q (Finset.mem_singleton.mp (hQ x hx))).trans hs)
    · exact .inl hs
  intro c hc
  have hk : c22ActualSiteResidue c ∈ keys V (c22ActualSiteParity c) := by
    rw [mem_keys, site_key]
    exact hc
  rw [unroll q _ P Q hP y hQ]
  rcases bit_cases (c22ActualSiteParity c) with ht | ht
  · rw [ht] at hk ⊢
    have e := even _ hk
    rw [layer_add] at e
    simpa only [Fin.val_zero, Nat.mul_zero, pow_zero, one_mul] using e
  · rw [ht] at hk ⊢
    have e := odd _ hk
    rw [layer_sub, sub_eq_zero] at e
    rw [e]
    have ho : (α = 0 ∧ β = 1) ∨ (α = 1 ∧ β = 0) := by omega
    rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

/-- Read the nonzero physical relation directly from rank deficiency. -/
theorem rows_exist (q : C22ProjectiveRoot) (U V : Shore) (hU : U.card = 8)
    (hu : majority U = 7) (hr : (c22OrderedFourierMinor q U V).rank < U.card) :
    Nonempty (Rows q U V) := by
  obtain ⟨P, Q, h⟩ := physical_channels hr
  have hs := key_total U
  have he := (key_majority U).trans hu
  rcases le_total (keys U 1).card (keys U 0).card with le | le
  · rw [max_eq_left le] at he
    exact oriented_rows q U V 0 1 rfl he (by omega) P Q h.left h.right
      h.plus h.minus h.nontrivial
  · rw [max_eq_right le] at he
    refine oriented_rows q U V 1 0 rfl he (by omega) Q P h.right h.left ?_ ?_ ?_
    · rw [add_comm Q P]
      exact h.plus
    · intro v hv
      have eq := h.minus v hv
      rw [layer_sub, sub_eq_zero] at eq ⊢
      exact eq.symm
    · exact fun h' => h.nontrivial ⟨h'.2, h'.1⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end
