module

public import Cyc22EraseSupportPair
public import Cyc22L198MaskLine
public import Cyc22EraseChartCut

public section

open Cyc22.LengthInterface.Boundary renaming freq_mem → in_freqZeros

noncomputable section
namespace RF.CyclicRootRoles.At22.Literal
open scoped BigOperators Classical
open Cyc22.LengthInterface hiding Label
open Cyc22.LengthInterface.Erasure.Moving (fwd wave_read wave_inverse reflected)
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
open CompareAtlas (primitive)

private theorem sum_pivot {P Q : Label → ℂ} {e : Label}
    (h : (∑ f : Label, P f * Q f) = 0)
    (off : ∀ f, f ≠ e → P f * Q f = 0) :
    P e * Q e = 0 := by
  have one : (∑ f : Label, P f * Q f) = P e * Q e :=
    Finset.sum_eq_single e (fun f _ ne => off f ne) (by simp)
  exact one.symm.trans h

/-- From the exact zero vector and exact relation vector, both laws are
    pointwise consequences of the same original bilinear pairing. -/
theorem laws_from_exact_pair {q : ℂ} {I J : Finset G} {x u : G → ℂ}
    (bal : I.card = J.card)
    (px : ∀ i, primal q x (.inl i) = 0 ↔ i ∈ I)
    (py : ∀ j, primal q x (.inr j) = 0 ↔ j ∈ J)
    (ux : ∀ i, opposite q u (.inl i) ≠ 0 ↔ i ∈ I)
    (uy : ∀ j, opposite q u (.inr j) ≠ 0 ↔ j ∈ J) :
    Law (primal q) x ∧ Law (opposite q) u := by
  have tx : timeZeros (primal q x) = I := by
    ext i
    simpa only [timeZeros,Finset.mem_filter,Finset.mem_univ,true_and] using px i
  have fy : frequencyZeros (primal q x) = J := by
    ext j
    simpa only [frequencyZeros,Finset.mem_filter,Finset.mem_univ,true_and] using py j
  have tu : timeZeros (opposite q u) = Iᶜ := by
    ext i
    simp only [timeZeros,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_compl]
    simpa only [not_not] using not_congr (ux i)
  have fu : frequencyZeros (opposite q u) = Jᶜ := by
    ext j
    simp only [frequencyZeros,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_compl]
    simpa only [not_not] using not_congr (uy j)
  have opp : ∀ e, primal q x e = 0 ↔ opposite q u e ≠ 0 := by
    intro e
    cases e with
    | inl i => exact (px i).trans (ux i).symm
    | inr j => exact (py j).trans (uy j).symm
  constructor
  · refine ⟨by rw [tx,fy]; exact bal, ?_⟩
    intro e he v test
    have totalZero : (∑ f : Label, primal q v f * opposite q u f) = 0 := by
      rw [Fintype.sum_sum_type]
      exact pair_zero q v u
    have one := sum_pivot (e := e) totalZero (fun f ne => by
      by_cases z : primal q x f = 0
      · rw [test f z ne, zero_mul]
      · have h0 : opposite q u f = 0 := by
          by_contra no
          exact z ((opp f).mpr no)
        rw [h0,mul_zero])
    exact (mul_eq_zero.mp one).resolve_right ((opp e).mp he)
  · refine ⟨by rw [tu,fu,Finset.card_compl,Finset.card_compl,bal], ?_⟩
    intro e he v test
    have totalZero : (∑ f : Label, primal q x f * opposite q v f) = 0 := by
      rw [Fintype.sum_sum_type]
      exact pair_zero q x v
    have one := sum_pivot (e := e) totalZero (fun f ne => by
      by_cases z : opposite q u f = 0
      · rw [test f z ne,mul_zero]
      · rw [(opp f).mpr z,zero_mul])
    have nz : primal q x e ≠ 0 := fun z => ((opp e).mp z) he
    exact (mul_eq_zero.mp one).resolve_left nz

theorem live_from_exact_pair {I J : Finset G} {x u : G → ℂ}
    (bal : I.card = J.card) (nx : x ≠ 0) (nu : u ≠ 0)
    (px : ∀ i, primal zeta x (.inl i) = 0 ↔ i ∈ I)
    (py : ∀ j, primal zeta x (.inr j) = 0 ↔ j ∈ J)
    (ux : ∀ i, opposite zeta u (.inl i) ≠ 0 ↔ i ∈ I)
    (uy : ∀ j, opposite zeta u (.inr j) ≠ 0 ↔ j ∈ J) :
    Live zeta I (freqZeros J) := by
  obtain ⟨lx,lu⟩ := laws_from_exact_pair bal px py ux uy
  have xs : ExactSupport x Iᶜ := by
    intro i
    simpa only [primal,Finset.mem_compl] using not_congr (px i)
  have xf : ExactSupport (wave zeta x) Jᶜ := by
    intro j
    simpa only [primal,wave_read,Finset.mem_compl] using not_congr (py j)
  have us : ExactSupport u J := uy
  have uf : ExactSupport (wave zeta u) (Iᶜ)ᶜ := by
    intro i
    simpa only [opposite,transposed,wave_read,neg_ne_zero,compl_compl] using ux i
  have bigX : 11 ≤ Iᶜ.card :=
    Nat.le_of_not_gt (fun small => Split.exclude_sparse (A := J) primitive nx lx small xs xf)
  have bigU : 11 ≤ J.card :=
    Nat.le_of_not_gt (fun small =>
      Split.exclude_sparse (A := Iᶜ) primitive nu
        (turn lu) small us uf)
  rw [Finset.card_compl,ZMod.card] at bigX
  have ci : I.card = 11 := by omega
  have cj : J.card = 11 := bal.symm.trans ci
  have cv : (freqZeros J).card = 11 := by
    have size := reflected_size J
    omega
  have fy : frequencyZeros (primal zeta x) = J := by
    ext j
    simpa only [frequencyZeros,Finset.mem_filter,Finset.mem_univ,true_and] using py j
  have sw : ExactSupport (reflected zeta x) (freqZeros J) := by
    rw [← fy]
    exact fun i => (full zeta x i).symm
  have tw : ExactSupport (wave zeta (reflected zeta x)) Iᶜ := by
    rw [← wave_read, wave_inverse primitive]
    exact xs
  let h : G → ℂ := fun i => opposite zeta u (.inl i)
  have sh : ExactSupport h I := ux
  have th : ExactSupport (wave zeta h) (freqZeros J)ᶜ := by
    intro j
    have negWave :
        fwd zeta (fun i => -fwd zeta u i) j = -(fwd zeta (fwd zeta u) j) := by
      simp only [fwd,mul_neg,Finset.sum_neg_distrib]
    have he : h = fun i => -fwd zeta u i := by
      funext i
      simp only [h,opposite,transposed]
    rw [← wave_read,he,negWave,neg_ne_zero,ne_eq,
      not_congr (twice primitive u j),Finset.mem_compl,in_freqZeros,not_not]
    exact uy (-j)
  exact ⟨ci,cv,Split.exact_ten primitive ci cv sw tw,h,reflected zeta x,sh,sw,th,tw⟩

end RF.CyclicRootRoles.At22.Literal
end
