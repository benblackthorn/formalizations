module

public import PECodecSalt
public import PERationals

public section
noncomputable section

/-! # The optimal split for one observed bit -/

section

open Classical

namespace PolylogExtractors

namespace Poisson

open Real

private theorem first_arc {x : ℝ} (hl : 0 < x) (hr : x < 1) :
    marginal x = (1-x) * exp (-x) ∧ loss x = x * exp (-x) := by
  have ha : ↑(0:ℕ) ≤ x := by simpa using hl.le
  have hb : x < ↑(0:ℕ) + 1 := by simpa using hr
  rw [marginal_piece ha hb, piece ha hb.le]
  simp [slope, pois]

private theorem second {x : ℝ} (hl : 1 < x) (hr : x < 2) :
    marginal x = (2-x) * (exp (-x) * x) ∧ loss x = x * (exp (-x) * x) := by
  have ha : ↑(1:ℕ) ≤ x := by simpa using hl.le
  have hb : x < ↑(1:ℕ) + 1 := by norm_num; exact hr
  rw [marginal_piece ha hb, piece ha hb.le]
  norm_num [slope, pois]

private theorem sign_left : marginal 1.3893831 < marginal 0.6106169 := by
  rw [(first_arc (x := 0.6106169) (by norm_num) (by norm_num)).1,
    (second (x := 1.3893831) (by norm_num) (by norm_num)).1]
  linarith [small_left.1, large_left.2]

private theorem sign_right : marginal 0.6106170 < marginal 1.3893830 := by
  rw [(first_arc (x := 0.6106170) (by norm_num) (by norm_num)).1,
    (second (x := 1.3893830) (by norm_num) (by norm_num)).1]
  linarith [small_right.2, large_right.1]

private theorem gap_falls {x y : ℝ} (hx : 0 < x) (hy : y < 1) (h : x ≤ y) :
    marginal y - marginal (2-y) ≤ marginal x - marginal (2-x) := by
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  have h1 := marginal_falls (j := 0) (x := x) (y := y) (by simpa) (by simpa) hlt
  have h2 := marginal_falls (j := 1) (x := 2-y) (y := 2-x)
    (by norm_num; linarith) (by norm_num; linarith) (by linarith)
  linarith

private theorem value_bracket {x y : ℝ} (hl : 0.6106169 < x) (hr : x < 0.6106170)
    (he : x+y = 2) :
    40634/100000 < (loss x + loss y)/2 ∧
      (loss x + loss y)/2 < 40635/100000 := by
  have h1 := (ordered (show 0 ≤ (0.6106169:ℝ) by norm_num) hl.le).1
  have h2 := (ordered (show (0:ℝ) ≤ 1.3893830 by norm_num) (show 1.3893830 ≤ y by linarith)).1
  have h3 := (ordered (show 0 ≤ x by linarith) hr.le).1
  have h4 := (ordered (show 0 ≤ y by linarith) (show y ≤ 1.3893831 by linarith)).1
  rw [(first_arc (x := 0.6106169) (by norm_num) (by norm_num)).2] at h1
  rw [(second (x := 1.3893830) (by norm_num) (by norm_num)).2] at h2
  rw [(first_arc (x := 0.6106170) (by norm_num) (by norm_num)).2] at h3
  rw [(second (x := 1.3893831) (by norm_num) (by norm_num)).2] at h4
  constructor
  · linarith [small_left.1,large_right.1]
  linarith [small_right.2,large_left.2]

private theorem single : psi 1 1 = 1 / exp 1 := by
  obtain ⟨z,hz⟩ := exists_optimum (J := 1) (by decide) (show (0:ℝ) < 1 by norm_num)
  have he : z 0 = 1 := by simpa using hz.1.2
  rw [← hz.2]
  simp [objective, he, loss_one]

private theorem both {z : Fin 2 → ℝ} (hz : Optimum 1 z) :
    let x := min (z 0) (z 1)
    0.6106169 < x ∧ x < 0.6106170 ∧
      40634/100000 < psi 2 1 ∧ psi 2 1 < 40635/100000 := by
  let x := min (z 0) (z 1)
  let y := max (z 0) (z 1)
  have h := (optimum_iff (by decide) one_pos).mp hz
  have ha : 0 < x := lt_min (positive_alloc h le_rfl one_pos _) (positive_alloc h le_rfl one_pos _)
  have he : x+y = 2 := by
    rw [show x+y = z 0 + z 1 from min_add_max _ _]
    simpa [Fin.sum_univ_two] using hz.1.2
  have hne : x ≠ 1 := by
    unfold x
    rcases min_choice (z 0) (z 1) with hmin | hmin
    · simpa only [hmin] using (show z 0 ≠ 1 by simpa using not_integer h le_rfl 0 0)
    simpa only [hmin] using (show z 1 ≠ 1 by simpa using not_integer h le_rfl 1 0)
  have hb : x < 1 := lt_of_le_of_ne (by linarith [show x ≤ y from min_le_max]) hne
  have hp : marginal x = marginal y ∧ (loss x + loss y)/2 = psi 2 1 := by
    have hs := stationary h le_rfl one_pos 0 1
    have ho := hz.2
    norm_num [objective, Fin.sum_univ_two] at ho
    dsimp only [x,y]
    rcases le_total (z 0) (z 1) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
      exact ⟨hs,ho⟩
    rw [min_eq_right hle, max_eq_left hle, add_comm]
    exact ⟨hs.symm,ho⟩
  have hd : marginal x - marginal (2-x) = 0 := by
    rw [show 2-x = y by linarith, hp.1, sub_self]
  have hl : 0.6106169 < x := by
    by_contra! hh
    have hc := gap_falls ha (by norm_num) hh
    norm_num at hc
    linarith [sign_left]
  have hr : x < 0.6106170 := by
    by_contra! hh
    have hc := gap_falls (by norm_num) hb hh
    norm_num at hc
    linarith [sign_right]
  exact ⟨hl, hr, hp.2 ▸ value_bracket hl hr he⟩

end Poisson

open Poisson

/-- At one observation bit the worst allocation is unequal, with the
    precise brackets of Sections 1 and 7. -/
theorem Proofs.split : OneBit := by
  obtain ⟨v,hv⟩ := exists_optimum (J := 2) (by decide) (show (0:ℝ) < 1 by norm_num)
  refine ⟨Poisson.single, (both hv).2.2.1, (both hv).2.2.2, ?_⟩
  intro z hz
  obtain ⟨hl,hr,_⟩ := both hz
  dsimp only
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end PolylogExtractors

end

/-! ## A family on the extra-bit side of the rounding test -/

section

open Classical Finset
namespace PolylogExtractors.Coordinates

theorem sample_m (j u w : ℕ) : (sample j u w).m = j := by
  unfold ListCase.m ListCase.effective
  simp only [sample]
  omega

theorem sample_second (j u w : ℕ) : (sample j u w).second := by
  have h : (sample j u w).slack = 0 := by
    rw [ListCase.slack,sample_m]
    simp only [ListCase.effective,sample]
    omega
  rw [ListCase.second,ListCase.ratio,h]
  norm_num [ListCase.increment,ListCase.preferred,ListCase.eps,sample]

private theorem growth {s : ℕ} (h : 10 ≤ s) : 2*s^2 ≤ 2^s := by
  induction s, h using Nat.le_induction with
  | base => decide
  | succ s j ih =>
    rw [pow_succ (2:ℕ) s]
    have a : 10*s ≤ s*s := Nat.mul_le_mul_right _ j
    nlinarith only [j,ih,a]

theorem sample_price {s u w : ℕ} (h : u+w+32 ≤ s) :
    Expanded.charge (sample (2^s) u w) ≤ 200*s := by
  have a : 2*(sample (2^s) u w).n ≤ 2^(s+6) := by
    rw [pow_add]
    simp only [sample]
    have := Nat.lt_two_pow_self (n := s)
    omega
  have g := Nat.clog_le_of_le_pow a
  have j : Nat.clog 2 (2*(4+1)) ≤ 4 :=
    Nat.clog_le_of_le_pow (by decide : 2*(4+1) ≤ 2^4)
  have i := Nat.mul_le_mul_left ((4+1)^2) j
  have y := Nat.mul_le_mul_right (scale (sample (2^s) u w).n+1+u) i
  unfold Expanded.charge
  change (4+1)^2 * Nat.clog 2 (2*(4+1)) * (scale (sample (2^s) u w).n+1+u) +
    (4+1)*w ≤ 200*s
  refine (Nat.add_le_add_right y _).trans ?_
  unfold scale
  omega

theorem sample_valid {s u w B : ℕ} (h : 100*B+u+w+32 ≤ s) :
    Expanded.valid B (sample (2^s) u w) := by
  refine ⟨by simp [sample]; omega,le_rfl,le_rfl,by change 1 ≤ 4; decide,?_⟩
  have f := Nat.mul_le_mul_left B (sample_price (s:=s) (u:=u) (w:=w) (by omega))
  have j := Nat.mul_le_mul_right s (by omega : 100*B ≤ s)
  have i := growth (by omega : 10 ≤ s)
  refine f.trans ?_
  change B * (200*s) ≤ 5*2^s+4+u
  nlinarith only [i,j,Nat.zero_le u]

end PolylogExtractors.Coordinates

end

/-! ## An infinite sharp family with a necessary missing part of the alphabet -/

section

open Classical Finset
namespace PolylogExtractors.Coordinates

open Dense.Binary

/-- For any observation width and budget, a surjective map attains the base
length and every map attaining the longer length must miss a letter. -/
theorem examples {γ : ℝ} {D : ℕ} (h : 0 < γ) (g : γ < 1/2) (hd : 1 ≤ D) :
    ∃ V : ℕ → View, (∀ n, n ≤ (V n).len) ∧
      ∀ B N u w : ℕ, ∃ j : ℕ, N ≤ j ∧
        let v := sample j u w
        v.m = j ∧ Expanded.valid B v ∧ v.second ∧ (V v.n).len ≤ 2*v.n ∧
        (∃ F : Word v.n × Word v.n → Word v.m, robust γ V D v F ∧ v.onto .sum F) ∧
        (∃ F : Word v.n × Word v.n → Word (v.m+1), robust γ V D v F ∧ ¬v.onto .sum F) ∧
        ∀ (U : ℕ → View) l (F : Word v.n × Word v.n → Word l),
          robust γ U D v F → l ≤ v.m+1 ∧ (v.onto .sum F → l ≤ v.m) := by
  obtain ⟨⟨A,C,V,_,_,⟨lo,_⟩,hi,⟨F,f,_⟩,⟨G,a,_⟩⟩,⟨R,_,c⟩⟩ := dense_lists h g hd
  refine ⟨V,lo,?_⟩
  intro B N u w
  let s := 100*(A+B+R)+u+w+32+N
  let v := sample (2^s) u w
  have i : Expanded.valid A v := sample_valid (by unfold s; omega)
  have k : Expanded.valid R v := sample_valid (by unfold s; omega)
  have j := sample_second (2^s) u w
  have m := f ⟨v,i⟩
  have l := a ⟨v,i,j⟩
  refine ⟨2^s,(show N ≤ s by unfold s; omega).trans Nat.lt_two_pow_self.le,
    sample_m _ _ _,sample_valid (by unfold s; omega),j,hi v i,
    ⟨_,m.1,m.2.1⟩,⟨_,l.1,?_⟩,?_⟩
  · intro e
    exact Nat.not_succ_le_self v.m ((c v k V _ _ l.1).2.1 (.inr (.inr e)))
  intro U z Y t
  have e := c v k U z Y t
  exact ⟨e.1,fun o => e.2.1 (.inr (.inr o))⟩

end PolylogExtractors.Coordinates

end

/-! ## The signed bound for weights of magnitude two -/

section

open Classical Finset

namespace PolylogExtractors.Expanded.Experiment
open JointChanges.Plan
variable {q : Experiment}

theorem Good.mean_weight (h : q.Good) (Q : q.Row → q.Ω → ℝ)
    (b : ∀ r s, |Q r s| ≤ 2) :
    |avg (fun z : q.Trial => Q z.1 z.2.1 * Real.sqrt (q.mean z.1) * q.U z)| ≤ q.p.δ^10 := by
  have hb (r s) : |Q r s/2| ≤ 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [b r s]
  have hg := h.strong_first (fun r s => Q r s/2) hb
  have he (z : q.Trial) : Q z.1 z.2.1 / 2 * Real.sqrt (q.mean z.1) * q.U z =
      (1/2)*(Q z.1 z.2.1 * Real.sqrt (q.mean z.1) * q.U z) := by ring
  simp only [he,Avg.cmul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at hg
  rw [pow_succ] at hg
  have sd : q.p.δ ≤ 1/2 := by linarith only [h.scale.smaller]
  linarith only [hg,mul_le_mul_of_nonneg_left sd (pow_nonneg q.p.precision.le 10)]

end PolylogExtractors.Expanded.Experiment

end
