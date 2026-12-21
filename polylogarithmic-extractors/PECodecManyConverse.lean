module

public import PECopySymbolPrefix

public section
noncomputable section

/-! # The batch upper bound from the fixed bins -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Limit
variable {n m k ℓ t a b : ℕ} {ε : ℝ} {μ : Word k → WordPair n → ℝ}

theorem Labels.refined (h : Labels μ a b (1/2^m)) (hμ : ∀ z, Source (μ z) 0)
    (D : Decoder n k) (ok : ∀ z s, 0 < μ z s → D s = some z)
    (hk : 1 ≤ k) (hl : 1 ≤ a) (ha : a ≤ b) (hb : b ≤ a+k)
    (he : 1/(2:ℝ)^m ≤ 1/4) :
    k+a+b+2*m ≤ 2*n+8 := by
  have r := h.room hμ D ok he hk ha hb
  by_cases e : m < 5
  · omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  exact paired_cost hμ D ok hk (not_lt.mp e) (by omega) (by omega) (h.event hμ)

end Limit

namespace Limit
variable {p : Params} {d : Bool} {t : ℕ} {μ : Word p.m → WordPair p.n → ℝ}
    {D : Decoder p.n p.m}

theorem Safe.refined (v : Safe p false t μ D) :
    (t+1)*(p.m-1)+2*p.ℓ+2*p.b ≤ 2*p.n+8 := by
  let r := t/2
  let u := t-r
  have e : r+u = t := by unfold u r; omega
  have s : Safe p false (r+u) μ D := e.symm ▸ v
  obtain ⟨A⟩ := v.alphabet
  have hk : 1 ≤ p.m-1 := by have := v.message; omega
  have rl : 1 ≤ r := by have := v.steps; unfold r; omega
  have hl : 1 ≤ r*(p.m-1) := Nat.mul_pos rl hk
  have x : r*(p.m-1) ≤ u*(p.m-1) :=
    Nat.mul_le_mul_right _ (by unfold u r; omega)
  have y : u*(p.m-1) ≤ r*(p.m-1)+(p.m-1) := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by unfold u r; omega)
  have h := (s.batch A r u).refined (fun z => v.source (A.target z))
    A.restrictD (A.restrict_ok v) hk (by omega) (by omega) (by omega) v.quarter
  have q : (t+1)*(p.m-1) = r*(p.m-1)+u*(p.m-1)+(p.m-1) := by
    rw [← Nat.add_mul,e,Nat.add_mul t 1,one_mul]
  omega

end Limit

theorem batchRefined (p : Params) (t : ℕ) (m : 2 ≤ p.m) (b : 2 ≤ p.b) (h : 2 ≤ t)
    (μ : Word p.m → WordPair p.n → ℝ) (D : Decoder p.n p.m)
    (s : ∀ z, Source (μ z) 0) (ok : ∀ z u, 0 < μ z u → D u = some z)
    (c : PrivateList p false t μ D) :
    (t+1)*(p.m-1)+2*p.ℓ+2*p.b ≤ 2*p.n+8 := Limit.Safe.refined ⟨m,b,h,s,ok,c⟩

end PolylogExtractors.SplitState

end

/-! ## Two unrestricted converses for the ordered reports -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
/-- A marker can test the first share, which carries at most n bits. -/
theorem marker_bound : MarkerBound := by
  rintro ⟨n,m,ℓ,b⟩ t d hb ht μ D src ok priv
  change m ≤ n
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · by_contra! hm
    obtain ⟨z,hz⟩ := other hm 0
    obtain ⟨x,hx⟩ := Limit.witness (src 0)
    obtain ⟨y,hy⟩ := Limit.witness (src z)
    exact hz (Option.some.inj ((ok 0 x hx).symm.trans
      ((congrArg D (Subsingleton.elim x y)).trans (ok z y hy))))
  have labels : Limit.Labels μ n 0 (1/2^b) := by
    intro f g
    have hg : g = fun _ => 0 := Subsingleton.elim _ _
    subst g
    refine ⟨fun s => (f s.1,0),?_⟩
    intro z P
    have e := Limit.marker (p := ⟨n,m,ℓ,b⟩) (d := d) (D := D) hn
      ht (fun x => P (f x,0)) (fun _ => True)
    have w := Limit.visible_event src priv e z
    simp only [and_true] at w
    exact w
  have he : 1/(2:ℝ)^b ≤ 1/4 := one_div_le_one_div_of_le (by norm_num)
    ((show (4:ℝ) = 2^2 by norm_num).le.trans (pow_le_pow_right₀ (by norm_num) hb))
  simpa only [Nat.sub_self,Nat.sub_zero,zero_add] using labels.remaining src D ok he

theorem manyConverse : ManyConverse := by
  refine ⟨marker_bound,?_⟩
  intro p t m b h μ D s ok
  constructor
  · intro c
    exact batchRefined p t m b h μ D s ok c
  · intro c
    exact Limit.Safe.with_feedback ⟨m,b,h,s,ok,c⟩

end PolylogExtractors.SplitState

end
