module

public import PEApplicationsCross
public import PEApplicationsGenerator

public section
noncomputable section

/-! # All answers beyond the edge are determined in the complementary coordinates -/

section

open Classical Finset

namespace PolylogExtractors.Cuts.Branch.Program

open Module

variable {n s : ℕ} {P : Program n s}
private theorem rank_one_le (q : V n →ₗ[F] F) :
    finrank F (Submodule.span F {q}) ≤ 1 := by
  simpa only [Set.toFinset_singleton, Finset.card_singleton] using
    (finrank_span_le_card (R := F) ({q} : Set (V n →ₗ[F] F)))

variable {k : ℕ}

private theorem past_rank (strong : P.IsStrong) {w : Fin s} (hw : P.Reachable w)
    (large : P.above k w) : finrank F (P.past w) ≤ n-k := by
  have hdim : finrank F (V n →ₗ[F] F) = n := by
    change finrank F (Dual F (V n)) = n
    rw [Subspace.dual_finrank_eq, finrank_pi, Fintype.card_fin]
  have hsum := (P.past w).finrank_sup_add_finrank_inf_eq (P.future w)
  have hsup := (P.past w ⊔ P.future w).finrank_le
  rw [hdim] at hsup
  rw [strong.2 w hw] at hsum
  have hcur := rank_one_le (P.query w)
  unfold above at large
  omega

@[expose] def remaining (P : Program n s) : Fin s ⊕ F → Submodule F (V n →ₗ[F] F)
  | .inr _ => ⊥
  | .inl v => P.future v

theorem remaining_rank (P : Program n s) (v : Fin s ⊕ F)
    (h : ∀ u, v = .inl u → ¬ P.above k u) : finrank F (P.remaining v) ≤ k := by
  cases v with
  | inr _ => rw [remaining,finrank_bot]; exact Nat.zero_le _
  | inl u => exact le_of_not_gt (h u rfl)

private theorem continuation {x y : V n} (v : Fin s ⊕ F)
    (eq : ∀ q ∈ P.remaining v, q x = q y) :
    P.answers v x = P.answers v y ∧ P.runFrom x v = P.runFrom y v := by
  cases v with
  | inr c =>
    refine ⟨?_,by rw [runFrom_inr,runFrom_inr]⟩
    funext u
    simp [answers]
  | inl w =>
    have d : ∀ u ∈ P.descendants w, P.query u x = P.query u y :=
      fun u hu => eq _ (Submodule.subset_span ⟨u,hu,rfl⟩)
    refine ⟨?_,runFrom_congr d⟩
    funext u
    simp only [answers,Sum.inl.injEq]
    split
    · next e => obtain ⟨_,rfl,hg⟩ := e; exact d _ hg
    · rfl

theorem root_stable (h : ¬ P.startsAbove k) {x y : V n}
    (eq : ∀ q ∈ P.remaining P.root, q x = q y) : P.view k x = P.view k y := by
  have a : P.enters k x none := h
  have b : P.enters k y none := h
  obtain ⟨A,B⟩ := continuation P.root eq
  rw [view_eq a,view_eq b,head,run,run,A,B]

theorem across (strong : P.IsStrong) {e : Fin s × F}
    (hne : (P.cutPart (P.above k) e).Nonempty) :
    Disjoint (P.past e.1) (P.remaining (P.branch e.1 e.2)) ∧
    finrank F (P.past e.1) ≤ n-k ∧ finrank F (P.remaining (P.branch e.1 e.2)) ≤ k ∧
    (∀ x ∈ P.cutPart (P.above k) e, ∀ y : V n,
      (∀ q ∈ P.past e.1, q x = q y) → y ∈ P.cutPart (P.above k) e) ∧
    (∀ x ∈ P.cutPart (P.above k) e, ∀ y ∈ P.cutPart (P.above k) e,
      (∀ q ∈ P.remaining (P.branch e.1 e.2), q x = q y) → P.view k x = P.view k y) := by
  obtain ⟨z,hz⟩ := hne
  obtain ⟨cross,visit⟩ := mem_cutPart.mp hz
  have start : P.startsAbove k := by
    obtain ⟨r,hr,pr⟩ := visit.reachable
    refine ⟨r,hr,?_⟩
    have h : P.future e.1 ≤ P.future r :=
      Submodule.span_mono (Set.image_mono fun _ ht => pr.trans ht)
    exact lt_of_lt_of_le cross.1 (Submodule.finrank_mono h)
  refine ⟨?_,past_rank strong visit.reachable cross.1,P.remaining_rank _ cross.2,?_,?_⟩
  · cases h : P.branch e.1 e.2 with
    | inr _ => exact disjoint_bot_right
    | inl w => exact strong.1 _ w ⟨_,h⟩
  · intro x hx y eq
    refine mem_cutPart.mpr ⟨cross,(mem_cutPart.mp hx).2.congr ?_⟩
    exact fun w hw => eq _ (Submodule.subset_span ⟨w,hw,rfl⟩)
  · intro x hx y hy eq
    have a : P.enters k x (some e) := ⟨start,cross.1,cross.2,(mem_cutPart.mp hx).2⟩
    have b : P.enters k y (some e) := ⟨start,cross.1,cross.2,(mem_cutPart.mp hy).2⟩
    obtain ⟨A,B⟩ := continuation _ eq
    rw [view_eq a,view_eq b,head,(mem_cutPart.mp hx).2.run_eq,(mem_cutPart.mp hy).2.run_eq,A,B]

end PolylogExtractors.Cuts.Branch.Program

end

/-! ## A view constant along each first fiber -/

section

open Classical Finset

namespace PolylogExtractors.Cuts.Branch

open Module

variable {n m k₁ k₂ : ℕ} {ε : ℝ} {f : V n → Word m}
  {Y : Type} {T : Y → Word m → ℝ}

theorem rectangle (hf : Strong k₁ k₂ ε f) (ht : BoundedTest T)
    (A B : Finset (V n)) (a : 2^k₁ ≤ A.card) (b : 2^k₂ ≤ B.card)
    (v : V n → Y) (z : V n → Y) (e : ∀ x ∈ A, ∀ y ∈ B, v (x+y) = z y) :
    (∑ x ∈ A, ∑ y ∈ B, gain T (v (x+y)) (f (x+y))) ≤ A.card * (B.card:ℝ) * ε := by
  have h := hf _ _ (from_flat a) (from_flat b) (fun y => T (z y)) (fun y => ht (z y))
  simp only [flat_sum, ← sum_div] at h
  have pa : (0:ℝ) < A.card := by exact_mod_cast (Nat.two_pow_pos k₁).trans_le a
  have pb : (0:ℝ) < B.card := by exact_mod_cast (Nat.two_pow_pos k₂).trans_le b
  rw [div_le_iff₀ pb,div_le_iff₀ pa] at h
  rw [sum_comm,show (A.card:ℝ) * B.card * ε = ε * B.card * A.card by ring]
  refine le_trans (le_of_eq ?_) h
  exact sum_congr rfl fun y hy => sum_congr rfl fun x hx => by rw [e x hx y hy]; rfl

/-- A large part costs at most its own mass times the basic error. -/
theorem piece (hf : Strong k₁ k₂ ε f) (ht : BoundedTest T) (hkn : k₂ ≤ n)
    (U W : Submodule F (V n →ₗ[F] F)) (hUW : Disjoint U W)
    (hU : finrank F U ≤ n - k₂) (hW : finrank F W ≤ k₂)
    (M : Finset (V n)) (h : V n → Y) (hlarge : 2^(k₁+k₂) ≤ M.card)
    (hmem : ∀ x ∈ M, ∀ x' : V n, (∀ u ∈ U, u x = u x') → x' ∈ M)
    (hout : ∀ x ∈ M, ∀ x' ∈ M, (∀ w ∈ W, w x = w x') → h x = h x') :
    (∑ x ∈ M, gain T (h x) (f x)) ≤ (M.card:ℝ)*ε := by
  obtain ⟨A,B,z,a,b,hM,hc,he⟩ := large_part_decomposition hkn U W hUW hU hW M h
    hlarge hmem hout
  have inj : Set.InjOn (fun p : V n × V n => p.1+p.2) ↑(A ×ˢ B : Finset (V n × V n)) := by
    rw [← card_image_iff,← hM,card_product,hc]
  rw [hc,hM,sum_image inj,sum_product,Nat.cast_mul]
  exact rectangle hf ht A B a b h z he

theorem all_averages {L : V n → ℝ} (h : ∑ x, L x ≤ 2^n * ε) :
    ∑ x, fair n x * L x ≤ ε := by
  rw [show (∑ x, fair n x * L x) = (∑ x, L x)/2^n by
    simp only [fair,one_div,inv_mul_eq_div,sum_div]]
  exact (div_le_iff₀ (by positivity)).mpr (h.trans_eq (mul_comm _ _))

end PolylogExtractors.Cuts.Branch

end

/-! ## Accounting for all crossing edges, including an initial sink -/

section

open Classical Finset

namespace PolylogExtractors.Cuts.Branch.Program

open Module

variable {n m k₁ k₂ s b : ℕ} {ε : ℝ} {f : V n → Word m} {P : Program n s}
  {T : View s → Word m → ℝ}

theorem bound_part (hf : Strong k₁ k₂ ε f) (ht : BoundedTest T) (hk : k₂ ≤ n)
    (h : P.IsStrong) (hε : 0 ≤ ε) (e : Fin s × F) :
    (∑ x ∈ P.cutPart (P.above k₂) e, gain T (P.view k₂ x) (f x)) ≤
      ((P.cutPart (P.above k₂) e).card:ℝ)*ε + 2^(k₁+k₂) := by
  by_cases hlarge : 2^(k₁+k₂) ≤ (P.cutPart (P.above k₂) e).card
  · have ne := Finset.card_pos.mp ((Nat.two_pow_pos _).trans_le hlarge)
    obtain ⟨d,hp,hw,hm,ho⟩ := across h ne
    exact (piece hf ht hk _ _ d hp hw _ _ hlarge hm ho).trans
      (le_add_of_nonneg_right (by positivity))
  refine (sum_le_sum fun x _ => gain_le ht (P.view k₂ x) (f x)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  exact_mod_cast (le_of_not_ge hlarge)

private theorem counts (len : s * 2^(k₁+k₂+b+3) ≤ 2^n) :
    ((Fintype.card (Fin s × F)):ℝ) * 2^(k₁+k₂) ≤ 2^n * (1/(2:ℝ)^(b+2)) := by
  rw [Fintype.card_prod,Fintype.card_fin,show Fintype.card F = 2 from ZMod.card 2,
    ← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  have e : s * 2 * 2^(k₁+k₂) * 2^(b+2) ≤ 2^n := by
    calc
      _ = s * 2^(k₁+k₂+b+3) := by simp only [pow_add]; ring
      _ ≤ _ := len
  exact_mod_cast e

/-- Summing across branch labels counts each input once. -/
theorem bound_view (hf : Strong k₁ k₂ (1/(2:ℝ)^(b+2)) f) (ht : BoundedTest T)
    (hk : k₁+k₂ ≤ n) (h : P.IsStrong) (len : s * 2^(k₁+k₂+b+3) ≤ 2^n) :
    (∑ x, fair n x * gain T (P.view k₂ x) (f x)) ≤ 1/(2:ℝ)^(b+1) := by
  apply all_averages
  have hn : k₂ ≤ n := by omega
  let δ : ℝ := 1/(2:ℝ)^(b+2)
  have e : (2:ℝ)^n * (1/(2:ℝ)^(b+1)) = 2^n * δ + 2^n * δ := by
    unfold δ
    rw [show b+2 = b+1+1 by omega,pow_succ _ (b+1)]
    ring
  rw [e]
  by_cases hs : P.startsAbove k₂
  · obtain ⟨r,hr,ha⟩ := hs
    rw [← sum_cutPart hr ha (P.above_back k₂)]
    refine (sum_le_sum fun a _ => bound_part hf ht hn h (by positivity) a).trans ?_
    have c := sum_cutPart hr ha (P.above_back k₂) (fun _ => (1:ℝ))
    simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,TV.card_real] at c
    rw [sum_add_distrib,← sum_mul,c,sum_const,nsmul_eq_mul,card_univ]
    exact add_le_add le_rfl (counts len)
  · have rank := P.remaining_rank (k := k₂) P.root (fun u hu h' => hs ⟨u,hu,h'⟩)
    have large : 2^(k₁+k₂) ≤ (univ : Finset (V n)).card := by
      rw [card_univ,TV.card]; exact Nat.pow_le_pow_right (by decide) hk
    have a := piece hf ht hn ⊥ (P.remaining P.root) disjoint_bot_left
      (by rw [finrank_bot]; exact Nat.zero_le _) rank univ (P.view k₂) large
      (fun _ _ _ _ => mem_univ _) (fun _ _ _ _ => root_stable hs)
    rw [card_univ,TV.card_real] at a
    exact a.trans (le_add_of_nonneg_right (by unfold δ; positivity))

end PolylogExtractors.Cuts.Branch.Program

end

/-! ## From a disclosed view to signed correlation -/

section

open Classical Finset

namespace PolylogExtractors.Cuts

variable {n m k₁ k₂ s b : ℕ} {f : V n → Word m} {P : Branch.Program n s}

private theorem signed_bound (B : Word m → Prop) (hB : BalancedPredicate B)
    (d : ℝ) (hd : d = 1 ∨ d = -1)
    (comp : ∀ T : Branch.Program.View s → Word m → ℝ, BoundedTest T →
      (∑ x, fair n x * gain T (P.view k₂ x) (f x)) ≤ 1/(2:ℝ)^(b+1)) :
    d * (∑ x, fair n x * sign (P.run x = 1) * sign (B (f x))) ≤ 1/(2:ℝ)^b := by
  let a (z : Word m) : ℝ := if B z then 1 else 0
  let T (v : Branch.Program.View s) (z : Word m) : ℝ :=
    1/2 + (d * sign (v.2.2 = 1)) * (a z - 1/2)
  have hT : BoundedTest T := by
    intro v z
    unfold T a sign
    rcases hd with rfl | rfl <;> split <;> split <;> norm_num
  have he (x : V n) :
      d * (fair n x * sign (P.run x = 1) * sign (B (f x))) =
        2 * (fair n x * gain T (P.view k₂ x) (f x)) := by
    have av : avg a = 1/2 := hB
    have e : sign (B (f x)) = 2*(a (f x)-1/2) := by
      unfold a sign
      split <;> norm_num
    have hh (v : Branch.Program.View s) : avg (T v) = 1/2 := by
      unfold T
      rw [Avg.add,Avg.const,Avg.cmul,Avg.sub,av,Avg.const,sub_self,mul_zero,add_zero]
    rw [e,gain,hh]
    change d * _ = 2 * (fair n x * (1/2 + (d * sign (P.run x = 1)) * (a (f x) - 1/2) - 1/2))
    ring
  rw [mul_sum]
  simp_rw [he]
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (comp T hT) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [pow_succ]
  ring

theorem predictor (hf : Strong k₁ k₂ (1/(2:ℝ)^(b+2)) f)
    (hk : k₁+k₂ ≤ n) : Predictor k₁ k₂ b f := by
  intro s P h len
  have view := fun T ht => Branch.Program.bound_view (T := T) hf ht hk h len
  refine ⟨view,fun B hB => abs_le.mpr ⟨?_,?_⟩⟩
  · have e := signed_bound B hB (-1) (Or.inr rfl) view
    rw [neg_one_mul] at e
    exact neg_le.mp e
  · simpa only [one_mul] using signed_bound B hB 1 (Or.inl rfl) view

end PolylogExtractors.Cuts

end

/-! ## Apply the strong theorem with two spare bits -/

section

open Classical Finset

namespace PolylogExtractors.Cuts

variable {A C : ℕ}

theorem pull {n l m k₁ k₂ : ℕ} {ε : ℝ} {f : V n → Word l} (e : l = m)
    (hf : Strong k₁ k₂ ε f) :
    Strong k₁ k₂ ε (fun z => Strip.relabel e (f z)) := by
  subst m
  exact hf

end PolylogExtractors.Cuts

end

/-! ## Extracting in the presence of the future answers -/

section

namespace PolylogExtractors.Harvest
open Classical Finset Maximum

variable {m u n ρ : ℕ} {ε : ℝ}

theorem silent (A : Word u) : Observed (fun (_ _ : Word n) => A) ρ := by
  intro i
  refine ⟨fun x _ => by by_cases h : A = i <;> simp [sign,h], Unit,inferInstance,fun _ => 1,fun _ =>
    Matrix.vecMulVec (fun (_ : Word n) => (sign (A = i):ℂ)) (fun _ => 1),
    fun _ => zero_le_one,by simp,fun _ => ?_,?_⟩
  · exact (Matrix.rank_vecMulVec_le _ _).trans (Nat.one_le_pow _ _ (by decide))
  intro x y
  simp [Matrix.vecMulVec]

theorem disclosed {p : Context} {g : Word p.n × Word p.n → Word m}
    (h : Highest.secure p .sum ε g) : Cuts.Strong p.k₁ p.k₂ ε (fun x => g (x,0)) := by
  intro a b ha hb T hT
  let A := fun _ _ : Word p.n => (0 : Word p.u)
  let S := fun r : Word p.n × Word p.u => T r.1
  have hs : ∀ r z, 0 ≤ S r z ∧ S r z ≤ 1 := fun r z => hT r.1 z
  have d := (h a b A ha hb (silent _)).1
  refine le_trans ?_ ((TV.bounded hs).trans d)
  simp only [TV.score,S,Cuts.gain,read,mul_sum,mul_one]
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)

end PolylogExtractors.Harvest

end

/-! ## One program for the two cut corollaries -/

section

namespace PolylogExtractors.Harvest
open Classical Finset Maximum

/-- Supply one and the same sum map for the random generator and for the
linear branching program, using the two extra bits of precision. -/
theorem views {A : ℕ} (h : Ordinary A) : Views A := by
  obtain ⟨C,hC,run⟩ := h
  obtain ⟨g,hg,pg⟩ := run .sum
  let I := ViewCases A (3*C)
  have room (i : I) : 2*i.val.b+3 ≤ i.val.k₁ := by
    have a : i.val.u + (2*(i.val.b+2)-2) + 24 ≤ min i.val.k₁ i.val.k₂ := (hg (liftView i)).1
    omega
  let f := fun (i : I) (z : Word i.val.n × Word i.val.n) =>
    Strip.relabel (view_length i) (g (liftView i) z)
  refine ⟨3*C,Nat.mul_pos (by decide) hC,room,f,?_,?_⟩
  · intro i
    have c := (hg (liftView i)).2 (1/2^(i.val.b+2)) (by positivity)
      (dyadic (b:=i.val.b+2) (by omega))
    have he : Cuts.Strong i.val.k₁ i.val.k₂ (1/2^(i.val.b+2)) (fun x => f i (x,0)) :=
      Cuts.pull (view_length i) (disclosed c)
    exact ⟨Cuts.generator he i.property.1, Cuts.predictor he i.property.2.2.2.2.1⟩
  let n (i : I) := i.val.n
  let X := Calls n
  let N (x : X) := n x.1
  let V (x : X) :=
    registers (x.1.val.args ++ [x.1.val.b] ++ [number x.2.1,number x.2.2])
  let π : X → Calls (fun i : Cases A C .sum => i.val.n) := fun x => ⟨liftView x.1, x.2⟩
  have b := Bounded.self N
  have ht (x : X) : x.1.val.k₁ + x.1.val.k₂ ≤ N x := x.1.property.2.2.2.2.1
  have h' : Program N V (fun x => number (g (π x).1 (π x).2)) := by
    refine pg.runComputed π b 8 ?_ ?_
    · intro j
      match j with
      | 0 => exact Program.reg 0 (fun _ => rfl) b.fits
      | 1 =>
        exact Program.reg 1 (fun _ => rfl)
          (b.of_le (f := fun x => x.1.val.k₁) fun x => (Nat.le_add_right _ _).trans (ht x)).fits
      | 2 =>
        exact Program.reg 2 (fun _ => rfl)
          (b.of_le (f := fun x => x.1.val.k₂) fun x => (Nat.le_add_left _ _).trans (ht x)).fits
      | 3 => exact (Program.const 0).agree fun x => x.1.property.2.2.1.symm
      | 4 => exact (Program.const 0).agree fun x => x.1.property.2.2.2.1.symm
      | 5 =>
        have eb : Bounded N (fun x => x.1.val.b) :=
          b.of_le fun x => by have a := room x.1; have e := ht x; omega
        have hreg : Program N V (fun x => x.1.val.b) := Program.reg 5 (fun _ => rfl) eb.fits
        exact ((Program.const 2).mul (hreg.add (.const 2))).sub (.const 2)
      | 6 => exact Program.reg 6 (fun _ => rfl) (b.word fun x => x.2.1)
      | 7 => exact Program.reg 7 (fun _ => rfl) (b.word fun x => x.2.2)
      | _+8 => exact .const 0
    · intro x j hj
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' hj
      rfl
  exact h'.relabel (fun x => view_length x.1)

end PolylogExtractors.Harvest

end
