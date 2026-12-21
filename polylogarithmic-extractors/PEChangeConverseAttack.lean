module

public import PEChangeCurveScore

public section
noncomputable section

/-! # One reserved report and realization of all other labels -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

variable {n k t l j u J H M C : ℕ} {α β θ μ Λ z w K r R : ℝ}
  {mode : Mode} {F : Word n × Word n → Word l} {s p : Finset (Word n)}

theorem Score.reserve (mode : Mode) (F : Word n × Word n → Word l) (s : Finset (Word n)) :
    Score mode F s 1 (s.card * (1-letters mode F/(2:ℝ)^l)) := by
  let C := fun y => s.image (fun x => F (read mode x y))
  let T := fun y (_ : ℕ) z => if z ∈ C y then (1:ℝ) else 0
  refine ⟨fun _ => 0,T,fun _ _ => Nat.zero_lt_one,?_,?_⟩
  · intro y i z
    unfold T
    split <;> norm_num
  apply Avg.ge
  intro y
  have b : avg (T y 0) ≤ letters mode F/(2:ℝ)^l := by
    simp only [avg,T,sum_boole,filter_mem_eq_inter,univ_inter,TV.card_real]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Labels.small mode F s y) (by positivity)
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x h
  rw [show T y 0 (F (read mode x y)) = 1 from ite_eq_left (mem_image.mpr ⟨x,h,rfl⟩)]
  exact sub_le_sub_left b _

theorem Score.attack (hs : s.card = 2^k)
    (h : Score mode F s j (s.card*r)) (b : j ≤ 2^u*(letters mode F)^t) :
    labelAttack mode F k t u (r-t/(2:ℝ)^n) := by
  let B := Word u × (Fin t → Fin (letters mode F))
  have v : Fintype.card B = 2^u*(letters mode F)^t := by
    simp only [B,Fintype.card_prod,ZMod.card,Fintype.card_fun,Fintype.card_fin]
  have g : 0 < Fintype.card B := by
    rw [v]
    have := (Labels.size mode F).1
    positivity
  obtain ⟨f,T,m,a,d⟩ := h
  let e := Fintype.equivFin B
  let L := fun x => e.symm ⟨f x % Fintype.card B,Nat.mod_lt _ g⟩
  have hk : 2^k ≤ (univ : Finset (Word n)).card := hs.ge.trans (card_le_card (subset_univ s))
  rw [card_univ,TV.card,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hk
  refine Expanded.rowAttack.toLabel hk ?_
  refine Expanded.report_score L (fun y i => T y (e i).val) (fun y i z => a y _ z) hs ?_
  refine d.trans (le_of_eq (Avg.cong fun y => sum_congr rfl fun x h => ?_))
  simp only [L,Equiv.apply_symm_apply,Nat.mod_eq_of_lt ((m x h).trans_le (b.trans_eq v.symm))]

end PolylogExtractors.ChangeCurve

end

/-! ## Uniform labels inside a single block of points -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

variable {n k t l j u J H M C : ℕ} {α β θ μ Λ z w K r R : ℝ}
  {mode : Mode} {F : Word n × Word n → Word l} {s p : Finset (Word n)}

theorem Score.uniform (h : 0 < j) (b : 0 < μ)
    (e : (s.card:ℝ) = μ * letters mode F * j) :
    Score mode F s j (s.card * (excess (letters mode F / (2:ℝ)^l) μ -
      1/(j:ℝ)/2 - Real.sqrt (j/(s.card:ℝ))/2)) := by
  have g : (Fintype.card (Fin j):ℝ) = j := by simp
  obtain ⟨f,t⟩ := Labels.column_assignment mode F (Fin j) g (by positivity) b e
  let c := fun i => (⟨i%j,Nat.mod_lt _ h⟩ : Fin j)
  let T := fun y i => Labels.test s (fun x => F (read mode x y)) f (c i)
  refine ⟨fun x => (f x).val,T,fun _ _ => Fin.isLt _,fun _ _ _ => Labels.test_bounds _ _ _ _ _,
    t.trans (le_of_eq ?_)⟩
  refine Avg.cong fun y => sum_congr rfl fun x _ => ?_
  have u : c (f x).val = f x := Fin.ext (Nat.mod_eq_of_lt (f x).isLt)
  simp only [T,u]

theorem mean_cost (h : 0 < θ) (g : θ ≤ 1) (a : 0 ≤ z)
    (b : 0 < α) (c : K = μ*α) (d : 0 < K) (m : K ≤ α*z) (l : α*z ≤ K+1) :
    K*(1-θ) + α * deficit θ z - 1 ≤ K * excess θ μ := by
  have p : 0 < μ := pos_of_mul_pos_left (c ▸ d) b.le
  have f : μ ≤ z := by rw [c,mul_comm μ] at m; exact (mul_le_mul_iff_right₀ b).mp m
  have u : 0 ≤ excess θ z-(1-θ) :=
    nonneg_of_mul_nonneg_right (deficit_nn θ a) (p.trans_le f)
  have v : excess θ z-(1-θ) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (p.trans_le f)
    rw [mul_one]
    exact (deficit_le h.le a).trans (mul_le_of_le_one_left a g)
  rw [deficit,← mul_assoc]
  have i := mul_le_mul_of_nonneg_right l u
  have k := mul_le_mul_of_nonneg_left (Tail.second_anti h p f) d.le
  linarith only [i,k,v]

theorem block_error (h : 0 < α) (g : α ≤ β) (p : 0 < K) :
    K * (1/β/2) + K * (Real.sqrt (β/K)/2) ≤ K/α + α*β := by
  have v : 0 < β := h.trans_le g
  have t := sq_nonneg (α*Real.sqrt (β/K)-1)
  rw [sub_sq,mul_pow,Real.sq_sqrt (by positivity)] at t
  have a : K*Real.sqrt (β/K) ≤ K/α + α*β := by
    field_simp at t ⊢
    linarith only [t,show 0 < α^2*β by positivity,p]
  have b := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le h g) p.le
  rw [mul_one_div,mul_one_div] at b
  rw [← mul_div_assoc,mul_one_div,← mul_div_assoc K _ 2]
  linarith only [a,b,mul_pos h v]

end PolylogExtractors.ChangeCurve

end

/-! ## Rounding the block size down without a continuity estimate -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

variable {n k t l j u J H M C : ℕ} {α β θ μ Λ z w K r R : ℝ}
  {mode : Mode} {F : Word n × Word n → Word l} {s p : Finset (Word n)}

theorem letter_fraction (mode : Mode) (F : Word n × Word n → Word l) :
    0 < (letters mode F:ℝ) / 2^l ∧ (letters mode F:ℝ)/2^l ≤ 1 := by
  obtain ⟨a,b⟩ := Labels.size mode F
  rw [TV.card] at b
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast b)⟩

theorem Score.rounded (h : 0 < H) (p : j = 0 ∨ H ≤ j) (g : 0 ≤ z)
    (e : s.card = ⌊(letters mode F : ℝ)*j*z⌋₊) :
    let M := (letters mode F:ℝ)
    let θ := M/2^l
    Score mode F s j (s.card*(1-θ)+M*j*deficit θ z-(1+s.card/(H:ℝ)+H*j)) := by
  intro M θ
  obtain ⟨b,f⟩ := letter_fraction mode F
  have hm : 0 < M := by unfold M; exact_mod_cast (Labels.size mode F).1
  have d : (s.card:ℝ) ≤ M*j*z := by rw [e]; exact Nat.floor_le (by positivity)
  have u : M*j*z ≤ s.card+1 := by rw [e]; exact (Nat.lt_floor_add_one _).le
  rcases Nat.eq_zero_or_pos s.card with m|m
  · have k : M*j*deficit θ z ≤ M*j*z :=
      mul_le_mul_of_nonneg_left ((deficit_le b.le g).trans (mul_le_of_le_one_left g f))
        (by positivity)
    apply (Score.zero (mode := mode) (F := F) (j := j) m).weaken le_rfl
    rw [m,Nat.cast_zero] at u ⊢
    rw [zero_div]
    linarith only [k,u,show 0 ≤ (H:ℝ)*j by positivity]
  have q : 0 < (s.card:ℝ) := by positivity
  have J : H ≤ j := p.resolve_left (fun l => by
    rw [l,Nat.cast_zero,mul_zero,zero_mul] at d; exact q.not_ge d)
  have r : 0 < j := h.trans_le J
  let μ := (s.card:ℝ)/(M*j)
  have v : 0 < μ := by unfold μ; positivity
  have c : (s.card:ℝ) = μ*(M*j) := (div_mul_cancel₀ _ (by positivity)).symm
  have m₀ : (s.card:ℝ) = μ*(letters mode F:ℝ)*j := by rw [mul_assoc]; exact c
  have y := mean_cost b f g (by positivity) c q d u
  have i := block_error (show (0:ℝ) < H by positivity) (show (H:ℝ) ≤ j by exact_mod_cast J) q
  apply (Score.uniform r v m₀).weaken le_rfl
  unfold θ M
  linarith only [y,i]

end PolylogExtractors.ChangeCurve

end

/-! ## Allocating disjoint groups of labels to the two means -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

variable {n k t l j u J H M C : ℕ} {α β θ μ Λ z w K r R : ℝ}
  {mode : Mode} {F : Word n × Word n → Word l} {s p : Finset (Word n)}

@[expose] def allocation (J H : ℕ) (w : ℝ) := H*⌊((J:ℝ)-1)*w/H⌋₊

theorem allocation_size (J H : ℕ) (w : ℝ) :
    allocation J H w = 0 ∨ H ≤ allocation J H w := by
  unfold allocation
  rcases Nat.eq_zero_or_pos ⌊((J:ℝ)-1)*w/H⌋₊ with e|e
  · left
    rw [e,mul_zero]
  exact .inr (Nat.le_mul_of_pos_right H e)

theorem allocation_le (a : 0 < H) (b : 0 < J) (c : 0 ≤ w) :
    (allocation J H w:ℝ) ≤ ((J:ℝ)-1)*w := by
  have u : (1:ℝ) ≤ J := by exact_mod_cast b
  have g := Nat.floor_le (div_nonneg (mul_nonneg (sub_nonneg.mpr u) c)
    (Nat.cast_nonneg (α := ℝ) H))
  rw [allocation,Nat.cast_mul,mul_comm]
  exact (le_div_iff₀ (by positivity)).mp g

theorem allocation_short (a : 0 < H) (J : ℕ) (c : w ≤ 1) :
    J*w - allocation J H w ≤ 2*(H:ℝ) := by
  have u : (1:ℝ) ≤ H := by exact_mod_cast a
  have g := (div_lt_iff₀ (by positivity : (0:ℝ) < H)).mp
    (Nat.lt_floor_add_one (((J:ℝ)-1)*w/H))
  rw [allocation,Nat.cast_mul]
  linarith only [g,u,c]

theorem allocations_fit (a : 0 < H) (b : 0 < J) (c : 0 ≤ w) (d : w ≤ 1) :
    allocation J H w + (allocation J H (1-w)+1) ≤ J := by
  have e : (allocation J H w:ℝ) + ((allocation J H (1-w):ℝ) + 1) ≤ J := by
    linarith only [allocation_le a b c,allocation_le a b (sub_nonneg.mpr d)]
  exact_mod_cast e

theorem reserve_mass (M : ℝ) (h : 0 ≤ M) (a : 0 < H) (b : 0 < J) (c : 0 ≤ w)
    (e : 0 ≤ z) :
    (⌊M * allocation J H w * z⌋₊:ℝ) ≤ M * J * (w*z) := by
  refine (Nat.floor_le (by positivity)).trans ?_
  have s := (allocation_le a b c).trans
    (mul_le_mul_of_nonneg_right (sub_le_self (J:ℝ) zero_le_one) c)
  rw [← mul_assoc, mul_assoc M (J:ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s h) e

end PolylogExtractors.ChangeCurve

end

/-! ## A uniform rounding loss for either part of a mixture -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

variable {n k t l j u J H M C : ℕ} {α β θ μ Λ z w K r R : ℝ}
  {mode : Mode} {F : Word n × Word n → Word l} {s p : Finset (Word n)}

private theorem discarded (m : 0 < α) (v : 0 < R) (a : R^3 ≤ β)
    (g : 0 ≤ z) (y : θ ≤ 1)
    (e : α*β*(w*z) ≤ K) (h : 0 ≤ μ) (i : μ ≤ β*w) (u : β*w-μ ≤ 2*R) :
    α*β*(w*deficit θ z) - α*μ*deficit θ z ≤ (K+2*α*β)/R := by
  have l : (β*w-μ)*deficit θ z ≤ (β*w-μ)*(z/R+R) :=
    mul_le_mul_of_nonneg_left (deficit_large y g v) (sub_nonneg.mpr i)
  have t := mul_le_mul_of_nonneg_right l v.le
  field_simp at t
  have q : ((β*w-μ)*deficit θ z)*R ≤ β*w*z+2*β := by
    linarith only [t,mul_nonneg h g,mul_le_mul_of_nonneg_right u (sq_nonneg R),a]
  apply (le_div_iff₀ v).mpr
  linarith only [mul_le_mul_of_nonneg_left q m.le,e]

theorem Score.allocated (a : 0 < H) (b : H^3 ≤ J) (m : H^2 ≤ letters mode F)
    (c : 0 ≤ w) (d : w ≤ 1) (g : 0 ≤ z)
    (k : (letters mode F:ℝ)*J*(w*z) ≤ K)
    (p : s.card = ⌊(letters mode F:ℝ)*allocation J H w*z⌋₊) :
    let M := (letters mode F:ℝ)
    let θ := M/2^l
    Score mode F s (allocation J H w) (s.card*(1-θ)+M*J*(w*deficit θ z) -
      (2*K+4*M*J)/H) := by
  intro M θ
  have r : 0 < J := (Nat.pow_pos a).trans_le b
  have L := (allocation_le a r c).trans
    (mul_le_mul_of_nonneg_right (sub_le_self (J:ℝ) zero_le_one) c)
  have h : (0:ℝ) < H := by positivity
  have gM : 0 < M := by unfold M; exact_mod_cast (Labels.size mode F).1
  have j₁ : (1:ℝ) ≤ J := by exact_mod_cast r
  have k₀ := discarded gM h (by exact_mod_cast b) g (letter_fraction mode F).2
    k (Nat.cast_nonneg _) L (allocation_short a J d)
  have u : (s.card:ℝ) ≤ K := by rw [p]; exact (reserve_mass M gM.le a r c g).trans k
  have w₀ : (allocation J H w:ℝ) ≤ J := L.trans (mul_le_of_le_one_right (by positivity) d)
  have y : (H:ℝ)^2 ≤ M := by unfold M; exact_mod_cast m
  have z₀ : (H:ℝ) ≤ H^2 := le_self_pow₀ (by exact_mod_cast a) (by decide)
  have s₁ : 1+(s.card:ℝ)/H+H*allocation J H w ≤ (K+2*M*J)/H := by
    rw [le_div_iff₀ h,add_mul,add_mul,div_mul_cancel₀ _ h.ne']
    have i := mul_le_mul y w₀ (Nat.cast_nonneg _) gM.le
    linarith only [u,i,z₀,y,le_mul_of_one_le_right gM.le j₁]
  apply (Score.rounded a (allocation_size _ _ _) g p).weaken le_rfl
  unfold θ M
  simp only [div_eq_mul_inv] at k₀ s₁ ⊢
  linarith only [k₀,s₁]

end PolylogExtractors.ChangeCurve

end

/-! ## Two independent assignments and one reserved label -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

variable {n k t l j u J H M C : ℕ} {α β θ μ Λ z w K r R : ℝ}
  {mode : Mode} {F : Word n × Word n → Word l} {s p : Finset (Word n)}

theorem subsets (h : j+C ≤ s.card) :
    ∃ p ⊆ s, p.card = j ∧ ∃ q ⊆ s \ p, q.card = C := by
  obtain ⟨p,b,c⟩ := exists_subset_card_eq ((Nat.le_add_right _ _).trans h)
  refine ⟨p,b,c,exists_subset_card_eq ?_⟩
  rw [card_sdiff_of_subset b,c]
  omega

theorem Score.mixture (mode : Mode) (F : Word n × Word n → Word l)
    (a : 0 < H) (b : H^3 ≤ J) (m : H^2 ≤ letters mode F)
    (s : Finset (Word n)) (e : (s.card:ℝ) = K)
    (l₀ : (letters mode F:ℝ)*J*μ = K)
    (o : R ∈ values (letters mode F/(2:ℝ)^l) μ) :
    let M := (letters mode F:ℝ)
    let θ := M/2^l
    Score mode F s J (K*(1-θ)+M*J*R - 2*((2*K+4*M*J)/H)) := by
  intro M θ
  obtain ⟨w,x,y,w₀,w₁,x₀,y₀,k,rfl⟩ := o
  have r : 0 < J := (Nat.pow_pos a).trans_le b
  have d := sub_nonneg.mpr w₁
  have hm : 0 ≤ M := Nat.cast_nonneg _
  have e₁ := mul_nonneg w₀ x₀
  have e₂ := mul_nonneg d y₀
  have t : M*J*(w*x)+M*J*((1-w)*y) ≤ K := by
    rw [← mul_add]
    exact (mul_le_mul_of_nonneg_left k (by positivity)).trans_eq l₀
  have c : ⌊M * allocation J H w * x⌋₊ + ⌊M * allocation J H (1-w) * y⌋₊ ≤ s.card := by
    have g := (add_le_add (reserve_mass M hm a r w₀ x₀)
      (reserve_mass M hm a r d y₀)).trans (t.trans_eq e.symm)
    exact_mod_cast g
  obtain ⟨p,hp,f,q,hq,g⟩ := subsets c
  have u := Score.allocated (mode := mode) (F := F) a b m w₀ w₁ x₀
    ((le_add_of_nonneg_right (mul_nonneg (by positivity) e₂)).trans t) f
  have v := Score.allocated (mode := mode) (F := F) a b m d (by linarith only [w₀]) y₀
    ((le_add_of_nonneg_left (mul_nonneg (by positivity) e₁)).trans t) g
  have s₀ := Score.reserve mode F ((s \ p) \ q)
  apply (u.join (v.join s₀ hq) hp).weaken (allocations_fit a r w₀ w₁)
  rw [card_sdiff_of_subset hq,Nat.cast_sub (card_le_card hq),card_sdiff_of_subset hp,
    Nat.cast_sub (card_le_card hp),e]
  unfold θ M
  exact le_of_eq (by ring)

end PolylogExtractors.ChangeCurve

end

/-! ## Rank-one observations and exchanging the two inputs -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges

variable {v : ListCase} {m : ℕ}

abbrev basis (v : ListCase) (c : ℕ) : Plan := ⟨v,.sum,c⟩
abbrev Prepared (v : ListCase) (c : ℕ) := (basis v c).Setup

theorem row_test {X Y : Type} [Finite Y] {u ρ : ℕ} (a : X → Word u) :
    Observed (fun x (_ : Y) => a x) ρ := by
  intro i
  refine ⟨fun x _ => by
    by_cases h : a x = i <;> simp [sign,h], Unit,inferInstance,fun _ => 1,fun _ =>
    Matrix.vecMulVec (fun x => (sign (a x = i):ℂ)) (fun _ => 1),
    fun _ => zero_le_one,by simp,fun _ => ?_,?_⟩
  · exact (Matrix.rank_vecMulVec_le _ _).trans (Nat.one_le_pow _ _ (by decide))
  intro x y
  simp [Matrix.vecMulVec]

theorem secure.flip {F : Word v.n × Word v.n → Word m} (h : secure v .pair F) :
    secure v .pair (fun z => F (z.2,z.1)) := by
  intro p q a b A ha f g
  have t := h q p b a (fun y x => A x y) (fun i => (ha i).flip) g f
  have e (x y : Word v.n) :
      reports .pair f g (fun z => F (z.2,z.1)) x y = reports .pair g f F y x := by
    funext i
    simp [reports,read,and_comm]
  simp only [changeError,e] at t ⊢
  rw [TV.flip p,TV.flip p,max_comm]
  exact t

end PolylogExtractors.JointChanges

end
