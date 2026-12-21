module

public import PEShortfallAdverse

public section
noncomputable section

/-! # Rounding the optimal means while preserving the sample size -/

section

open Classical

namespace PolylogExtractors

namespace Urn

open Finset

variable {X : Type} [Fintype X] {s t i n R B j : ℕ} {μ : ℝ}

variable {p : Context} {mode : Mode} {k l m d r b u C : ℕ}

theorem integers {I : Type} [Fintype I] {K : ℕ} {x : I → ℝ}
    (p : ∀ i, 0 ≤ x i) (t : ∑ i, x i = K) :
    ∃ w : I → ℕ, (∑ i, w i) = K ∧ ∀ i, |(w i:ℝ)-x i| ≤ 1 := by
  let f := fun i => ⌊x i⌋₊
  let L := ∑ i, f i
  let T := univ.filter fun i => (f i:ℝ) < x i
  have a : L ≤ K := by
    have g : (L:ℝ) ≤ K := by
      rw [← t,show L = ∑ i, f i from rfl,Nat.cast_sum]
      exact sum_le_sum fun i _ => Nat.floor_le (p i)
    exact_mod_cast g
  have b : K ≤ L + T.card := by
    have g : (K:ℝ) ≤ (L:ℝ) + (∑ i, if i ∈ T then (1:ℝ) else 0) := by
      rw [← t,show L = ∑ i, f i from rfl,Nat.cast_sum,← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      simp only [show i ∈ T ↔ (f i:ℝ) < x i by simp [T]]
      split
      · exact (Nat.lt_floor_add_one _).le
      · next e => simpa using le_of_not_gt e
    rw [sum_ite_mem univ T (fun _ => (1:ℝ)),univ_inter,sum_const,nsmul_eq_mul,mul_one] at g
    exact_mod_cast g
  obtain ⟨S,_,s⟩ := exists_subset_card_eq (show K-L ≤ T.card by omega)
  refine ⟨fun i => f i + if i ∈ S then 1 else 0,?_,?_⟩
  · rw [sum_add_distrib,sum_ite_mem univ S (fun _ => (1:ℕ)),univ_inter]
    simp only [sum_const,smul_eq_mul,mul_one,s]
    change L + (K-L) = K
    omega
  intro i
  have e : (f i:ℝ) ≤ x i := Nat.floor_le (p i)
  have g : x i < f i + (1:ℝ) := Nat.lt_floor_add_one _
  dsimp only
  split <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith

theorem allocate {J K : ℕ} {z : Fin J → ℝ} (p : 0 < J) (a : 1 ≤ μ)
    (h : Feasible μ z) (r : ∀ i, z i ≤ μ+1) (u : 0 < K) :
    ∃ w : Fin J → ℕ, (∑ i, w i) = K ∧
      ∀ i, |(w i:ℝ) * (J*μ/K) - z i| ≤ J*μ/K ∧ (w i:ℝ) ≤ 2*K/J + 1 := by
  have m : 0 < μ := by linarith
  let g : ℝ := J * μ / K
  have l : 0 < g := by unfold g; positivity
  have t : ∑ i, z i / g = (K:ℝ) := by
    rw [← sum_div,h.2]
    unfold g
    field_simp
  obtain ⟨w,e,d⟩ := integers (fun i => div_nonneg (h.1 i) l.le) t
  refine ⟨w,e,fun i => ⟨?_,?_⟩⟩
  · change |(w i:ℝ)*g-z i| ≤ g
    have y := mul_le_mul_of_nonneg_right (d i) l.le
    rw [one_mul,← abs_of_pos l,← abs_mul] at y
    simpa only [abs_of_pos l,sub_mul,div_mul_cancel₀ _ l.ne'] using y
  · have v : z i / g ≤ (2:ℝ)*K / J := by
      rw [div_le_iff₀ l]
      refine le_trans (by linarith [r i] : z i ≤ 2*μ) (le_of_eq ?_)
      unfold g
      field_simp
    linarith only [v,(abs_le.mp (d i)).2]

end Urn
end PolylogExtractors

end

/-! ## Cost of rounding a single ideal report mass -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

variable {K J R E m : ℕ} {lam : ℝ} {z : Fin J → ℝ} {w : Fin J → ℕ}

theorem bounds (v : 1 ≤ lam) (g : 0 < K) (u : J ≤ K)
    (h : Feasible lam z) (d : J*lam ≤ R) (n : ∀ i, z i ≤ lam+1) (t : ∑ i, w i = K)
    (e : (E:ℝ)/2^m = J*lam/K) (i : Fin J)
    (r : |(w i:ℝ)*(J*lam/K) - z i| ≤ J*lam/K) :
    z i ≤ R ∧ (w i:ℝ)*E/2^m ≤ R ∧ (w i:ℝ)*E/2^m ≤ 3*lam := by
  have p : 0 ≤ lam := by linarith
  have b := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [t] at b
  have y := single_le_sum (f := z) (fun j _ => h.1 j) (mem_univ i)
  rw [h.2] at y
  rw [mul_div_assoc,e]
  have q : (J:ℝ)*lam/K ≤ lam := by
    rw [div_le_iff₀ (by positivity),mul_comm lam]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast u) p
  refine ⟨y.trans d,?_,by linarith only [(abs_le.mp r).2,n i,q,v]⟩
  refine (mul_le_mul_of_nonneg_right (show (w i:ℝ) ≤ K by exact_mod_cast b)
    (by positivity : 0 ≤ J*lam/K)).trans ?_
  rwa [mul_div_cancel₀ _ (by positivity)]

theorem sqrt_bound (v : 1 ≤ lam) {x : ℝ} (h : x ≤ 3*lam) :
    4*(1+Real.sqrt x) ≤ 12*Real.sqrt lam := by
  have hl := Real.sqrt_le_sqrt v
  rw [Real.sqrt_one] at hl
  have sq := Real.sqrt_le_sqrt (h.trans (show 3*lam ≤ 4*lam by linarith))
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt 4 = 2 by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]] at sq
  linarith only [hl,sq]

theorem per_class (mode : Mode) (v : 1 ≤ lam) (g : 0 < K) (u : J ≤ K)
    (h : Feasible lam z) (d : J*lam ≤ R) (n : ∀ i, z i ≤ lam+1) (t : ∑ i, w i = K)
    (e : (E:ℝ)/2^m = J*lam/K) (i : Fin J)
    (r : |(w i:ℝ)*(J*lam/K) - z i| ≤ J*lam/K) :
    binLoss R (z i) - 13*Real.sqrt lam *
      (J*lam/K + (if mode = .pair then (w i:ℝ)/2^m else 0)) ≤
      quota mode R m (w i) E := by
  obtain ⟨a,b,c⟩ := bounds v g u h d n t e i r
  have hj := Fintype.card_pos_iff.mpr (show Nonempty (Fin J) from ⟨i⟩)
  rw [Fintype.card_fin] at hj
  have hl : 0 < lam := by linarith
  have hr : 0 < R := by exact_mod_cast ((show 0 < (J:ℝ)*lam by positivity).trans_le d)
  have r' := shift hr (by positivity) b (h.1 i) a
  rw [abs_sub_comm (z i) ((w i:ℝ)*E/2^m),mul_div_assoc,e] at r'
  have main := (le_abs_self _).trans (r'.trans r)
  rw [← e,← mul_div_assoc] at main
  have hi := Real.sqrt_le_sqrt v
  rw [Real.sqrt_one] at hi
  have co := mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ (E:ℝ)/2^m)
  have price := div_le_div_of_nonneg_right (sqrt_bound v c) (by positivity : 0 ≤ (2:ℝ)^m)
  unfold quota toll
  push_cast
  rw [← e]
  simp only [div_eq_mul_inv] at main co price ⊢
  split
  · linarith only [main,co,mul_le_mul_of_nonneg_right price
      (show 0 ≤ (E:ℝ)+w i by
        positivity), show 0 ≤ Real.sqrt lam * ((w i:ℝ)*((2:ℝ)^m)⁻¹) by positivity]
  linarith only [main,co,mul_le_mul_of_nonneg_right price (Nat.cast_nonneg E)]

end PolylogExtractors.Shortfall

end

/-! ## Summing the costs of all the report classes -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

variable {K J R E m : ℕ} {lam : ℝ} {z : Fin J → ℝ} {w : Fin J → ℕ}

theorem classes (mode : Mode) (j : 0 < J) (v : 1 ≤ lam) (g : 0 < K) (f : 0 < E) (u : J ≤ K)
    (h : Feasible lam z) (d : J*lam ≤ R) (n : ∀ i, z i ≤ lam+1) (t : ∑ i, w i = K)
    (e : (E:ℝ)/2^m = J*lam/K)
    (r : ∀ i, |(w i:ℝ)*(J*lam/K) - z i| ≤ J*lam/K) :
    binObjective R lam z - 13*Real.sqrt lam *
      (J/(K:ℝ) + if mode = .pair then 1/(E:ℝ) else 0) ≤
      2^m * (∑ i, quota mode R m (w i) E) / ((K:ℝ)*E) := by
  have hl : 0 < lam := by linarith
  have key : (2:ℝ)^m * ((J:ℝ)*lam) = (K:ℝ)*E := by
    rw [div_eq_div_iff (by positivity) (by positivity)] at e
    linarith only [e]
  have s := sum_le_sum (s := univ) fun i _ => per_class mode v g u h d n t e i (r i)
  rw [sum_sub_distrib,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin] at s
  have step : (∑ i, if mode = .pair then (w i:ℝ)/2^m else 0) =
      (if mode = .pair then (K:ℝ)/2^m else 0) := by
    by_cases h : mode = .pair
    · simp only [h,ite_true,← sum_div,← Nat.cast_sum,t]
    simp [h]
  rw [step] at s
  rw [← key,mul_div_mul_left _ _ (by positivity)]
  refine le_trans ?_ (div_le_div_of_nonneg_right s (by positivity))
  rw [sub_div,binObjective]
  apply le_of_eq
  congr 1
  rw [mul_div_assoc]
  congr 1
  rw [add_div]
  have lhs : (J:ℝ)/(K:ℝ) = J*(J*lam/K)/(J*lam) := by field_simp
  rw [lhs]
  congr 1
  split
  · rw [← div_mul_eq_div_div,key]
    field_simp
  simp

theorem round_all (mode : Mode) (j : 0 < J) (v : 1 ≤ lam) (g : 0 < K) (f : 0 < E) (u : J ≤ K)
    (h : Feasible lam z) (d : J*lam ≤ R) (n : ∀ i, z i ≤ lam+1)
    (e : (E:ℝ)/2^m = J*lam/K) :
    ∃ w : Fin J → ℕ, (∑ i, w i) = K ∧
      binObjective R lam z - 13*Real.sqrt lam *
        (J/(K:ℝ) + if mode = .pair then 1/(E:ℝ) else 0) ≤
        2^m * (∑ i, quota mode R m (w i) E) / ((K:ℝ)*E) := by
  obtain ⟨w,t,r⟩ := Urn.allocate j v h n g
  exact ⟨w,t,classes mode j v g f u h d n t e (fun i => (r i).1)⟩

end PolylogExtractors.Shortfall

end

/-! ## One-sided reports and the entropy bookkeeping -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

open Urn
variable {p : Context} {mode : Mode} {u r : ℕ}

theorem seen {X Y : Type} [Finite Y] (f : X → Word u) (ρ : ℕ) :
    Observed (fun x (_ : Y) => f x) ρ := by
  intro i
  refine ⟨fun x _ => ?_,Unit,inferInstance,fun _ => 1,fun _ =>
    Matrix.vecMulVec (fun x => (sign (f x = i):ℂ)) (fun _ => 1),
    fun _ => zero_le_one,by simp,fun _ => ?_,?_⟩
  · simp only [sign]; split <;> simp
  · exact (Matrix.rank_vecMulVec_le _ _).trans (Nat.one_le_pow _ _ (by decide))
  intro x y
  simp [Matrix.vecMulVec]

theorem budget_eq (fit : p.u+r ≤ p.small) :
    ((2^(Urn.hidden mode p.k₂) : ℕ):ℝ)/2^(p.length mode r) =
      ((2^p.u:ℕ):ℝ)*(2:ℝ)^r/(2^p.k₁:ℕ) := by
  have := (le_min_iff.mp fit).1
  push_cast
  rw [div_eq_div_iff (by positivity) (by positivity),← pow_add,← pow_add,← pow_add]
  congr 1
  cases mode <;> simp only [Urn.hidden,Context.length,Context.available] <;> omega

theorem cardinality (a : p.k₁ ≤ p.n) (b : p.k₂ ≤ p.n) (fit : p.u+r ≤ p.small) :
    (2:ℕ)^(p.length mode r) * 2^(p.lack mode+r) =
      2^p.n * 2^(Urn.hidden mode p.n) := by
  have := (le_min_iff.mp fit).1
  rw [← pow_add,← pow_add]
  congr 1
  cases mode <;> simp only [Urn.hidden,Context.length,Context.lack,Context.available,
    Disclosure.ambient] <;> omega

theorem allocate_all (p : Context) (mode : Mode) {r : ℕ} (fit : p.u+r ≤ p.small) :
    ∃ w : Fin (2^p.u) → ℕ, (∑ i, w i) = 2^p.k₁ ∧
      phi (2^(p.lack mode+r)) (2^p.u) (2^r) - 13*Real.sqrt ((2:ℝ)^r) *
        (2^p.u/(2:ℝ)^p.k₁ + if mode = .pair then 1/(2:ℝ)^p.k₂ else 0) ≤
      2^(p.length mode r) * (∑ i, quota mode (2^(p.lack mode+r)) (p.length mode r)
        (w i) (2^(Urn.hidden mode p.k₂))) / ((2:ℝ)^p.k₁ * 2^(Urn.hidden mode p.k₂)) := by
  have v : p.u ≤ p.lack mode := Nat.le_add_left _ _
  obtain ⟨z,h,n,eq⟩ := Bin.optimal (r := r) v
  have u : 2^p.u ≤ (2:ℕ)^p.k₁ := Nat.pow_le_pow_right (by decide) (by
    have := (le_min_iff.mp fit).1
    omega)
  have d : ((2^p.u:ℕ):ℝ)*(2:ℝ)^r ≤ (2^(p.lack mode+r):ℕ) := by
    push_cast
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) v) (by positivity)
  obtain ⟨w,t,y⟩ := round_all mode (by positivity) (one_le_pow₀ (by norm_num)) (by positivity)
    (by positivity) u h d n (budget_eq (mode := mode) fit)
  refine ⟨w,t,?_⟩
  rw [eq]
  push_cast at y
  cases mode <;> simpa only [Urn.hidden,Mode.pair,Bool.true_eq_false,ite_true,ite_false] using y

end PolylogExtractors.Shortfall

end

/-! ## The finite profile lower bound, with only one observed input -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

variable {p : Context} {mode : Mode} {r : ℕ}

/-- Both arguments are available separately to the competing map. In sum
mode the observer discloses the second input and a function of the first. -/
theorem profile (a : p.k₁ ≤ p.n) (b : p.k₂ ≤ p.n) (fit : p.u+r ≤ p.small)
    (F : Word p.n → Word p.n → Word (p.length mode r)) :
    ∃ μ ν, ∃ f : Word p.n → Word p.u, Source μ p.k₁ ∧ Source ν p.k₂ ∧
      Observed (fun x (_ : Word p.n) => f x) p.ρ ∧
      phi (2^(p.lack mode+r)) (2^p.u) ((2:ℝ)^r) - 13*Real.sqrt ((2:ℝ)^r) *
        (2^p.u/(2:ℝ)^p.k₁ + if mode = .pair then 1/(2:ℝ)^p.k₂ else 0) ≤
        adv mode μ ν (fun x _ => f x) F := by
  obtain ⟨w,t,y⟩ := allocate_all p mode fit
  let e := Fintype.equivFinOfCardEq (TV.card p.u)
  obtain ⟨μ,ν,f,h,k,d⟩ := adverse mode p.k₁ p.k₂ (fun i => w (e i)) F a b
    ((Equiv.sum_comp e w).trans t) (cardinality a b fit)
  refine ⟨μ,ν,f,h,k,seen _ _,y.trans ?_⟩
  rw [Equiv.sum_comp e (fun i => quota mode (2^(p.lack mode+r)) (p.length mode r)
    (w i) (2^(Urn.hidden mode p.k₂)))] at d
  exact d

theorem other_order (a : p.k₁ ≤ p.n) (b : p.k₂ ≤ p.n) (fit : p.u+r ≤ p.small)
    (F : Word p.n → Word p.n → Word (p.length .pair r)) :
    ∃ μ ν, ∃ f : Word p.n → Word p.u, Source μ p.k₁ ∧ Source ν p.k₂ ∧
      Observed (fun (_ : Word p.n) y => f y) p.ρ ∧
      phi (2^(p.lack .pair+r)) (2^p.u) ((2:ℝ)^r) - 13*Real.sqrt ((2:ℝ)^r) *
        (2^p.u/(2:ℝ)^p.k₂ + 1/(2:ℝ)^p.k₁) ≤
        adv .pair μ ν (fun _ y => f y) F := by
  let q : Context := {p with k₁ := p.k₂, k₂ := p.k₁}
  have e : p.length .pair r = q.length .pair r := by
    simp only [q,Context.length,Context.available,add_comm p.k₁]
  have t : q.lack .pair = p.lack .pair := by
    simp only [q,Context.lack,Context.available,add_comm p.k₁]
  have h : q.u+r ≤ q.small := by simpa [q,Context.small,min_comm] using fit
  suffices ∀ G : Word p.n → Word p.n → Word (q.length .pair r), ∃ μ ν, ∃ f : Word p.n → Word p.u,
      Source μ p.k₁ ∧ Source ν p.k₂ ∧ Observed (fun (_ : Word p.n) y => f y) p.ρ ∧
      phi (2^(p.lack .pair+r)) (2^p.u) ((2:ℝ)^r) - 13*Real.sqrt ((2:ℝ)^r) *
        (2^p.u/(2:ℝ)^p.k₂ + 1/(2:ℝ)^p.k₁) ≤ adv .pair μ ν (fun _ y => f y) G by
    rw [← e] at this
    exact this F
  clear F
  intro F
  obtain ⟨ν,μ,f,k,l,_,d⟩ := profile (p := q) (mode := .pair) b a h (fun y x => F x y)
  refine ⟨μ,ν,f,l,k,?_,?_⟩
  · intro i
    refine ⟨fun _ y => ?_,Unit,inferInstance,fun _ => 1,fun _ =>
      Matrix.vecMulVec (fun _ => 1) (fun y => (sign (f y = i):ℂ)),
      fun _ => zero_le_one,by simp,fun _ => ?_,?_⟩
    · simp only [sign]; split <;> simp
    · exact (Matrix.rank_vecMulVec_le _ _).trans (Nat.one_le_pow _ _ (by decide))
    intro x y
    simp [Matrix.vecMulVec]
  rw [t] at d
  simpa only [adv,TV.flip ν μ,ite_true] using! d

end PolylogExtractors.Shortfall

end
