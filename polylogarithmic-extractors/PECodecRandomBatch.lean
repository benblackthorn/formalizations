module

public import PECodecObserve
public import PECodecProbes

public section
noncomputable section

open PolylogExtractors.Mosaic renaming test_map → test_label

/-! # Counting the response tables and tests -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Lottery
variable {n m ℓ t : ℕ}

attribute [local instance] sheets

theorem side_bits (n ℓ t : ℕ) :
    Fintype.card (Sheet n ℓ t) = 2^((ℓ+n*t)*2^(n+ℓ)) := by
  rw [side_size,← pow_mul 2 n t,← pow_add 2 ℓ,← pow_mul,← pow_mul,pow_add 2 n ℓ]
  congr 1
  ring

theorem tests_bits (m ℓ t : ℕ) (h : 1 ≤ m) :
    Fintype.card (Output m ℓ t) ≤ 2^t * 2^(ℓ+ℓ+t*m) := by
  have e : Fintype.card (Report m) ≤ 2*(2^m) := by
    rw [Fintype.card_option,Fintype.card_option,TV.card]
    have q : 2^1 ≤ (2:ℕ)^m := Nat.pow_le_pow_right (by decide) h
    omega
  rw [Fintype.card_prod,Fintype.card_prod,TV.card,Fintype.card_fun,Fintype.card_fin]
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e t)).trans_eq ?_
  rw [mul_pow,← pow_mul,Nat.mul_comm m t,pow_add 2 (ℓ+ℓ),pow_add 2 ℓ ℓ]
  ring

theorem probes_bits (n m ℓ t : ℕ) (h : 1 ≤ m) :
    Fintype.card (Probe n m ℓ t) ≤
    2^(2*((ℓ+n*t)*2^(n+ℓ)) + 2^t * 2^(ℓ+ℓ+t*m) + m) := by
  rw [Fintype.card_prod,plan_size,side_bits,Fintype.card_prod,subsets,TV.card,
    ← pow_mul,Nat.mul_comm _ 2,pow_add 2 _ m,pow_add 2 (2 * (_ * _))]
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (tests_bits m ℓ t h)))

end Lottery

end PolylogExtractors.SplitState

end

/-! ## A bound for all factors in the union bound -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Lottery
variable {n m ℓ t : ℕ}

attribute [local instance] sheets

@[expose] def rows (n ℓ : ℕ) := n*2^(n+ℓ)
@[expose] def sets (m ℓ t : ℕ) := 2^(ℓ+ℓ+t*m)
@[expose] def cost (t : ℕ) := 3+2*(1+t)+1+colours t + 2^t

theorem book_size (hn : 1 ≤ n) (hm : m ≤ n) (hl : ℓ ≤ n) :
    (n+n+1)*2^m + (2*((ℓ+n*t)*2^(n+ℓ)) + 2^t*2^(ℓ+ℓ+t*m) + m) + colours t ≤
      cost t*(rows n ℓ + sets m ℓ t) := by
  have u : n ≤ rows n ℓ := Nat.le_mul_of_pos_right _ (by positivity)
  have e : (n+n+1)*2^m ≤ 3 * rows n ℓ := by
    unfold rows
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
  have v : (ℓ+n*t)*2^(n+ℓ) ≤ (1+t) * rows n ℓ := by
    unfold rows
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by rw [Nat.add_mul,one_mul,Nat.mul_comm t n]; omega)
  have w : colours t ≤ colours t * rows n ℓ :=
    Nat.le_mul_of_pos_right _ (by omega)
  have z : 2^t*2^(ℓ+ℓ+t*m) = 2^t * sets m ℓ t := rfl
  rw [z]
  have i : 2^t * sets m ℓ t ≤ 2^t * (rows n ℓ + sets m ℓ t) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [cost,Nat.add_mul _ (2^t)]
  have v' : (3+2*(1+t)+1+colours t) * rows n ℓ ≤
      (3+2*(1+t)+1+colours t) * (rows n ℓ + sets m ℓ t) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,one_mul,Nat.mul_assoc 2 (1+t)] at v'
  omega

theorem book_bound (t : ℕ) (hn : 1 ≤ n) (hp : 1 ≤ m) (hm : m ≤ n) (hl : ℓ ≤ n) :
    (2^(n+n)+1)^(2^m) * Fintype.card (Probe n m ℓ t) * colours t ≤
      2^(cost t*(rows n ℓ + sets m ℓ t)) := by
  have f : (2^(n+n)+1)^(2^m) ≤ (2:ℕ)^((n+n+1)*2^m) := by
    rw [pow_mul,pow_succ]
    exact Nat.pow_le_pow_left (by have : 0 < (2:ℕ)^(n+n) := (by positivity); omega) _
  have g : colours t ≤ 2^(colours t) := (Nat.lt_two_pow_self).le
  refine (Nat.mul_le_mul (Nat.mul_le_mul f (probes_bits n m ℓ t hp)) g).trans ?_
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (book_size hn hm hl)

end Lottery

end PolylogExtractors.SplitState

end

/-! ## A uniform constant for each batch size -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Lottery
variable {n m ℓ t b : ℕ}

@[expose] def slack (t : ℕ) := batchSlack t

theorem rectangles (h : (t+1)*m+2*ℓ+2*b+slack t ≤ 2*n)
    (l : m+ℓ+2*b+Nat.clog 2 (2*n)+slack t ≤ n) :
    (rows n ℓ+sets m ℓ t)*2^(2*b+m)*2^(slack t) ≤ 2*2^(n+n) := by
  rw [Nat.add_mul,Nat.add_mul,two_mul (2^(n+n))]
  refine Nat.add_le_add ?_ ?_
  · have e : n ≤ 2^(Nat.clog 2 (2*n)) :=
      le_trans (by omega) (Nat.le_pow_clog (by decide) (2*n))
    refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ e))) ?_
    rw [← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [sets,← pow_add,← pow_add]
    rw [Nat.add_mul,one_mul] at h
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem area (h : (t+1)*m+2*ℓ+2*b+slack t ≤ 2*n)
    (l : m+ℓ+2*b+Nat.clog 2 (2*n)+slack t ≤ n) :
    cost t*(rows n ℓ+sets m ℓ t) * (4*(colours t)^2) * (2^b)^2 * 2^m < 2^(n+n) := by
  have p : 0 < (rows n ℓ+sets m ℓ t)*2^(2*b+m) := by unfold sets; positivity
  have cap : 8*(colours t)^2*cost t < 2^(slack t) := by
    have eq : cost t = 2^t+4*t+7 := by unfold cost colours; omega
    rw [eq]
    unfold slack batchSlack colours
    exact Nat.lt_of_succ_le (Nat.le_pow_clog (by decide : 1 < 2) _)
  have d := Nat.mul_lt_mul_of_pos_left cap p
  have v := d.trans_le (rectangles h l)
  rw [pow_add 2 (2*b) m,Nat.mul_comm 2 b,pow_mul] at v
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le 2)
  refine lt_of_eq_of_lt ?_ v
  ring

end Lottery

end PolylogExtractors.SplitState

end

/-! ## From the two bit budgets to the probability estimate -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Lottery
variable {n m ℓ t : ℕ}

attribute [local instance] sheets

open Real
variable {b : ℕ}

theorem enough_area (h : (t+1)*m+2*ℓ+2*b+slack t ≤ 2*n)
    (l : m+ℓ+2*b+Nat.clog 2 (2*n)+slack t ≤ n) :
    ((cost t*(rows n ℓ + sets m ℓ t) : ℕ) : ℝ) < margin (2^(n+n)) m t (1/2^b) := by
  have e : 0 < (colours t : ℝ) := by linarith only [colours_one t]
  have v : ((cost t*(rows n ℓ + sets m ℓ t) : ℕ) : ℝ) * (4*(colours t:ℝ)^2) *
      ((2:ℝ)^b)^2 * 2^m < 2^(n+n) := by exact_mod_cast area h l
  rw [margin,lt_div_iff₀ (by positivity),Nat.cast_pow,Nat.cast_ofNat]
  field_simp
  linarith only [v]

theorem enough_room (hn : 1 ≤ n) (hp : 1 ≤ m)
    (h : (t+1)*m+2*ℓ+2*b+slack t ≤ 2*n)
    (l : m+ℓ+2*b+Nat.clog 2 (2*n)+slack t ≤ n) :
    room (Fintype.card (WordPair n)) m t (Fintype.card (Probe n m ℓ t)) (1/2^b) := by
  rw [room,Fintype.card_prod,TV.card,← pow_add]
  let y := cost t*(rows n ℓ + sets m ℓ t)
  refine lt_of_le_of_lt (Nat.cast_le.mpr (book_bound t hn hp (by omega) (by omega))) ?_
  rw [Nat.cast_pow,Nat.cast_ofNat]
  have q : (2:ℝ)^y ≤ exp y := by
    rw [← mul_one (y:ℝ),exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1]) y
  exact q.trans_lt (exp_lt_exp.mpr (enough_area h l))

end Lottery

end PolylogExtractors.SplitState

end

/-! ## Tapes in bijection with each balanced label class -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Lottery
variable {n m ℓ t : ℕ}

variable {a : ℕ} {u : WordPair n → Word m} {E : Encoder n m a}

theorem tape (v : Balanced (2^a) u) :
    ∃ E : Encoder n m a, Exact E (fullDecoder u) := by
  have sizes (z : Word m) : Fintype.card (Word a) =
      Fintype.card {s : WordPair n // fullDecoder u s = some z} := by
    rw [TV.card,Fintype.card_subtype]
    refine (v z).symm.trans ?_
    unfold freq
    congr 1
    ext s
    simp [fullDecoder]
  let e := fun z => Fintype.equivOfCardEq (sizes z)
  exact ⟨fun z w => (e z w).val,fun z => ⟨e z,fun _ => rfl⟩⟩

theorem paid (v : Exact E (fullDecoder u)) (z : Word m) (s : WordPair n) :
    (2:ℝ)^a * marginalLaw (fair a) (E z) s = hit z (u s) := by
  obtain ⟨e,_⟩ := v z
  rw [v.uniform,← Nat.card_congr e,Nat.card_eq_fintype_card,TV.card_real]
  by_cases h : u s = z
  · simp [fullDecoder,h,hit]
  simp [fullDecoder,h,hit]

theorem scale_size (e : m+a = n+n) (δ : ℝ) :
    δ * Fintype.card (WordPair n) / 2^m = (2:ℝ)^a * δ := by
  rw [Fintype.card_prod,TV.card,← pow_add,← e,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  field_simp

theorem reference (e : m+a = n+n) (s : WordPair n) :
    (2:ℝ)^a * independent n s = 1 / 2^m := by
  rw [independent,fair,fair,div_mul_div_comm,← pow_add,← e,pow_add]
  field_simp

end Lottery

end PolylogExtractors.SplitState

end

/-! ## A deviation on indicator tests controls the comparison of the two laws -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Lottery
variable {n m ℓ t : ℕ}

variable {a : ℕ} {u : WordPair n → Word m} {E : Encoder n m a} {ε : ℝ}

theorem term_test (J : Plan n ℓ t) (z : Word m) (s : WordPair n)
    (U : Output m ℓ t → ℝ) (h : Code.Binary U) :
    (query (J,univ.filter (fun w => U w = 1),z)).term z u s =
      (hit z (u s) - 1/2^m) * U (observe (fullDecoder u) J s) := by
  rcases h (observe (fullDecoder u) J s) with e|e <;>
    simp [query,Test.term,e]

theorem test_paid (v : Exact E (fullDecoder u)) (e : m+a = n+n) (J : Plan n ℓ t)
    (z : Word m) (U : Output m ℓ t → ℝ) (h : Code.Binary U)
    (g : ∀ j : Probe n m ℓ t, (query j).good j.2.2 u ε) :
    (∑ s, marginalLaw (fair a) (E z) s * U (observe (fullDecoder u) J s)) -
    (∑ s, independent n s * U (observe (fullDecoder u) J s)) ≤ ε := by
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^a by positivity)
  rw [← sum_sub_distrib,mul_sum,← scale_size e]
  refine le_trans ?_ (g (J,univ.filter (fun w => U w = 1),z))
  refine sum_le_sum fun s _ => ?_
  rw [term_test J z s U h,← sub_mul,← mul_assoc,mul_sub,paid v,reference e]

theorem compared (v : Exact E (fullDecoder u)) (e : m+a = n+n) (J : Plan n ℓ t)
    (z : Word m) (g : ∀ j : Probe n m ℓ t, (query j).good j.2.2 u ε) :
    tv (marginalLaw (marginalLaw (fair a) (E z)) (observe (fullDecoder u) J))
      (marginalLaw (independent n) (observe (fullDecoder u) J)) ≤ ε := by
  have c : ∑ x, fair a x = 1 := by
    simpa only [mul_one] using (show ∑ x, fair a x * 1 = 1 by rw [Bit.fair_avg,Avg.const])
  have q : ∑ x, independent n x = 1 := by
    simpa only [mul_one,Code.ambient,Avg.const] using Code.ambient_sum (n := n) (fun _ _ => 1)
  refine Code.distribution ((Net.marg_sum _ _).trans ((Net.marg_sum _ _).trans c))
    ((Net.marg_sum _ _).trans q) ?_
  intro U h
  rw [test_label,test_label (independent n)]
  exact test_paid v e J z U h g

end Lottery

end PolylogExtractors.SplitState

end

/-! ## Exact uniform encoding by a balanced random labeling -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Lottery
variable {n m ℓ t : ℕ}

attribute [local instance] sheets

theorem code (p : Params) (t : ℕ) (hn : 1 ≤ p.n) (hm : 1 ≤ p.m)
    (h : (t+1)*p.m+2*p.ℓ+2*p.b+slack t ≤ 2*p.n)
    (l : p.m+p.ℓ+2*p.b+Nat.clog 2 (2*p.n)+slack t ≤ p.n) :
    ∃ (E : Encoder p.n p.m (2*p.n-p.m)) (D : Decoder p.n p.m),
      Exact E D ∧ ManyWorks p false t E D := by
  have eq : p.m+(2*p.n-p.m) = p.n+p.n := by omega
  have size : Fintype.card (WordPair p.n) = 2^p.m * 2^(2*p.n-p.m) := by
    rw [Fintype.card_prod,TV.card,← pow_add,← pow_add,eq]
  have v : 1 / (2:ℝ)^p.b ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact one_le_pow₀ (by norm_num)
  obtain ⟨u,c,g⟩ := good_labels size (by positivity) v (enough_room hn hm h l)
  obtain ⟨E,e⟩ := tape c
  refine ⟨E,fullDecoder u,e,e.correct,e.uniform,?_⟩
  intro L r F a z
  obtain ⟨J,w⟩ := observation r F a t
  have b := compared e eq J z g
  have y : observe (fullDecoder u) J = fun s => (L s,history (fullDecoder u) F (L s) s t) :=
    funext (w _)
  rw [y] at b
  exact b

end Lottery

theorem randomBatch : RandomBatch := by
  intro t _ p n m _ h l
  obtain ⟨E,D,_,w⟩ := Lottery.code p t n m h l
  exact ⟨E,D,w⟩

end PolylogExtractors.SplitState

end
