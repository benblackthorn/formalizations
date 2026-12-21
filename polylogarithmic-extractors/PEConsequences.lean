module

public import PESharpChanges

public section
noncomputable section

/-! # Consequences of the common parameter choices -/

/-! ## One threshold constant for observed outputs and changes of both sources -/

section

open Classical Finset

namespace PolylogExtractors.Headline

theorem constructions :
    ∃ A, 1 ≤ A ∧ JointSeed A ∧ JointCells.Construction A ∧
      JointChanges.Construction A ∧ JointChanges.Bounds A := by
  obtain ⟨A,h,s,c⟩ := cells
  exact ⟨A,h,s,c,JointChanges.construction s Tilt.lastBit
    (fun kit => JointChanges.adequate (A := A) kit.J kit.C), JointChanges.bounds⟩

end PolylogExtractors.Headline

end

namespace PolylogExtractors.Results

open Classical Finset

theorem profile :
    ∃ A, 1 ≤ A ∧ JointCells.ErrorProfileAt A := by
  obtain ⟨A, hA, _, _, _, curve⟩ := Maximum.lengths
  exact ⟨A, hA, JointCells.minimax_of curve⟩

open Maximum Harvest Harvest.Scale in
theorem hierarchy :
    ∀ d a : ℕ, 1 ≤ d → 1 ≤ a →
    ∃ K C n₀ : ℕ, 1 ≤ K ∧ 1 ≤ C ∧
      (∀ n : ℕ, n₀ ≤ n → price C K * scale n ^ power d a ≤ n) ∧
      ∀ m : Mode,
        Construct (fun i : Instance d a K C => i.n)
          (fun i => i.goal.length m i.goal.r) (fun i => i.goal.data)
          (fun i F => withError i.goal m F ∧ Predicates i.goal m F ∧
            CircuitBound d a i.goal m F) := by
  intro d a hd ha
  obtain ⟨A, _, h, _, _⟩ := Harvest.result
  exact Harvest.Scale.hierarchy h hd ha

theorem cut :
    ∃ A, 1 ≤ A ∧ Harvest.Views A := by
  obtain ⟨A, h, _, _, v⟩ := Harvest.result
  exact ⟨A, h, v⟩

open Harvest.Scale in
/-- The cut construction together with the sequential-source length bound. -/
theorem space :
  (∃ E, 1 ≤ E ∧ Harvest.Views E) ∧ ∀ {C n s K : ℕ} (A : ℕ) (_ : 1 ≤ C) (_ : 2 ≤ n) (_ : K ≤ n)
    (_ : cost C n ≤ K+1-2*delay n s (bits n)-cost C n),
    let k := K+1-2*delay n s (bits n)-cost C n
    Admit A C (view n k (cost C n) (bits n)) ∧
    k + cost C n + 2*delay n s (bits n) - 1 = K ∧
    K ≤ (k-(2*bits n+2)) + 2*s + (2*C+13)*scale n ^ 6 :=
  ⟨cut, @Harvest.Scale.generator_window⟩

open Harvest.Scale in
theorem programs :
  (∃ E, 1 ≤ E ∧ Harvest.Views E) ∧ ∀ {C : ℕ} (A : ℕ) (_ : 1 ≤ C),
    ∃ n₀, ∀ n : ℕ, n₀ ≤ n →
      Admit A C (view n (cost C n) (cost C n) (bits n)) ∧
        (2:ℕ)^(n-2*cost C n-bits n-3) * 2^(cost C n+cost C n+bits n+3) ≤ 2^n :=
  ⟨cut, @Harvest.Scale.branch_window⟩

open Harvest.Scale in
theorem rate :
  (∃ E, 1 ≤ E ∧ Harvest.Views E) ∧ ∀ (A : ℕ) {C U : ℕ} (_ : 1 ≤ C) (_ : 1 ≤ U),
    ∃ q v n₀ : ℕ, 1 ≤ q ∧ 1 ≤ v ∧ ∀ n s K : ℕ, n₀ ≤ n → n ≤ U*(K-2*s) →
      let k := n/q
      let b := n/v
      Admit A C (view n k k b) ∧
        k+k+2*delay n s b-1 ≤ K ∧ b ≤ k-(2*b+2) :=
  ⟨cut, @Harvest.Scale.linear_window⟩

theorem product :
    ∀ {n ρ P T h : ℕ} {F : Word n → Word n → ℝ} (_ : ProductTest F ρ P T) (_ : 1 ≤ P) (_ : T*P ≤ h),
    EntryRank F (2^(196*(ρ+1)*h)) (1/(2:ℝ)^h) ∧ Lift.Profile F h (196*(ρ+1)) := by
  intro n ρ P T h F hf hp hk
  exact ⟨Lift.Weighted.pointwise hf hp hk, ProductTest.profile hf hp hk⟩

theorem directions :
    LinearDirections ∧ Directions.PairDirections := by
  have h := linearDirections_of_dimensionExpansion Grid.expansion
  exact ⟨h, Directions.extend_pairs h⟩

theorem rounding :
    ∃ A, 1 ≤ A ∧ JointChanges.Construction A ∧ JointChanges.Bounds A := by
  obtain ⟨A, h, _, _, c, bound⟩ := Headline.constructions
  exact ⟨A, h, c, bound⟩

private theorem emptyRead (n u ρ : ℕ) : Observed (fun (_ _ : Word n) => (0 : Word u)) ρ := by
  intro i
  let c := sign ((0 : Word u) = i)
  refine ⟨fun x y => by by_cases h : (0 : Word u) = i <;> simp [sign,h],
    Unit,inferInstance,fun _ => 1,
    fun _ => Matrix.vecMulVec (fun _ : Word n => (c:ℂ)) (fun _ : Word n => (1:ℂ)),
    fun _ => zero_le_one,by simp,fun _ => ?_,?_⟩
  · exact (Matrix.rank_vecMulVec_le _ _).trans (Nat.one_le_pow _ _ (by decide))
  intro x y
  simp [Matrix.vecMulVec,c]

private theorem coset {n : ℕ} {s : Finset (Word n)}
    {V : Submodule (ZMod 2) (Word n)} {a : Word n}
    (h : ∀ x, x ∈ s ↔ x - a ∈ V) {y : Word n} (hy : y ∈ V)
    (G : Word n → ℝ) :
    (∑ x, flat s x * G (x+y)) = ∑ x, flat s x * G x := by
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight y) (fun x => flat s x * G x))
  apply sum_congr rfl
  intro x _
  have e : x+y ∈ s ↔ x ∈ s := by
    rw [h,h,add_sub_right_comm]
    exact ⟨fun b => by simpa using V.sub_mem b hy, fun b => V.add_mem b hy⟩
  by_cases b : x ∈ s <;> simp [flat,e,b]

theorem affineSource :
    ∃ A C : ℕ, 1 ≤ A ∧ 1 ≤ C ∧
    Construct (fun i : Maximum.Cases A C .sum => i.val.n)
      (fun i => i.val.length .sum i.val.r)
      (fun i => i.val.data) (fun i F =>
        let p := i.val
        p.u+p.r+24 ≤ p.small ∧ Maximum.withError p .sum F ∧
        ∀ (s : Finset (Word p.n)) (V : Submodule (ZMod 2) (Word p.n)) (a : Word p.n),
          (∀ x, x ∈ s ↔ x - a ∈ V) → 2^p.k₁ ≤ s.card → 2^p.k₂ ≤ s.card →
          ∀ ε : ℝ, 0 ≤ ε → (2:ℝ)^(p.r+2)*ε^2 = 1 →
          ∀ T : Word (p.length .sum p.r) → ℝ, (∀ z, 0 ≤ T z ∧ T z ≤ 1) →
          (∑ x, flat s x * T (F (x,0))) - avg T ≤ ε) := by
  obtain ⟨A,hA,_,_,⟨C,hC,ord⟩,_⟩ := Maximum.lengths
  obtain ⟨F,valid,run⟩ := ord .sum
  refine ⟨A,C,hA,hC,F,?_,run⟩
  intro i
  obtain ⟨bound,extract⟩ := valid i
  refine ⟨bound,extract,?_⟩
  intro s V a hs ks kt ε ne he T hT
  let t := s.map (Equiv.subRight a).toEmbedding
  have v : Source (flat t) i.val.k₂ := from_flat (by simpa only [t,card_map] using kt)
  have u := from_flat ks
  let f := fun x => T (F i (x,0)) - avg T
  have z : (∑ x, flat s x * T (F i (x,0))) - avg T = ∑ x, flat s x * f x := by
    simp only [f,mul_sub,sum_sub_distrib,← sum_mul,u.2.1,one_mul]
  have p := (extract ε ne he (flat s) (flat t) (fun _ _ => 0) u v
    (emptyRead _ _ _)).1
  refine z.trans_le (le_trans ?_ ((TV.bounded (T:=fun _ => T) (fun _ => hT)).trans p))
  unfold TV.score
  simp only [mul_one,read,cond]
  rw [sum_comm]
  conv_lhs => rw [← one_mul (∑ x, flat s x * f x), ← v.2.1, sum_mul]
  apply le_of_eq
  apply sum_congr rfl
  intro y _
  by_cases e : y ∈ t
  · have hy : y ∈ V := by
      obtain ⟨x,hx,rfl⟩ := mem_map.mp e
      exact (hs x).mp hx
    rw [← coset hs hy f,mul_sum]
    exact sum_congr rfl fun x _ => by
      unfold f; rw [mul_comm (flat t y) (flat s x * _),mul_right_comm]
  · simp [flat,e]

end PolylogExtractors.Results
