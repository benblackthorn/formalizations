module

public import PEExpandedBlocked

public section
noncomputable section

/-! # Realizing the reserved assignment in a single column -/

section

namespace PolylogExtractors.Expanded
open Classical Finset

open Labels

/-- On the chosen subset, use the assigned tests. Elsewhere use one fixed
    joint label and accept the whole column image for the reserved tuple. -/
theorem reserve_rows {X Y Z A : Type} [Fintype Y] [Nonempty Y] [Fintype Z] [DecidableEq Z]
    {u : ℕ} {c s : Finset X} (hc : c ⊆ s) (G : Y → X → Z) {ρ r : ℝ}
    (hG : ∀ y, ((s.image (G y)).card : ℝ) / Fintype.card Z ≤ ρ)
    (i₀ : A) (d : X → Word u × {i // i ≠ i₀})
    (hd : c.card * r ≤ avg (fun y => ∑ x ∈ c,
      (test c (G y) d (d x) (G y x) - avg (test c (G y) d (d x))))) :
    ∃ (f : X → Word u × A) (T : Y → Word u × A → Z → ℝ),
      (∀ y i z, 0 ≤ T y i z ∧ T y i z ≤ 1) ∧
      (s.card - (c.card : ℝ)) * (1-ρ) + c.card * r ≤
        avg (fun y => ∑ x ∈ s, (T y (f x) (G y x) - avg (T y (f x)))) := by
  let f (x : X) := if x ∈ c then ((d x).1,(d x).2.val) else (0,i₀)
  let R (y : Y) (z : Z) := if z ∈ s.image (G y) then (1:ℝ) else 0
  let T (y : Y) (i : Word u × A) :=
    if h : i.2 ≠ i₀ then test c (G y) d (i.1,⟨i.2,h⟩) else R y
  refine ⟨f,T,?_,?_⟩
  · intro y i z
    unfold T
    split
    · exact test_bounds _ _ _ _ _
    · unfold R
      split <;> simp
  refine le_trans (add_le_add le_rfl hd) ?_
  rw [← Avg.const (X := Y) ((s.card - (c.card:ℝ)) * (1-ρ)), ← Avg.add]
  refine Avg.mono fun y => ?_
  rw [← sum_sdiff hc, ← Nat.cast_sub (card_le_card hc), ← card_sdiff_of_subset hc,
    ← nsmul_eq_mul, ← sum_const]
  refine add_le_add (sum_le_sum ?_) (le_of_eq (sum_congr rfl ?_))
  · intro x hx
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hx
    have e : R y (G y x) = 1 := ite_eq_left (mem_image.mpr ⟨x,hs,rfl⟩)
    have hR : avg (R y) ≤ ρ := by
      simp only [avg, R, sum_boole, filter_mem_eq_inter, univ_inter]
      exact hG y
    simp only [f, ite_eq_right hn, T, dite_eq_right (not_not.mpr rfl), e]
    exact sub_le_sub_left hR _
  · intro x hx
    simp only [f, ite_eq_left hx, T, dite_eq_left (d x).2.property]

/-- Removing the same tuple at every observation value multiplies the
    integral block size by the number of observations, even for b = 1. -/
theorem reserved_rows : ReservedRows := by
  intro mode n k t l u b _ hk ht hb F hm K M J H θ ε B p fit
  obtain ⟨s,hs⟩ := Labels.word_support hk
  have hs' : (s.card:ℝ) = K := by rw [hs]; simp [K]
  have hB : 0 < B := by unfold B ε; positivity
  have hM : 0 < letters mode F := by omega
  have hpos : 0 < M := by unfold M; positivity
  have hj : 1 < letters mode F ^ t := Nat.one_lt_pow (Nat.ne_of_gt ht) hm
  have factor : H = (2:ℝ)^u * (M^t - 1) := by unfold H J; rw [mul_sub, mul_one]
  have hH : 0 < H := by
    rw [factor]
    exact mul_pos (by positivity) (sub_pos.mpr (by unfold M; exact_mod_cast hj))
  let i₀ : Fin t → Fin (letters mode F) := fun _ => ⟨0,hM⟩
  let I := Word u × {i // i ≠ i₀}
  have hI : (Fintype.card I:ℝ) = H := by
    rw [Fintype.card_prod, TV.card, show Fintype.card {i // i ≠ i₀} = _ from
      Fintype.card_subtype_compl (fun i => i = i₀), Fintype.card_subtype_eq,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul,
      Nat.cast_sub hj.le, Nat.cast_pow, Nat.cast_pow, Nat.cast_one, factor]
    norm_num [M]
  obtain ⟨w,hw⟩ := Tail.block_integral b _ t hb ht hm
  have count : ((2^u * w : ℕ):ℝ) = B*M*H := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hw, factor]
    exact mul_left_comm _ _ _
  have enough : ((2^u * w : ℕ):ℝ) ≤ s.card := by
    rw [count,hs']
    exact le_trans (mul_le_mul_of_nonneg_left
      (show H ≤ J from sub_le_self _ (by positivity)) (by positivity)) fit
  obtain ⟨c,hc,ec⟩ := exists_subset_card_eq (show 2^u * w ≤ s.card by exact_mod_cast enough)
  have mass : (c.card:ℝ) = B*M*H := by rw [ec,count]
  obtain ⟨d,hd⟩ := Labels.column_assignment mode F I hI hH hB mass
  let G := fun y x => F (read mode x y)
  have hG : ∀ y, ((s.image (G y)).card:ℝ) / Fintype.card (Word l) ≤ θ := by
    intro y
    rw [TV.card_real]
    exact div_le_div_of_nonneg_right (by unfold M; exact_mod_cast Labels.small mode F s y)
      (by positivity)
  obtain ⟨f,T,hT,hscore⟩ := reserve_rows hc G hG i₀ d hd
  have hp : (s.card:ℝ)*p = c.card := by
    unfold p
    rw [hs', mul_div_cancel₀ _ (by unfold K; positivity), mass]
  have ratio : H / (c.card:ℝ) = 1/(B*M) := by
    rw [mass]
    field_simp
  refine Expanded.report_score (mode := mode) (F := F) f T hT hs (le_trans ?_ hscore)
  rw [mul_add, ← mul_assoc _ p, hp, ratio]
  exact le_of_eq (by ring)

end PolylogExtractors.Expanded

end

/-! ## Optimality and rounding from a uniform disclosed column -/

section

namespace PolylogExtractors.Expanded
open Classical Finset ListCase

open JointChanges (Prepared)
variable {v : ListCase} {c n l m t : ℕ} {mode : Mode}
variable {F : Word v.n × Word v.n → Word l}

theorem Protected.impossible (h : Prepared v c) (b : Protected v mode F) (labels : RandomRows)
    (j : ℕ) (d : j ≤ 1) (m : l = v.m+1+j)
    (g : v.first ∨ fullColumn mode F ∨ 1 ≤ j) : False := by
  let M := (letters mode F:ℝ)
  let ρ := M/2^l
  obtain ⟨a,r,mp⟩ := b.column_bounds h (by omega)
  have f : M = 2^l*ρ := (mul_div_cancel₀ _ (by positivity : (2:ℝ)^l ≠ 0)).symm
  have e : v.first ∨ ρ = 1 ∨ 1 ≤ j := by
    rcases g with w|w|w
    · exact .inl w
    · exact .inr (.inl ((div_eq_one_iff_eq (by positivity : (2:ℝ)^l ≠ 0)).mpr
        (column_surj w)))
    exact .inr (.inr w)
  apply (b.mean_lower h labels (by omega) a r mp).not_ge
  change 2^v.effective/M^(v.t+1) ≤ (1/(8*v.eps^2))/ρ^(v.cutoff+1)
  rw [f,m]
  exact h.label_scale a r j e

theorem Protected.column_bound (h : Prepared v c) (b : Protected v mode F) (labels : RandomRows)
    (q : v.first ∨ fullColumn mode F) : l ≤ v.m := by
  by_contra! k
  obtain ⟨F',w,a⟩ := b.shorten (show v.m+1 ≤ l from k)
  exact w.impossible h labels 0 (by decide) rfl (q.imp_right (fun t => Or.inl (a t)))

theorem Protected.converse_of_labels (h : Prepared v c) (b : Protected v mode F)
    (labels : RandomRows)
    (reserved : ReservedRows) :
    l ≤ v.m+1 ∧ (v.first ∨ v.blocked ∨ fullColumn mode F → l ≤ v.m) := by
  constructor
  · by_contra! k
    obtain ⟨F',w,_⟩ := b.shorten (show v.m+2 ≤ l from k)
    exact w.impossible h labels 1 le_rfl rfl (Or.inr (Or.inr le_rfl))
  rintro (z|z|z)
  · exact b.column_bound h labels (.inl z)
  · by_contra! k
    obtain ⟨F',w,_⟩ := b.shorten (show v.m+1 ≤ l from k)
    exact w.blocked_contra h labels reserved z
  exact b.column_bound h labels (.inr z)

/-- The two converse tests, including the full-column obstruction. -/
theorem Protected.converse (h : Prepared v c) (b : Protected v mode F) :
    l ≤ v.m+1 ∧ (v.first ∨ v.blocked ∨ fullColumn mode F → l ≤ v.m) :=
  b.converse_of_labels h random_rows reserved_rows

/-- Optimality for the short lists specified in Theorem 1.3. -/
theorem Protected.few (h : Prepared v c) (b : Protected v mode F)
    (g : v.t = 1 ∨ (2 ≤ v.b ∧ v.t ≤ 2^v.b)) : l ≤ v.m := by
  apply (b.converse h).2
  left
  apply h.first_of_few
  unfold cutoff
  split
  · omega
  rcases g with e|e
  · rw [e]
    exact Nat.one_le_pow _ _ (by decide)
  exact e.2

end PolylogExtractors.Expanded

end

/-! ## Row observations and constant maps are admissible on every part -/

section

namespace PolylogExtractors.Expanded
open Classical Finset PolylogExtractors.Dense Dense.Binary

variable {γ : ℝ} {R D n u t w : ℕ}

theorem row (c : Word n → Word t) (a : Word n → Word u) :
    OnParts c (fun x _ => a x) w := by
  intro i z
  refine ⟨Unit,inferInstance,fun _ => 1,fun _ x => if a x = z then 1 else 0,
    fun _ _ => 1,?_,?_,?_,?_⟩
  · simpa using (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=w))
  · intro _ x
    by_cases h : a x = z <;> simp [h]
  · intro _ _
    simp
  intro x y _
  by_cases h : a x = z <;> simp [h]

theorem constant (v : View) (y₀ : Word n) (S : Set (Word n)) :
    Dense.Seed.RationalOn v D S (fun _ => y₀) := by
  refine ⟨⟨Polynomial.C (Dense.Seed.embed v y₀),1,one_ne_zero⟩,?_,?_⟩
  · simp [RatTest.Term.Deg]
  intro y _
  simp [RatTest.Term.Regular,RatTest.Term.val]

end PolylogExtractors.Expanded

end

/-! ## The column obstruction for arbitrary choices of field -/

section

open Classical Finset
namespace PolylogExtractors.Coordinates

open PolylogExtractors.Dense Dense.Binary

theorem robust.column {γ : ℝ} {V : ℕ → View} {D l : ℕ} {v : ListCase}
    {F : Word v.n × Word v.n → Word l} (h : robust γ V D v F) (g : γ ≤ 1/2) :
    Expanded.Protected v .sum F := by
  intro p hp a f y₀
  have hq : Source (flat (univ : Finset (Word v.n))) v.n := from_flat (by rw [card_univ,TV.card])
  have hn : (1/2+γ)*v.n ≤ (v.n:ℝ) := mul_le_of_le_one_left (by positivity) (by linarith)
  exact h v.n hn p _ hp hq (fun _ => 0) (fun x _ => a x) (Expanded.row _ a)
    f (fun _ _ => y₀) (fun _ _ => Expanded.constant _ _ _)

/-- It suffices to withstand row observations and changes sending the disclosed
input to one fixed word. This form is independent of any field coordinates. -/
theorem column_bounds :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ v, Expanded.valid B v → ∀ l, ∀ F : Word v.n × Word v.n → Word l,
    Expanded.Protected v .sum F →
      l ≤ v.m+1 ∧ (v.first ∨ v.blocked ∨ v.onto .sum F → l ≤ v.m) ∧
        (v.t = 1 ∨ 2 ≤ v.b ∧ v.t ≤ 2^v.b → l ≤ v.m) := by
  obtain ⟨B,C,R,G,hb,_,w⟩ :=
    Expanded.Cost.supply (by norm_num : (0:ℝ) < 1/4) (show 1 ≤ 1 from le_rfl) 1
  refine ⟨B,hb,?_⟩
  intro v hv l F s
  have u : JointChanges.Prepared v C := (w v hv).setup
  have t := s.converse u
  refine ⟨t.1,?_,s.few u⟩
  rintro (e|e|e)
  · exact t.2 (.inl e)
  · exact t.2 (.inr (.inl e))
  refine t.2 (.inr (.inr ⟨0,?_⟩))
  simpa [read] using (show Function.Surjective (fun z => F (z,0)) from e)

theorem dense_bounds {γ : ℝ} (g : γ ≤ 1/2) (D : ℕ) : bounds γ D := by
  obtain ⟨B,p,t⟩ := column_bounds
  exact ⟨B,p,fun v hv _ l F s => t v hv l F (s.column g)⟩

end PolylogExtractors.Coordinates

end

/-! ## Sharp dense-input lengths in public field coordinates -/

section

open Classical Finset
namespace PolylogExtractors.Coordinates

theorem dense_lists {γ : ℝ} {D : ℕ} (h : 0 < γ) (g : γ < 1/2) (hd : 1 ≤ D) :
    construction γ D ∧ bounds γ D :=
  ⟨dense_changes h hd,dense_bounds g.le D⟩

end PolylogExtractors.Coordinates

end

/-! ## The field polynomial used to prescribe a key -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Salt
open Tower
variable {j n : ℕ}

/-- A local n-bit data word paired with a field-valued pad. -/
abbrev Piece (n j : ℕ) := Word n × K j
/-- Three field elements specifying an evaluation point, additive offset and multiplier. -/
abbrev Draw (j : ℕ) := K j × K j × K j

/-- Replace zero by one, leaving every nonzero field element unchanged. -/
@[expose] def nz (c : K j) := if c = 0 then 1 else c

theorem ne (c : K j) : nz c ≠ 0 := by
  by_cases h : c = 0 <;> simp [nz,h]

/-- Evaluate the polynomial whose first coefficients are both pads followed by the concatenated
data. -/
@[expose] def eval (X Y : Piece n j) (c : K j) :=
  X.2 + Y.2 * c + point (Fin.append X.1 Y.1) c * c^2

/-- Affinely transform the polynomial evaluation after making the point and multiplier nonzero. -/
@[expose] def read (X Y : Piece n j) (w : Draw j) :=
  w.2.1 + nz w.2.2 * eval X Y (nz w.1)

/-- Solve for the right pad that produces the prescribed field value. -/
@[expose] def undo (X : Piece n j) (y : Word n) (w : Draw j) (t : K j) :=
  let c := nz w.1
  ((nz w.2.2)⁻¹ * (t + w.2.1) + X.2 + point (Fin.append X.1 y) c * c^2) * c⁻¹

theorem cancel (x y : K j) : x + y + y = x := by
  rw [add_assoc,ZModModule.add_self,add_zero]

theorem restored (X : Piece n j) (y : Word n) (w : Draw j) (t : K j) :
    read X (y,undo X y w t) w = t := by
  simp only [read,undo,eval,inv_mul_cancel_right₀ (ne w.1)]
  rw [add_assoc X.2,cancel,add_comm X.2,cancel,mul_inv_cancel_left₀ (ne _),
    add_comm w.2.1,cancel]

theorem solved (X Y : Piece n j) (w : Draw j) :
    undo X Y.1 w (read X Y w) = Y.2 := by
  simp only [read,undo,eval]
  rw [add_comm w.2.1,cancel,inv_mul_cancel_left₀ (ne _)]
  rw [add_right_comm (_+_) _ X.2,cancel,add_comm X.2,cancel,mul_inv_cancel_right₀ (ne _)]

end Salt

end PolylogExtractors.SplitState

end
