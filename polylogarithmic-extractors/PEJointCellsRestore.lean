module

public import PEJointCellsScale
public import PEMaxRows
public import PESeedLaw

public section
noncomputable section

open PolylogExtractors.Cuts renaming State → LowPart

/-! # Strong hashing for bounded weights on a support -/

section

open Classical

namespace PolylogExtractors

namespace Experiment

open Finset ListCase

variable {n d m j k s : ℕ}

variable {A : Type} [Fintype A]

/-- Sum of absolute deviations from equal mass on all output words. -/
@[expose] def deviation (p : A → ℝ) (f : A → Word d) :=
  ∑ z, |marginalLaw p f z - (∑ x, p x) / 2^d|

theorem deviation_nn (p : A → ℝ) (f : A → Word d) : 0 ≤ deviation p f :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem support_source (X : A → Word n) (i : Function.Injective X)
    {p : A → ℝ} (b : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (l : (2:ℝ)^k ≤ ∑ x, p x) :
    Source (marginalLaw (fun x => p x / ∑ x, p x) X) k := by
  have g := lt_of_lt_of_le (by positivity) l
  refine ⟨Net.marg_pos (fun x => div_nonneg (b x).1 g.le) X,?_,?_⟩
  · rw [Net.marg_sum,← sum_div,div_self g.ne']
  intro y
  by_cases h : ∃ x, X x = y
  · obtain ⟨x,rfl⟩ := h
    simp only [marginalLaw,i.eq_iff,sum_ite_eq',mem_univ,↓reduceIte]
    exact (div_le_div_of_nonneg_right (b x).2 g.le).trans
      (one_div_le_one_div_of_le (by positivity) l)
  push Not at h
  simp [marginalLaw,h]

theorem collect {R : Type} [DecidableEq R] (p : A → ℝ) (f : A → R) (z : R) :
    marginalLaw p f z = ∑ x, if f x = z then p x else 0 := by
  apply sum_congr rfl
  intro x _
  split_ifs <;> rfl

theorem push_ratio (p : A → ℝ) (X : A → Word n) (f : Word n → Word d) (z : Word d) :
    marginalLaw (marginalLaw (fun x => p x / ∑ x, p x) X) f z =
      marginalLaw p (f ∘ X) z / ∑ x, p x := by
  have t := Compression.moved (fun x => p x / ∑ x, p x) X
    (fun y => if f y = z then 1 else 0)
  simpa only [collect,Function.comp_apply,mul_ite,mul_one,mul_zero,sum_div,ite_div,
    zero_div] using t.symm

theorem full_deviation {u : ℕ} (X : A → Word n) (i : Function.Injective X)
    {E : Word s → Word n → Word d} (h : Strong E k u)
    {p : A → ℝ} (b : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (l : (2:ℝ)^k ≤ ∑ x, p x) :
    (∑ t : Word s, 1/2^s * deviation p (E t ∘ X)) ≤ 2*(1/2^u)*(∑ x, p x) := by
  have o := lt_of_lt_of_le (by positivity) l
  let μ := marginalLaw (fun x => p x / ∑ x, p x) X
  have a : Source μ k := support_source X i b l
  have m := h.2 μ a
  have e (t z) :
      |TV.gap (fair s) μ (fun _ _ => 1) (fun t _ => t) E t z| * (∑ x, p x) =
        1/2^s * |marginalLaw p (E t ∘ X) z - (∑ x, p x)/2^d| := by
    rw [Compression.gap a,fair,abs_mul,abs_of_pos (by positivity),mul_assoc]
    have v := push_ratio p X (E t) z
    rw [show marginalLaw μ (E t) z = _ from v,← abs_of_pos o,← abs_mul]
    simp only [abs_of_pos o]
    rw [sub_mul,div_mul_cancel₀ _ o.ne']
    ring_nf
  change (∑ t, ∑ z, |TV.gap (fair s) μ (fun _ _ => 1) (fun t _ => t) E t z|)/2 ≤ _ at m
  rw [div_le_iff₀ (by norm_num),mul_comm _ (2:ℝ)] at m
  apply le_trans _ (mul_le_mul_of_nonneg_right m o.le)
  simp only [sum_mul,e]
  simp only [deviation,mul_sum,le_refl]
end Experiment
end PolylogExtractors

end

/-! ## Reading the second part of a concatenation -/

section

open Classical

namespace PolylogExtractors.Readout

open Finset

/-- The second seed occupies the window immediately after the first. -/
theorem window_append_right {e s : ℕ} (i : Word e) (r : Word s) :
    window s e (Fin.append i r) = r := by
  funext j
  exact (Window.get (Fin.append i r) (Fin.natAdd e j)).trans (Fin.append_right _ _ j)

end PolylogExtractors.Readout

end

/-! ## Seed layout and output ordering for the staggered read -/

section

namespace PolylogExtractors.Stagger

/-- Two consecutive words, in the order used by the bit program. -/
@[expose] def pieces (n m : ℕ) : Word (n+m) ≃ Word n × Word m where
  toFun z := (window n 0 z, window m n z)
  invFun v := Fin.append v.1 v.2
  left_inv := by
    intro z
    obtain ⟨⟨x,y⟩,rfl⟩ := (Fin.appendEquiv n m).surjective z
    change Fin.append (window n 0 (Fin.append x y)) (window m n (Fin.append x y)) =
      Fin.append x y
    rw [Lengths.appended, Readout.window_append_right]
  right_inv := by
    intro v
    dsimp only
    rw [Lengths.appended, Readout.window_append_right]

/-- Identify a 12-bit word with its numerical coarse offset. -/
@[expose] def oneHigh : Word 12 ≃ High where
  toFun w := ⟨number w,Place.number_bound w⟩
  invFun i := Place.word 12 i.val
  left_inv := Place.word_number
  right_inv := by
    intro i
    apply Fin.ext
    exact (Place.number_word _ _).trans (Nat.mod_eq_of_lt i.isLt)

/-- Decode one 12-bit coarse offset for each of the `r` rows. -/
@[expose] def highParts (r : ℕ) : Word (r*12) ≃ (Fin r → High) :=
  (Walk.splitWords r 12).trans (Equiv.arrowCongr (Equiv.refl _) oneHigh)

/-- Total seed length for coarse offsets, walk coins and the shared hash. -/
@[expose] def tableBits (r d : ℕ) := (r*12+d)+hashBits r

/-- Split the seed into row offsets, walk coins and a common hash seed. -/
@[expose] def layout (r d : ℕ) :
    Word (tableBits r d) ≃ Deck r d × Word (hashBits r) :=
  (pieces _ _).trans (Equiv.prodCongr
    ((pieces _ _).trans (Equiv.prodCongr (highParts r) (Equiv.refl _))) (Equiv.refl _))

variable {r l d : ℕ} (M : ℕ) (pick : Word d → Fin r → LowPart l)

/-- Realize the M columns at the chosen offsets, with a single common hash seed. -/
@[expose] def tableRead (z : Word (tableBits r d)) (x : Table r l M) : Word (M*(r*128)) :=
  let v := layout r d z
  Strip.pack fun t => hashColumn r v.2 ((tableDraw M pick).column t (x,v.1))

theorem tableRead_add (z : Word (tableBits r d)) (x y : Table r l M) :
    tableRead M pick z (x+y) = tableRead M pick z x + tableRead M pick z y := by
  let v := layout r d z
  let a := tableDraw M pick
  have e (t : Fin M) :
      a.column t (x+y,v.1) = a.column t (x,v.1) + a.column t (y,v.1) := rfl
  change Strip.pack (fun t => hashColumn r v.2 (a.column t (x+y,v.1))) = _
  simp_rw [e, hashColumn_add]
  rfl

end PolylogExtractors.Stagger

end

/-! ## Fixed-length encodings in program output order -/

section

open Classical
namespace PolylogExtractors.JointCells

variable {p : CellCase}

/-- Reindex words along an equality of lengths without changing any bits. -/
@[expose] def sameBits {d l : ℕ} (e : d = l) : Word d ≃ Word l where
  toFun := Strip.relabel e
  invFun := Strip.relabel e.symm
  left_inv := by subst l; exact fun _ => rfl
  right_inv := by subst l; exact fun _ => rfl

/-- Key followed by both short reads and both long reads, right input first. -/
abbrev PairFields (d g a b : ℕ) := Word d × Word g × Word g × Word b × Word a
/-- Key and the short and long reads of the summed input. -/
abbrev SumFields (d g a : ℕ) := Word d × Word g × Word a

/-- Group each input's short and long reads together, placing the left input first. -/
@[expose] def reorder (d g a b : ℕ) :
    PairFields d g a b ≃ Word d × Word g × Word a × Word g × Word b where
  toFun := fun i => (i.1,i.2.2.1,i.2.2.2.2,i.2.1,i.2.2.2.1)
  invFun := fun i => (i.1,i.2.2.2.1,i.2.1,i.2.2.2.2,i.2.2.1)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Concatenate the key and both inputs' grouped reads into the prescribed pair output. -/
@[expose] def packPair {d g a b : ℕ} (h : d+(g+(a+(g+b))) = p.length .pair p.r) :
    PairFields d g a b ≃ Answer p .pair :=
  (reorder d g a b).trans <|
    ((Equiv.refl _).prodCongr <| ((Equiv.refl _).prodCongr <|
      ((Equiv.refl _).prodCongr (Fin.appendEquiv g b)).trans (Fin.appendEquiv a (g+b))).trans
      (Fin.appendEquiv g (a+(g+b)))).trans
        ((Fin.appendEquiv d _).trans (sameBits h))

/-- Concatenate the key and both reads into the prescribed sum output. -/
@[expose] def packSum {d g a : ℕ} (h : d+(g+a) = p.length .sum p.r) :
    SumFields d g a ≃ Answer p .sum :=
  ((Equiv.refl _).prodCongr (Fin.appendEquiv g a)).trans
    ((Fin.appendEquiv d _).trans (sameBits h))

theorem key_avg {s e : ℕ} (F : Word (s+e) → ℝ) :
    avg F = avg fun a : Word s => avg fun b : Word e => F (Fin.append a b) := by
  rw [← Avg.reindex (Stagger.pieces s e).symm F,Avg.product]
  rfl

theorem pack_pair_avg {s e g a b : ℕ}
    (len : s+e+(g+(a+(g+b))) = p.length .pair p.r) (F : Answer p .pair → ℝ) :
    avg F = avg fun σ : Word s => avg fun τ : Word e => avg fun v => avg fun c =>
      avg fun w => avg fun z => F (packPair len (Fin.append σ τ,v,c,w,z)) := by
  rw [← Avg.reindex (packPair len) F,Avg.product,key_avg]
  simp only [Avg.product]

theorem pack_sum_avg {s e g a : ℕ}
    (len : s+e+(g+a) = p.length .sum p.r) (F : Answer p .sum → ℝ) :
    avg F = avg fun σ : Word s => avg fun τ : Word e => avg fun c =>
      avg fun z => F (packSum len (Fin.append σ τ,c,z)) := by
  rw [← Avg.reindex (packSum len) F,Avg.product,key_avg]
  simp only [Avg.product]

end PolylogExtractors.JointCells

end

/-! ## One-sided tests for the short and long seeded reads -/

section

open Classical Finset
namespace PolylogExtractors.JointCells

variable {n h m s u r : ℕ} {X Y Z : Type} [Fintype X] [Nonempty X]
  [Fintype Y] [Nonempty Y] [Fintype Z] [Nonempty Z]
  {E : Word s → Word n → Word m}

theorem led {a b : X → ℝ} {c : ℝ}
    (e : ∀ x, a x ≤ b x + c) : avg a ≤ avg b + c :=
  (Avg.mono e).trans_eq (by rw [Avg.add,Avg.const])

omit [Nonempty X] [Nonempty Y] [Nonempty Z] in
theorem shift (F : X → Y → Z → ℝ) :
    (avg fun x => avg fun y => avg (F x y)) =
    avg (fun z => avg fun x => avg fun y => F x y z) := by
  rw [Avg.interchange (fun z x => avg fun y => F x y z)]
  exact Avg.cong fun x => Avg.interchange (F x)

omit [Nonempty X] [Nonempty Y] [Nonempty Z] in
theorem rotate (F : X → Y → Z → ℝ) :
    (avg fun x => avg fun y => avg (F x y)) =
    avg (fun y => avg fun z => avg fun x => F x y z) := by
  rw [Avg.interchange]
  exact Avg.cong fun y => Avg.interchange _

theorem test_tag (g : uniformError E h r) (e : h ≤ n-u-r)
    (A : Word n → Word u) (T : Word u → Word s → Word m → ℝ)
    (b : ∀ i a z, 0 ≤ T i a z ∧ T i a z ≤ 1) :
    avg (fun a => avg fun x => T (A x) a (E a x)) ≤
      avg (fun a => avg fun x => avg (T (A x) a)) + 2 * (1/(2:ℝ)^r) := by
  have q := Tagging.classified g e A (fun i a z => 2 * T i a z - 1) (by
    intro i a z
    exact abs_le.mpr ⟨by linarith only [b i a z], by linarith only [b i a z]⟩)
  simp only [Avg.sub,Avg.cmul,Avg.const] at q
  linarith only [(abs_le.mp q).2]

theorem test_signed (g : uniformError E h r) (e : h ≤ n) (T : Word s → Word m → ℝ)
    (b : ∀ a z, |T a z| ≤ 1) :
    avg (fun a => avg fun x => T a (E a x)) ≤
      avg (fun a => avg (T a)) + 2*(1/(2:ℝ)^r) := by
  have a : 2^h ≤ (univ : Finset (Word n)).card := by
    rw [card_univ,TV.card]
    exact Nat.pow_le_pow_right (by decide) e
  have q := Tagging.strong g T b a
  have t : |avg fun a => avg fun x => T a (E a x) - avg (T a)| ≤ 2*(1/(2:ℝ)^r) := by
    have eq (a) : (avg fun x => T a (E a x) - avg (T a)) =
        (∑ x, (T a (E a x) - avg (T a))) / (univ : Finset (Word n)).card := by
      rw [avg,card_univ]
    simp_rw [eq]
    rw [Avg.div,abs_div,abs_of_pos (by positivity : (0:ℝ) < (univ : Finset (Word n)).card)]
    exact (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact q)
  simp only [Avg.sub,Avg.const] at t
  exact sub_le_iff_le_add'.mp (abs_le.mp t).2

end PolylogExtractors.JointCells

end

/-! ## The opposite key can be tested before conditioning on its value -/

section

open Classical Finset
namespace PolylogExtractors.JointCells

variable {n h m g r : ℕ} {Y : Type} [Fintype Y] [Nonempty Y]
  {Q : Word g → Word n → Word m}

theorem snapshot (q : uniformError Q h r) (room : h ≤ n-g-r)
    (κ : Word g → Equiv.Perm (Word g))
    (A : Word n → Word g) (T : Word g → Y → Word m → ℝ)
    (b : ∀ a y z, 0 ≤ T a y z ∧ T a y z ≤ 1) :
    ∃ B : Word g → ℝ, (∀ c, |B c| ≤ 1) ∧ avg B ≤ 2*(1/(2:ℝ)^r) ∧
      ∀ c y, (avg fun x => T (A x) y (Q (κ (A x) c) x) - avg (T (A x) y)) ≤ B c := by
  let S := fun a => univ.filter fun x => A x = a
  let U := fun a c y x => T a y (Q (κ a c) x) - avg (T a y)
  have arg (a c) : ∃ y, ∀ y', (∑ x ∈ S a, U a c y' x) ≤ ∑ x ∈ S a, U a c y x := by
    obtain ⟨y,_,e⟩ := exists_max_image univ (fun y => ∑ x ∈ S a, U a c y x) univ_nonempty
    exact ⟨y,fun y' => e y' (mem_univ y')⟩
  choose pick opt using arg
  let B := fun c => avg (fun x => U (A x) c (pick (A x) c) x)
  refine ⟨B,?_,?_,?_⟩
  · intro c
    refine (Avg.abs_le _).trans (Avg.le fun x => ?_)
    unfold U
    rw [abs_le]
    constructor
    · exact neg_le_sub_iff_le_add.mpr ((Avg.le (fun i => (b _ _ i).2)).trans
        (le_add_of_nonneg_left (b _ _ _).1))
    exact (sub_le_self _ (Avg.nonneg (fun i => (b _ _ i).1))).trans (b _ _ _).2
  · let V := fun a c => T a (pick a ((κ a).symm c))
    have e := test_tag q room A V (fun _ _ _ => b _ _ _)
    have z : avg B = avg fun c => avg fun x => V (A x) c (Q c x) - avg (V (A x) c) := by
      unfold B
      rw [Avg.interchange,Avg.interchange (fun c x => V (A x) c (Q c x) - avg (V (A x) c))]
      refine Avg.cong fun x => ?_
      rw [← Avg.reindex (κ (A x)) (fun c => V (A x) c (Q c x) - avg (V (A x) c))]
      simp only [V,U,Equiv.symm_apply_apply]
    rw [z]
    simp only [Avg.sub]
    exact sub_le_iff_le_add'.mpr e
  intro c y
  unfold B
  rw [avg,avg,← sum_fiberwise univ A,← sum_fiberwise univ A
    (fun x => U (A x) c (pick (A x) c) x)]
  refine div_le_div_of_nonneg_right (sum_le_sum fun a _ => ?_) (by positivity)
  refine le_trans (le_of_eq ?_) ((opt a c y).trans (le_of_eq ?_)) <;>
    refine sum_congr rfl fun x hx => ?_ <;> rw [(mem_filter.mp hx).2]

end PolylogExtractors.JointCells

end

/-! ## Restoring the observation by the best conditional test -/

section

open Classical Finset
namespace PolylogExtractors.JointCells

variable {n h m s u r : ℕ} {E : Word s → Word n → Word m}

theorem restore (g : uniformError E h r) (e : h ≤ n-u-r)
    (T : Word u → Word s → Word m → ℝ)
    (b : ∀ i a z, 0 ≤ T i a z ∧ T i a z ≤ 1) :
    ∃ B : Word n → ℝ, (∀ z, 0 ≤ B z ∧ B z ≤ 1) ∧
      ∀ i z, (avg fun a => T i a (E a z)) - (avg fun a => avg (T i a)) ≤
        B z - avg B + 2*(1/(2:ℝ)^r) := by
  let U := fun i z => (avg fun a => T i a (E a z)) - avg (fun a => avg (T i a))
  have arg (z) : ∃ i, ∀ j, U j z ≤ U i z := by
    obtain ⟨i,_,e⟩ := exists_max_image univ (fun i => U i z) univ_nonempty
    exact ⟨i,fun j => e j (mem_univ j)⟩
  choose A a using arg
  let W := fun z => U (A z) z
  have small : avg W ≤ 2*(1/(2:ℝ)^r) := by
    have t := test_tag g e A T b
    rw [Avg.interchange,Avg.interchange (fun a x => avg (T (A x) a))] at t
    exact (Avg.sub _ _).le.trans (sub_le_iff_le_add'.mpr t)
  obtain ⟨z,_,hz⟩ := exists_min_image univ W univ_nonempty
  refine ⟨fun x => W x - W z,?_,?_⟩
  · intro x
    refine ⟨sub_nonneg.mpr (hz x (mem_univ _)),?_⟩
    have v : U (A x) z ≤ W z := a z _
    have l : 0 ≤ avg fun s => T (A x) s (E s z) := Avg.nonneg (fun _ => (b _ _ _).1)
    have t : (avg fun s => T (A x) s (E s x)) ≤ 1 := Avg.le (fun _ => (b _ _ _).2)
    change U (A x) x - W z ≤ 1
    unfold U at v ⊢
    linarith only [v,l,t]
  intro i y
  refine (a y i).trans ?_
  change W y ≤ _ - _ + _
  rw [Avg.sub,Avg.const]
  linarith only [small]

end PolylogExtractors.JointCells

end
