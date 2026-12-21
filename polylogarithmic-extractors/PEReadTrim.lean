module

public import PEJointCellsSteps

public section
noncomputable section

/-! # Assemble the numerical output bits in their prescribed order -/

section

namespace PolylogExtractors.JointCells.File
open Layout

variable {X : Type} {A : ℕ} {a : Kit A} {N₀ : X → ℕ} {v : X → ℕ → ℕ}
  {p : X → CellCase} (h : File N₀ v p) (b : ∀ x, Admit a (p x))
  {u w : (x : X) → Word (p x).n}

include h

theorem pair (hu : Program N₀ v (fun x => number (u x)))
    (hw : Program N₀ v (fun x => number (w x))) :
    Program N₀ v (fun x => number ((b x).pair.run (u x,w x))) := by
  have hz := h.seed b (t := fun x => (p x).n + (p x).n) (fun _ => Nat.le_add_right _ _)
    (fun _ => le_rfl) (h.n.add h.n) (z := fun x => Fin.append (u x) (w x)) (hu.concat hw h.n)
  have hs := hz.extract h.shortBits (.const 0)
  have ht := hz.extract h.extra h.shortBits
  have hc := h.label b hs hu
  have hv := h.label b hs hw
  have h₁ := h.readTail b h.x h.fst (fun _ => min_le_left _ _) (fun i => (b i).space.x)
    ht hv hu
  have h₂ := h.readTail b h.y h.snd (fun _ => min_le_right _ _) (fun i => (b i).space.y)
    ht hc hw
  have right := hv.concat h₂ (h.key a.C)
  have full := hc.concat (h₁.concat right (h.cut a.C h.x h.fst)) (h.key a.C)
  exact (hz.concat full h.seedBits).relabel (m := fun x => (p x).length .pair (p x).r)
    (fun x => (b x).space.lengths.1)

theorem sum (hu : Program N₀ v (fun x => number (u x))) (w : (x : X) → Word (p x).n) :
    Program N₀ v (fun x => number ((b x).sum.run (u x,w x))) := by
  have hz := h.seed b (t := fun x => (p x).n) (fun _ => le_rfl)
    (fun _ => Nat.le_add_right _ _) h.n (z := u) hu
  have hs := hz.extract h.shortBits (.const 0)
  have ht := hz.extract h.extra h.shortBits
  have hc := h.label b hs hu
  have h₁ := h.readTail b h.x h.total (fun _ => min_le_left _ _) (fun i => (b i).space.x)
    ht hc hu
  exact (hz.concat (hc.concat h₁ (h.key a.C)) h.seedBits).relabel
    (m := fun x => (p x).length .sum (p x).r) (fun x => (b x).space.lengths.2)

end PolylogExtractors.JointCells.File

end

/-! ## Bounds on every numerical register on this domain -/

section

namespace PolylogExtractors.JointCells.Admit

open Layout
variable {A : ℕ} {a : Kit A} {p : CellCase}

private theorem rho_bound {n k ρ W : ℕ} (e : sufficient A n k ρ W) (l : k ≤ n) (b : 1 ≤ W) :
    ρ ≤ n := by
  refine le_trans ?_ l
  rcases e with ⟨hk,r|r⟩
  · exact (Nat.le_add_right ρ (scale n^2)).trans ((Nat.le_self_pow
      (by decide : 2 ≠ 0) _).trans ((Nat.le_mul_of_pos_left _ b).trans r))
  have f := Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left (W*(ρ+1)^2) (Nat.pow_le_pow_left l A)).trans r)
    (Nat.pow_pos hk)
  exact (Nat.le_succ ρ).trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    ((Nat.le_mul_of_pos_left _ b).trans f))

theorem bounds (h : Admit a p) :
    p.u ≤ p.n ∧ p.ρ ≤ p.n ∧ p.r ≤ p.n ∧ p.H ≤ p.n := by
  have nm : p.small ≤ p.n := (min_le_left _ _).trans h.space.x
  have t := h.space.available
  have v := lower p h.space.four
  have w := h.space.room
  have d0 := big p
  have ht : p.H ≤ p.H * d p := Nat.le_mul_of_pos_right _ (by omega)
  rw [Nat.mul_assoc 100 p.H] at w
  refine ⟨by omega,?_,by omega,by omega⟩
  refine rho_bound (h.fit p.n (Nat.le_add_right _ _)) (by omega) ?_
  have j := a.hj
  have g := h.space.four
  have y : 1 ≤ Nat.clog 2 (2*(p.H+1)) := by
    by_contra! hn
    have z := Nat.le_pow_clog (by decide : 1 < 2) (2*(p.H+1))
    rw [show Nat.clog 2 (2*(p.H+1)) = 0 by omega, pow_zero] at z
    omega
  have pos : 0 < d p := by omega
  exact Nat.mul_pos j (Nat.mul_pos (Nat.mul_pos (by omega) (by positivity)) y)

end PolylogExtractors.JointCells.Admit

end

/-! ## A single program on the numerical registers and the two supplied words -/

section

namespace PolylogExtractors.JointCells

/-- The seven parameter registers and the two input words have the same layout in both branches. -/
theorem File.of_registers {X : Type} (p : X → CellCase) (u w : (x : X) → Word (p x).n)
    (h₁ : ∀ i, (p i).k₁ ≤ (p i).n) (h₂ : ∀ i, (p i).k₂ ≤ (p i).n)
    (bounds : ∀ i, (p i).u ≤ (p i).n ∧ (p i).ρ ≤ (p i).n ∧
      (p i).r ≤ (p i).n ∧ (p i).H ≤ (p i).n) :
    let N := fun x => (p x).n
    let v := fun x => registers (((p x).args ++ [(p x).r,(p x).H]) ++
      [number (u x), number (w x)])
    File N v p ∧ Program N v (fun x => number (u x)) ∧ Program N v (fun x => number (w x)) := by
  intro N v
  have b := Bounded.self N
  have f : File N v p := by
    refine ⟨Small.reg 0 (fun _ => rfl) b, Small.reg 1 (fun _ => rfl) ?_,
      Small.reg 2 (fun _ => rfl) ?_, Small.reg 3 (fun _ => rfl) ?_,
      Small.reg 4 (fun _ => rfl) ?_, Small.reg 5 (fun _ => rfl) ?_,
      Small.reg 6 (fun _ => rfl) ?_⟩
    · exact b.of_le h₁
    · exact b.of_le h₂
    · exact b.of_le fun i => (bounds i).1
    · exact b.of_le fun i => (bounds i).2.1
    · exact b.of_le fun i => (bounds i).2.2.1
    exact b.of_le fun i => (bounds i).2.2.2
  have l : Program N v (fun x => number (u x)) := .reg 7 (fun _ => rfl) (b.word u)
  have r : Program N v (fun x => number (w x)) := .reg 8 (fun _ => rfl) (b.word w)
  exact ⟨f,l,r⟩

theorem program {A : ℕ} {a : Kit A} {X : Type} (p : X → CellCase)
    (h : ∀ x, Admit a (p x)) (u w : (x : X) → Word (p x).n) (m : Mode) :
    Program (fun x => (p x).n)
      (fun x => registers (((p x).args ++ [(p x).r,(p x).H]) ++ [number (u x), number (w x)]))
      (fun x => number ((h x).output m (u x,w x))) := by
  obtain ⟨f,l,r⟩ := File.of_registers p u w (fun i => (h i).space.x)
    (fun i => (h i).space.y) (fun i => (h i).bounds)
  cases m
  · exact f.pair h l r
  exact f.sum h l w

end PolylogExtractors.JointCells

end

/-! ## A fixed seed width for every first read -/

section

namespace PolylogExtractors.Stagger

open Readout

@[expose] def seed (v : ℕ) := 2^150 * v

abbrev Kernel := (n v j : ℕ) → Word (seed v) → Word n → Word j

/-- The read can be called with computed integer and string arguments.
Its time scale can be any common polynomial bound for their lengths. -/
@[expose] def Runs (A : Kernel) : Prop :=
  ∀ {X : Type} {m n v j : X → ℕ} {f : X → ℕ → ℕ}
    {r : (x : X) → Word (seed (v x))} {w : (x : X) → Word (n x)},
    Small m f n → Small m f v → Small m f j →
    Program m f (fun x => number (r x)) → Program m f (fun x => number (w x)) →
    Program m f (fun x => number (A (n x) (v x) (j x) (r x) (w x)))

/-- Additivity is unconditional, even for an inactive block. -/
@[expose] def Linear (A : Kernel) : Prop :=
  ∀ n v j r x y, A n v j r (x+y) = A n v j r x + A n v j r y

/-- The first read is sound on the indicated range of requested lengths. -/
@[expose] def Accurate (A : Kernel) (P : ℕ → ℕ → Prop) : Prop :=
  ∀ {n v j k : ℕ}, scale n ≤ v → max (10*j) (j+4*v) ≤ k → k ≤ n → P v j →
    Sound (A n v j) k (1/(2:ℝ)^v)

structure Works (A : Kernel) : Prop where
  runs : Runs A
  linear : Linear A
  accurate : Accurate A (fun _ _ => True)

theorem seed_small {X : Type} {m v : X → ℕ} {f : X → ℕ → ℕ}
    (h : Small m f v) : Small m f (fun x => seed (v x)) :=
  (Small.const (2^150)).mul h

end PolylogExtractors.Stagger

end

/-! ## Statistical error of the two-field-element read -/

section

open Classical

namespace PolylogExtractors.Readout

open Finset Tower

variable {m j p s k c : ℕ}

/-- Multiplication by a nonzero element preserves the uniform law on every prefix. -/
theorem mul_prefix_uniform (hp : p ≤ deg j) {a : K j} (ha : a ≠ 0) (z : Word p) :
    avg (fun b : K j => if Compression.take p (b*a) = z then 1 else 0) = 1/(2:ℝ)^p := by
  let e := (Equiv.mulRight₀ a ha).trans (bits j).toEquiv
  refine (Avg.reindex e (fun w => if window p 0 w = z then 1 else 0)).trans ?_
  rw [← Bit.fair_avg]
  have h := Compression.prefix_law (U := @id (Word (deg j))) (by simp [Shift.Plain])
    (fun w => by simp [marginalLaw, fair]) hp z
  simpa [marginalLaw, mul_ite, fair] using h

/-- Only a collision of the two polynomial values can cost more than the uniform rate. -/
theorem leaf_collision (hp : p ≤ deg j) {x y : Word m} (h : x ≠ y) :
    avg (fun r => if leaf j p r x = leaf j p r y then 1 else 0) ≤
      1/(2:ℝ)^p + m/2^deg j := by
  rw [Bit.pair_avg]
  simp only [leaf, Compression.front, Compression.back]
  refine le_trans (Avg.mono (g := fun a : K j =>
    1/2^p + if point x a = point y a then 1 else 0) ?_) ?_
  · intro a
    by_cases ha : point x a = point y a
    · simp only [ha, ↓reduceIte, Avg.const]
      exact le_add_of_nonneg_left (by positivity)
    have hn : point x a + point y a ≠ 0 := by
      rwa [Ne, add_eq_zero_iff_eq_neg, ZModModule.neg_eq_self]
    have eq (b : K j) : Compression.take p (b * (point x a + point y a)) = 0 ↔
        Compression.take p (b * point x a) = Compression.take p (b * point y a) := by
      rw [mul_add, Compression.take, map_add, Window.add, add_eq_zero_iff_eq_neg,
        ZModModule.neg_eq_self]
      rfl
    simpa only [eq, ite_eq_right ha, add_zero] using (mul_prefix_uniform hp hn 0).le
  rw [Avg.add, Avg.const, avg, sum_boole, Tower.card, Nat.cast_pow, Nat.cast_ofNat]
  exact add_le_add_right (div_le_div_of_nonneg_right
    (by exact_mod_cast Tower.collisions h j) (by positivity)) _

variable {μ : Word m → ℝ} {E : Word s → Word m → Word p} {δ : ℝ}

/-- The squared deviation from uniform is the collision probability minus 2⁻ᵖ. -/
private theorem deviation_eq (h : Source μ k) (f : Word m → Word p) :
    (∑ z, (marginalLaw μ f z - 1/2^p)^2) =
      (∑ x, μ x * marginalLaw μ f (f x)) - 1/2^p := by
  have total : ∑ z, marginalLaw μ f z = 1 := by
    simpa only [mul_one, h.2.1] using (Compression.moved μ f (fun _ => 1)).symm
  rw [Compression.moved μ f (marginalLaw μ f)]
  simp only [sub_sq]
  simp only [sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    total, sum_const, card_univ, nsmul_eq_mul, TV.card_real]
  field_simp
  ring

/-- The diagonal costs at most the largest input mass. -/
theorem mean_deviation_sq (h : Source μ k) (hd : 0 ≤ δ)
    (hc : ∀ x y, x ≠ y →
      avg (fun r => if E r x = E r y then 1 else 0) ≤ 1/(2:ℝ)^p + δ) :
    avg (fun r => ∑ z, (marginalLaw μ (E r) z - 1/2^p)^2) ≤ 1/2^k + δ := by
  have bound (x y : Word m) :
      avg (fun r => if E r y = E r x then 1 else 0) ≤
        1/(2:ℝ)^p + δ + if y = x then 1 else 0 := by
    by_cases e : y = x
    · simp only [e, ↓reduceIte, Avg.const]
      exact le_add_of_nonneg_left (by positivity)
    rw [ite_eq_right e, add_zero]
    exact hc y x e
  have atom (x : Word m) :
      avg (fun r => marginalLaw μ (E r) (E r x)) ≤ 1/2^p + δ + 1/2^k := by
    have e (r : Word s) : marginalLaw μ (E r) (E r x) =
        ∑ y, μ y * (if E r y = E r x then 1 else 0) := by
      refine sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    simp_rw [e, Avg.sum, Avg.cmul]
    refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (bound x y) (h.1 y)).trans ?_
    simp only [mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib, sum_ite_eq', mem_univ,
      ↓reduceIte, ← sum_mul, h.2.1, one_mul]
    exact add_le_add_right (h.2.2 x) _
  simp_rw [deviation_eq h, Avg.sub, Avg.const, Avg.sum, Avg.cmul]
  refine (sub_le_sub_right
    (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (atom x) (h.1 x)) _).trans ?_
  rw [← sum_mul, h.2.1, one_mul]
  linarith

/-- Cauchy–Schwarz over the outputs and then over the retained seed. -/
theorem distance_sq_of_collisions (h : Source μ k) (hd : 0 ≤ δ)
    (hc : ∀ x y, x ≠ y →
      avg (fun r => if E r x = E r y then 1 else 0) ≤ 1/(2:ℝ)^p + δ) :
    (2 * distance (fair s) μ (fun _ _ => 1) (fun r _ => r) E)^2 ≤
      (2:ℝ)^p * (1/2^k + δ) := by
  let D := fun r z => marginalLaw μ (E r) z - 1/2^p
  have nn (r : Word s) : 0 ≤ fair s r := by unfold fair; positivity
  have dist : 2 * distance (fair s) μ (fun _ _ => 1) (fun r _ => r) E =
      avg (fun r => ∑ z, |D r z|) := by
    change 2 * ((∑ r, ∑ z, |TV.gap (fair s) μ (fun _ _ => 1) (fun r _ => r) E r z|)/2) = _
    rw [mul_div_cancel₀ _ (by norm_num)]
    simp only [Compression.gap h, abs_mul, abs_of_nonneg (nn _), ← mul_sum, Bit.fair_avg, D]
  rw [dist]
  refine (Avg.square _).trans ?_
  refine le_trans (b := avg (fun r => (2:ℝ)^p * ∑ z, D r z ^ 2)) (Avg.mono ?_) ?_
  · intro r
    simpa only [one_mul, sq_abs, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one,
      TV.card_real] using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (fun z => |D r z|)
  rw [Avg.cmul]
  exact mul_le_mul_of_nonneg_left (mean_deviation_sq h hd hc) (by positivity)

/-- The input length bound and the entropy threshold can be chosen independently. -/
theorem leaf_sound_of_lengths {b : ℕ} (hk : p + 2*c ≤ k) (hf : p + b + 2*c ≤ deg j)
    (hm : m ≤ 2^b) : Sound (leaf (m := m) j p) k (1/(2:ℝ)^c) := by
  intro μ h
  have d := distance_sq_of_collisions (E := leaf j p) (δ := (m:ℝ)/2^deg j) h
    (by positivity) (fun _ _ hxy => leaf_collision (by omega) hxy)
  have diag : (2:ℝ)^p * (1/2^k) ≤ (1/(2:ℝ)^c)^2 := by
    rw [← mul_div_assoc, mul_one, one_div_pow, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have roots : (2:ℝ)^p * (m/2^deg j) ≤ (1/(2:ℝ)^c)^2 := by
    rw [← mul_div_assoc, one_div_pow, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul, ← pow_mul]
    have mb : (m:ℝ) ≤ 2^b := by exact_mod_cast hm
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mb (by positivity))
      (by positivity)).trans ?_
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  refine le_of_sq_le_sq (d.trans ?_) (by positivity)
  rw [mul_add, mul_pow]
  linarith only [diag, roots, sq_nonneg (1/(2:ℝ)^c)]

end PolylogExtractors.Readout

end

/-! ## Forgetting output bits cannot increase error -/

section

open Classical

namespace PolylogExtractors

namespace Urn

open Finset

variable {X : Type} [Fintype X] {s t i n R B j : ℕ} {μ : ℝ}

variable {Y I D E L : Type} [Fintype Y] [Fintype I] [Fintype D] [Fintype E]
  [Fintype L] {m k l u : ℕ} {size : I → ℕ}

theorem head_bits (h : l ≤ m) :
    ∃ e : Word m → Word l, ∀ f : Word l → ℝ, avg (fun z => f (e z)) = avg f := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  let e : Word (l+a) → Word l := fun z => ((Fin.appendEquiv l a).symm z).1
  refine ⟨e,fun f => ?_⟩
  rw [← Grid.append_avg]
  have g (x : Word l) (y : Word a) : e (Fin.append x y) = x :=
    congrArg Prod.fst ((Fin.appendEquiv l a).symm_apply_apply (x,y))
  simp only [g,Avg.const]

theorem shrink (p : X → ℝ) (q : Y → ℝ) (w : X → Y → ℝ) (g : X → Y → L)
    (F : X → Y → Word m) (e : Word m → Word l)
    (a : ∀ f : Word l → ℝ, avg (fun z => f (e z)) = avg f) :
    distance p q w g (fun x y => e (F x y)) ≤ distance p q w g F := by
  obtain ⟨T,b,h⟩ := TV.optimal p q w g (fun x y => e (F x y))
  have u := TV.bounded (p := p) (q := q) (w := w) (keep := g) (out := F)
    (T := fun i z => T i (e z)) (fun i z => b i (e z))
  rw [← h]
  simpa only [TV.score,a] using u

end Urn
end PolylogExtractors

end

/-! ## Seed padding and output prefixes for a strong read -/

section

namespace PolylogExtractors.Readout

/-- Raising the entropy threshold or the error bound preserves soundness. -/
theorem Sound.mono {n s d k K : ℕ} {E : Word s → Word n → Word d} {δ ε : ℝ}
    (he : Sound E k δ) (hk : k ≤ K) (hδ : δ ≤ ε) : Sound E K ε :=
  fun μ hμ => (he μ (Compression.source_mono hμ hk)).trans hδ

/-- The empty word is uniform for every seed and input. -/
theorem zero_sound {n s : ℕ} (E : Word s → Word n → Word 0) (k : ℕ) : Sound E k 0 := by
  intro μ _
  have eq (x y : Word 0) : x = y ↔ True := iff_true_intro (Subsingleton.elim x y)
  simp [distance, eq]

/-- A test may see the unused seed bits. Fix them before applying the original bound. -/
theorem pad_sound {n s d S k : ℕ} {E : Word s → Word n → Word d} {δ : ℝ}
    (he : Sound E k δ) (hs : s ≤ S) :
    Sound (fun (r : Word S) x => E (window s 0 r) x) k δ := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
  intro μ hμ
  obtain ⟨T, hT, h⟩ := TV.optimal (fair (s+t)) μ (fun _ _ => 1) (fun r _ => r)
    (fun r => E (window s 0 r))
  rw [← h, Lengths.hash_score, ← Grid.append_avg, Avg.interchange]
  simp only [Lengths.appended]
  apply Avg.le
  intro y
  rw [← Lengths.hash_score μ E (fun r => T (Fin.append r y))]
  exact (TV.bounded fun r z => hT (Fin.append r y) z).trans (he μ hμ)

/-- A prefix of a uniform word is uniform, so truncation cannot increase the error. -/
theorem prefix_sound {n s d D k : ℕ} {E : Word s → Word n → Word d} {δ : ℝ}
    (he : Sound E k δ) (hd : D ≤ d) :
    Sound (fun r x => window D 0 (E r x)) k δ := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hd
  intro μ hμ
  refine (Urn.shrink _ _ _ _ E (window D 0) ?_).trans (he μ hμ)
  intro f
  rw [← Grid.append_avg]
  simp only [Lengths.appended, Avg.const]

/-- Pad the seed and retain the requested output prefix at the same error bound. -/
theorem trim_sound {n s d S D k : ℕ} {E : Word s → Word n → Word d} {δ : ℝ}
    (he : Sound E k δ) (hs : s ≤ S) (hd : D ≤ d) :
    Sound (fun (r : Word S) x => window D 0 (E (window s 0 r) x)) k δ :=
  prefix_sound (pad_sound he hs) hd

end PolylogExtractors.Readout

end
