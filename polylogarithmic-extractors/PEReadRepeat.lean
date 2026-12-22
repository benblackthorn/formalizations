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

/-- Fixed seed length of 2^150 bits per unit of precision. -/
@[expose] def seed (v : ℕ) := 2^150 * v

/-- Seeded reads indexed by input length, error exponent and output length. -/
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

/-- Uniform evaluation and additivity at all lengths, with joint seed and output error at most
`2^(-v)` in range. -/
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

/-! # Direct polynomial evaluation for short output lengths -/

section

namespace PolylogExtractors.Stagger
open Readout Tower

/-- Evaluate the input polynomial at the first seed element, multiply by the second and keep `j`
bits. -/
@[expose] def direct : Kernel := fun _ v j r w =>
  let i := level (j+4*v)
  leaf i j (window (deg i + deg i) 0 r) w

theorem direct_runs : Runs direct := by
  intro X m n v j f r w hn hv hj hr hw
  let i := fun x => level (j x+4*v x)
  have a : Small m f (fun x => q (i x)) := (hj.add ((Small.const 4).mul hv)).qLevel
  exact Program.leaf (j := i) (y := w)
    (r := fun x => window (deg (i x) + deg (i x)) 0 (r x))
    a hj hn (hr.extract (a.degree.add a.degree) (.const 0)) hw

theorem direct_linear : Linear direct := by
  intro n v j r x y
  exact leaf_add (level (j+4*v)) j _ x y

theorem size_of_scale {n v : ℕ} (h : scale n ≤ v) : n ≤ 2^v := by
  have hl := Nat.le_pow_clog (by decide : 1 < 2) (2*n)
  unfold scale at h
  exact le_trans (by omega : n ≤ 2^Nat.clog 2 (2*n))
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem direct_accurate : Accurate direct (fun v j => j ≤ 2^144*v) := by
  intro n v j k hv hk _ hj
  have h : Sound (leaf (m := n) (level (j+4*v)) j) k (1/(2:ℝ)^v) :=
    leaf_sound_of_lengths (by omega) (le_trans (by omega) (large (j+4*v))) (size_of_scale hv)
  apply pad_sound h
  have := small (j+4*v)
  unfold scale at hv
  unfold seed
  omega

/-- The two choices have the same seed and output lengths. -/
@[expose] def combine (A : Kernel) : Kernel := fun n v j =>
  if j ≤ 2^144*v then direct n v j else A n v j

theorem combine_works {A : Kernel} (run : Runs A) (lin : Linear A)
    (acc : Accurate A (fun v j => 2^144*v < j)) : Works (combine A) := by
  constructor
  · intro X m n v j f r w hn hv hj hr hw
    have h0 := direct_runs (r := r) (w := w) hn hv hj hr hw
    have h1 := run (r := r) (w := w) hn hv hj hr hw
    refine (hj.p.chooseLE ((Program.const (2^144)).mul hv.p) h0 h1).agree fun x => ?_
    unfold combine
    split <;> rfl
  · intro n v j r x y
    unfold combine
    split
    · exact direct_linear _ _ _ _ _ _
    · exact lin _ _ _ _ _ _
  · intro n v j k hv hk hn _
    unfold combine
    split
    · exact direct_accurate hv hk hn (by assumption)
    · exact acc hv hk hn (by omega)

end PolylogExtractors.Stagger

end

/-! ## Linear reads sized by the ratio of output to accuracy -/

section

namespace PolylogExtractors.Readout
open Tower

/-- Data common to every layer. -/
structure Depth where
  /-- Length in bits of the input shared by all layers. -/
  n : ℕ
  /-- Error exponent chosen at least as large as `scale n`. -/
  v : ℕ
  /-- Depth parameter measuring the logarithmic ratio of output length to precision. -/
  d : ℕ
  hv : scale n ≤ v

namespace Depth

/-- Layer count including the initial level at depth zero. -/
@[expose] def D (a : Depth) := 1 + a.d
end Depth
end PolylogExtractors.Readout

end

/-! ## Polynomial bounds and register programs for the lengths of a binary read -/

section

namespace PolylogExtractors.Readout

open Tower

variable {X : Type}

/-- The inputs that determine the lengths shared by all levels. -/
structure DepthProgram (n : X → ℕ) (v : X → ℕ → ℕ) (a : X → Depth) : Prop where
  /-- Input length. -/
  dim : Small n v (fun x => (a x).n)
  /-- Precision exponent. -/
  err : Small n v (fun x => (a x).v)
  /-- Logarithm of the output to precision ratio. -/
  ratio : Small n v (fun x => (a x).d)

namespace DepthProgram

variable {n k i : X → ℕ} {v : X → ℕ → ℕ} {a : X → Depth}

theorem D (s : DepthProgram n v a) : Small n v (fun x => (a x).D) :=
  (Small.const 1).add s.ratio

end DepthProgram
end PolylogExtractors.Readout

end

/-! ## Linear folded projections and their uniform evaluation -/

section

namespace PolylogExtractors

open Tower

theorem Vertex.folded_add {n : ℕ} (j i l u : ℕ) (z : K j) (x y : Word n) :
    folded j i l u z (x+y) = folded j i l u z x + folded j i l u z y := by
  funext w
  simp only [folded, Strip.pack, row_add, Polynomial.eval_add, map_add, Pi.add_apply]

namespace Program

variable {X : Type} {n m i j r h : X → ℕ} {v : X → ℕ → ℕ}
  {z : (x : X) → K (j x)} {y : (x : X) → Word (m x)}

/-- At block t, evaluate the row with index h * t at the supplied field element. -/
theorem folded
    (s : Small n v (fun x => q (j x))) (u : Small n v (fun x => q (i x)))
    (c : Small n v r) (stride : Small n v h) (d : Small n v m)
    (a : Program n v (fun x => encoded (z x))) (b : Program n v (fun x => number (y x))) :
    Program n v (fun x => number (Vertex.folded (j x) (i x) (r x) (h x) (z x) (y x))) := by
  unfold Vertex.folded
  apply pack c s.degree
  exact rowKValue (j := fun w : Steps r => j w.1) (i := fun w : Steps r => i w.1)
    (z := fun w : Steps r => z w.1) (y := fun w : Steps r => y w.1)
    (s.ix r) (u.ix r) ((stride.ix r).mul c.index) (d.ix r) (a.ix r) (b.ix r)

end Program
end PolylogExtractors

end

/-! ## From list recovery to average marked mass -/

section

open Classical Finset

namespace PolylogExtractors.Readout

variable {n m e b k r h : ℕ} {P : Word e → Word n → Word m}

/-- Outside the exceptional set, at most `h` seeds mark each input.
The source cap bounds the mass of the exceptional inputs. -/
theorem marked_of_lists
    (hb : ∀ D : Word e → Finset (Word m), (∀ i, (D i).card ≤ 2^b) →
      (univ.filter fun x => h < (univ.filter fun t => P t x ∈ D t).card).card ≤ 2^r) :
    Marked P k b ((h:ℝ)/2^e + 2^r/2^k) := by
  intro μ hμ
  let D (t : Word e) := Net.heavy μ b (P t)
  let hits (x : Word n) := (univ.filter fun t => P t x ∈ D t).card
  have few : (univ.filter fun x => h < hits x).card ≤ 2^r :=
    hb D fun t => Net.short hμ b (P t)
  calc
    _ = ∑ x, μ x * ((hits x : ℝ)/2^e) := by
      simp only [fair, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← mul_sum, ← mul_sum, sum_boole, mul_left_comm, one_div, inv_mul_eq_div]
      unfold hits
      congr 4
      ext t
      simp only [D, Net.heavy, mem_filter, mem_univ, true_and]
      apply iff_of_eq
      congr 1
      refine sum_congr rfl fun y _ => ?_
      split_ifs <;> rfl
    _ ≤ ∑ x, (μ x * ((h:ℝ)/2^e) + if h < hits x then 1/(2:ℝ)^k else 0) := by
      refine sum_le_sum fun x _ => ?_
      split
      · have cap : hits x ≤ 2^e := (card_le_univ _).trans_eq (TV.card e)
        have frac : (hits x : ℝ)/2^e ≤ 1 :=
          (div_le_one (by positivity)).mpr (by exact_mod_cast cap)
        exact (mul_le_of_le_one_right (hμ.1 x) frac).trans
          ((hμ.2.2 x).trans (le_add_of_nonneg_left (mul_nonneg (hμ.1 x) (by positivity))))
      · rename_i hx
        rw [add_zero]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (by exact_mod_cast le_of_not_gt hx) (by positivity)) (hμ.1 x)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, hμ.2.1, one_mul, ← sum_filter, sum_const,
        nsmul_eq_mul, ← mul_div_assoc, mul_one]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right (by exact_mod_cast few) (by positivity))

/-- Each term in the marked mass bound is at most `1 / 2^c`. -/
theorem marked_of_lists_pow {c : ℕ}
    (hb : ∀ D : Word e → Finset (Word m), (∀ i, (D i).card ≤ 2^b) →
      (univ.filter fun x => h < (univ.filter fun t => P t x ∈ D t).card).card ≤ 2^r)
    (hh : 2^c * h ≤ 2^e) (hk : r + c ≤ k) :
    Marked P k b (2/(2:ℝ)^c) := by
  intro μ hμ
  have seeds : (h:ℝ)/2^e ≤ 1/(2:ℝ)^c := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact_mod_cast hh
  have inputs : (2:ℝ)^r/2^k ≤ 1/(2:ℝ)^c := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hk
  exact (marked_of_lists hb μ hμ).trans ((add_le_add seeds inputs).trans_eq (by
    rw [← add_div]
    norm_num))

end PolylogExtractors.Readout

end

/-! ## List recovery from folded field evaluations -/

section

open Classical

namespace PolylogExtractors.Vertex

open Finset Tower Polynomial

variable {n i j h k l u : ℕ}

/-- Expand each sampled row into its u successive Frobenius powers. -/
private def foldTest (i : ℕ) (c : Word (u*l) → K j) (x : Word n) :=
  ∑ a, C (c a) * ∏ t : Fin (u*l),
    (row j i (u*(t.val/u)) x ^ 2^(t.val%u)) ^ (a t).val

private theorem fold_degree (i : ℕ) (c : Word (u*l) → K j) (x : Word n) (hu : 0 < u) :
    (foldTest i c x).natDegree ≤ u*l*2^u*q i := by
  apply natDegree_sum_le_of_forall_le
  intro a _
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  refine (sum_le_sum (g := fun _ => 2^u*q i) ?_).trans (by simp [mul_assoc])
  intro t _
  rw [natDegree_pow,natDegree_pow]
  have bit : (a t).val ≤ 1 := Nat.le_of_lt_succ (ZMod.val_lt _)
  have e : 2^(t.val%u) ≤ 2^u := Nat.pow_le_pow_right (by decide) (Nat.mod_lt _ hu).le
  have d := (row_degree x j i (u*(t.val/u))).trans (Nat.sub_le _ _)
  simpa only [one_mul] using Nat.mul_le_mul bit (Nat.mul_le_mul e d)

private theorem fold_root {c : Word (u*l) → K j} (x : Word n) (h : foldTest i c x = 0) :
    IsRoot (finalPoly i c) (big j i x) := by
  let g := eval₂RingHom (embed j i) (alpha (j+i))
  have p (s : ℕ) : g (row j i s x) = big j i x ^ 2^s := power _ _ _ _
  have step (s : ℕ) : g (row j i (u*(s/u)) x) ^ 2^(s%u) = g (row j i s x) := by
    rw [p,p,← pow_mul,← pow_add,Nat.div_add_mod]
  rw [IsRoot.def,final_eval]
  change g (test i c x) = 0
  have eq : g (test i c x) = g (foldTest i c x) := by
    simp only [test,foldTest,map_sum,map_mul,map_prod,map_pow,step]
  rw [eq,h,map_zero]

private theorem interpolate {Y : Type} [Fintype Y] {r : ℕ} (v : Y → Fin r → K j)
    (small : Fintype.card Y < 2^r) :
    ∃ c : Word r → K j, c ≠ 0 ∧ ∀ y, value c (v y) = 0 := by
  have lt : Fintype.card (Y → K j) < Fintype.card (Word r → K j) := by
    rw [Fintype.card_fun,Fintype.card_fun,TV.card]
    apply Nat.pow_lt_pow_right _ small
    rw [Tower.card]
    exact Nat.one_lt_two_pow (degree_pos _).ne'
  let F := fun c : Word r → K j => fun y => value c (v y)
  obtain ⟨a,b,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt F lt
  refine ⟨a-b,sub_ne_zero.mpr ne,fun y => ?_⟩
  have eq : value a (v y) = value b (v y) := congrFun e y
  unfold value at eq ⊢
  simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,eq,sub_self]

/-- Few words hit the prescribed lists at more than h distinct evaluation points. -/
theorem folded_total {I : Type} [Fintype I] (z : I → K j) (inj : Function.Injective z)
    (D : I → Finset (Word (l*deg j)))
    (l0 : (∑ t, (D t).card) < 2^(u*l)) (f : n ≤ q i) (a : u*l*2^u*q i ≤ h)
    (hu : 0 < u) :
    (univ.filter fun x : Word n =>
      h < (univ.filter fun t => folded j i l u (z t) x ∈ D t).card).card ≤ 2^(u*l) := by
  let S := univ.biUnion D
  have small : Fintype.card S < 2^(u*l) := by
    rw [Fintype.card_coe]
    exact card_biUnion_le.trans_lt l0
  let expand (y : S) (t : Fin (u*l)) :=
    decode j l y.val ⟨t.val/u,Nat.div_lt_of_lt_mul t.isLt⟩ ^ 2^(t.val%u)
  obtain ⟨c,hc,vanish⟩ := interpolate expand small
  rw [← card_image_of_injective _ (distinct j f)]
  apply le_trans _ (degree i c)
  apply card_le_degree_of_subset_roots
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_val.mp hy)
  apply (mem_roots (nonzero i hc)).mpr
  apply fold_root
  by_contra hn
  let T := univ.filter fun t => folded j i l u (z t) x ∈ D t
  have count : (T.image z).card ≤ (foldTest i c x).natDegree := by
    apply card_le_degree_of_subset_roots
    intro w hw
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (mem_val.mp hw)
    rw [mem_roots hn,IsRoot.def]
    have hit : folded j i l u (z t) x ∈ S :=
      mem_biUnion.mpr ⟨t,mem_univ _,(mem_filter.mp ht).2⟩
    simpa only [expand,decode,folded,Strip.read,LinearEquiv.symm_apply_apply,value,foldTest,
      eval_finsetSum,eval_mul,eval_C,eval_prod,eval_pow] using vanish ⟨_,hit⟩
  rw [card_image_of_injective _ inj] at count
  exact (mem_filter.mp hx).2.not_ge (count.trans ((fold_degree i c x hu).trans a))

/-- A common per-list cap suffices for the two projections used below. -/
theorem folded_bound {I : Type} [Fintype I] (z : I → K j) (inj : Function.Injective z)
    (D : I → Finset (Word (l*deg j))) (b : ∀ t, (D t).card ≤ 2^k)
    (l0 : Fintype.card I*2^k < 2^(u*l)) (f : n ≤ q i) (a : u*l*2^u*q i ≤ h)
    (hu : 0 < u) :
    (univ.filter fun x : Word n =>
      h < (univ.filter fun t => folded j i l u (z t) x ∈ D t).card).card ≤ 2^(u*l) := by
  apply folded_total z inj D _ f a hu
  exact (sum_le_sum (s := univ) (fun t _ => b t)).trans_lt (by simpa using l0)

end PolylogExtractors.Vertex

end

/-! ## Choosing the height of a short read -/

section

namespace PolylogExtractors.Readout

theorem blocks (x : ℕ) {d : ℕ} (hd : 0 < d) :
    x ≤ ((x+d-1)/d)*d ∧ ((x+d-1)/d)*d < x+d := by
  rw [mul_comm _ d]
  have := Nat.mod_add_div (x+d-1) d
  have := Nat.mod_lt (x+d-1) hd
  omega

/-- A fixed logarithm for all requested lengths at most J. -/
@[expose] def sized (n v V J : ℕ) (hv : scale n ≤ v) : Depth :=
  ⟨n,v,Nat.clog 2 (max 1 ((J+V-1)/V)),hv⟩

theorem le_ratio {V : ℕ} (hp : 1 ≤ V) (J : ℕ) : J ≤ 2^readRatio V J * V := by
  refine (blocks J hp).1.trans (Nat.mul_le_mul_right _ ?_)
  refine (le_max_right 1 _).trans ((Nat.le_pow_clog (by decide : 1 < 2) _).trans ?_)
  exact Nat.pow_le_pow_right (by decide) (by unfold readRatio; omega)

theorem ratio_le {V J n : ℕ} (hp : 1 ≤ V) (hj : J ≤ n) : readRatio V J ≤ scale n := by
  have hm : max 1 ((J+V-1)/V) ≤ max 1 (2*n) := by
    have h := (blocks J hp).2
    have hh : (J+V-1)/V ≤ J := by
      by_contra! hlt
      have := Nat.mul_le_mul_right V (show J+1 ≤ (J+V-1)/V by omega)
      rw [Nat.add_mul,one_mul] at this
      have := Nat.le_mul_of_pos_right J hp
      omega
    omega
  have h := Nat.clog_mono_right 2 hm
  unfold readRatio scale
  rcases lt_or_ge (2*n) 1 with hz|hz
  · rw [max_eq_left hz.le] at h
    have : Nat.clog 2 1 = 0 := by decide
    omega
  · rw [max_eq_right hz] at h
    omega

theorem sized_prog {X : Type} {m n v V J : X → ℕ} {f : X → ℕ → ℕ}
    (hv : ∀ x, scale (n x) ≤ v x)
    (hn : Small m f n) (he : Small m f v) (hu : Small m f V) (hj : Small m f J) :
    DepthProgram m f (fun x => sized (n x) (v x) (V x) (J x) (hv x)) := by
  let d := fun x => (J x+V x-1)/V x
  have h : Small m f d := ((hj.add hu).sub (.const 1)).div hu
  have hp : Small m f (fun x => max 1 (d x)) :=
    ((Small.const 1).add (h.sub (.const 1))).agree fun x => by omega
  exact ⟨hn, he, hp.clog (by decide)⟩

end PolylogExtractors.Readout

end

/-! ## Appending short reads with independent seeds -/

section

open Classical
namespace PolylogExtractors.Readout

/-- Add another block with its own retained seed. -/
@[expose] def extend {n p s j t : ℕ} (A : Word p → Word n → Word j)
    (E : Word s → Word n → Word t) (r : Word (p+s)) (x : Word n) :=
  Fin.append (A (window p 0 r) x) (E (window s p r) x)

end PolylogExtractors.Readout

end
