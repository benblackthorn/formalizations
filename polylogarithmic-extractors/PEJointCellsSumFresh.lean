module

public import PEJointCellsDistance

public section
noncomputable section

/-! # Retaining every trial up to twice the reference product size -/

section

open Classical Finset
namespace PolylogExtractors.JointCells.Frame

variable {p : CellCase} {m : Mode} {q : Frame p m}

theorem Fresh.tail (f : q.Fresh) (h : p.u+p.r ≤ p.small) :
    avg (fun z => if q.keep z then (0:ℝ) else 1) ≤ 40 * M p * δ p := by
  let B : Word p.u → Obs p := fun i _ _ => i
  let W := fun i z => |q.expected (B i) z - CellTable.target p m (B i) z|
  have cap (z : p.Trial m) : (if q.keep z then (0:ℝ) else 1) ≤ ∑ i, W i z := by
    refine le_trans ?_ (single_le_sum (f := fun i => W i z)
      (fun _ _ => abs_nonneg _) (mem_univ z.1.2))
    split
    · exact abs_nonneg _
    next hz =>
      have e : q.U < (q.base z).card := lt_of_not_ge hz
      have r : 2*M p ≤ (q.base z).card / q.D := by
        rw [le_div_iff₀ (by unfold D; positivity)]
        exact le_trans (le_of_eq (by rw [dyadic]; ring : 2*M p*q.D = q.U))
          (Nat.cast_le.mpr e.le)
      have hm : 1 ≤ M p := one_le_pow₀ (by norm_num)
      have u := (mean_bounds (B z.1.2) z.1).2
      have d : q.deck (B z.1.2) z = q.base z := by simp [deck,B]
      unfold W
      rw [target_eq,expected,d]
      refine le_trans ?_ (le_abs_self _)
      linarith only [hm,r,u]
  refine (Avg.mono cap).trans ?_
  rw [Avg.sum]
  refine le_trans (sum_le_sum fun i _ => f.flat h (B i)) ?_
  rw [sum_const,card_univ,nsmul_eq_mul,TV.card_real,M,load,pow_add]
  exact le_of_eq (by ring)

theorem discard (A : Obs p) (f : q.Fresh) (h : p.u+p.r ≤ p.small) :
    avg (fun z => if q.keep z then 0 else
      pos (CellTable.target p m A z - q.hits A z)) / load p ≤
        40*M p*δ p*M p := by
  have hm : 0 ≤ M p := by unfold M; positivity
  have hl : 1 ≤ load p := one_le_pow₀ (by norm_num)
  apply (div_le_iff₀ (zero_lt_one.trans_le hl)).mpr
  refine le_trans ?_ (le_mul_of_one_le_right (by unfold δ; positivity) hl)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (f.tail h) hm)
  rw [← Avg.mulc]
  refine Avg.mono fun z => ?_
  split
  · simp
  rw [one_mul,pos,target_eq]
  exact max_le ((sub_le_self _ (Nat.cast_nonneg _)).trans (mean_bounds _ _).2) hm

end PolylogExtractors.JointCells.Frame

end

/-! ## The flat-input cell law for a deterministic program -/

section

open Classical
namespace PolylogExtractors.JointCells.Frame

variable {p : CellCase} {m : Mode} {q : Frame p m} {A : Obs p}

theorem all_terms {X : Type} [Fintype X] {e : ℝ} (P : X → Prop)
    (w a b c d : X → ℝ) (he : 0 ≤ e)
    (ab : |avg fun z => if P z then w z * (a z - b z) else 0| ≤ e/4)
    (bc : |avg fun z => if P z then w z * (b z - c z) else 0| ≤ e/4)
    (cd : |avg fun z => if P z then w z * (c z - d z) else 0| ≤ e/4) :
    |avg fun z => if P z then w z * (a z - d z) else 0| ≤ e := by
  have eq (z) : (if P z then w z * (a z - d z) else 0) =
      (if P z then w z * (a z - b z) else 0) +
      (if P z then w z * (b z - c z) else 0) +
      (if P z then w z * (c z - d z) else 0) := by
    split <;> ring
  simp_rw [eq,Avg.add]
  rw [abs_le] at ab bc cd ⊢
  constructor <;> linarith

theorem law_of_increments (kH : 4 ≤ p.H) (small : p.u+p.r ≤ p.small)
    (wide : 2*p.precision ≤ q.key.d) (f : q.Fresh)
    (step : ∀ {j : ℕ} {w : p.Row m → ℝ}, Weight w → ∀ k : Fin (j+1), j+1 ≤ p.H →
      |avg (q.stage A w (j+1) (k.val+1)) - avg (q.stage A w (j+1) k.val)| ≤ ε p ^ 2) :
    Law p m A (q.hits A) q.keep := by
  have mp := M_pos p
  have e : 0 ≤ ε p := by unfold ε; positivity
  have b : 40*M p*δ p*M p ≤ ε p := by
    rw [mul_right_comm (40*M p), mul_assoc 40, ← pow_two]
    refine le_trans (mul_le_mul_of_nonneg_left (delta_fine p) (by positivity)) ?_
    exact (fine kH (level_le p)).trans (by linarith)
  refine ⟨(f.tail small).trans ?_,(discard A f small).trans b,?_⟩
  · exact (le_mul_of_one_le_right (by unfold δ; positivity) (M_ge p)).trans b
  intro j v w u
  apply all_terms q.keep (fun z => w z.1) (fun z => ((q.hits A z).descFactorial j:ℝ))
    (q.reduced A j) (fun z => q.expected A z ^ j)
    (fun z => CellTable.target p m A z ^ j) e
  · refine le_trans ?_ (fine kH (order_le v))
    refine hybrid_bound (j:=j) (q.stage A w j) ?_ ?_
    · intro z
      by_cases c : q.keep z <;> simp [stage,Ordered.finish,Ordered.start,c,hits,reduced,mul_sub]
    intro t a
    cases j with
    | zero => omega
    | succ i => exact step (j:=i) u ⟨t,a⟩ v
  · exact trial_falling (q:=q) (A:=A) (w:=fun z => w z.1) kH (fun z => u z.1) v wide
  exact trial_powers (A:=A) (w:=fun z => w z.1) kH small f (fun z => u z.1) v

theorem Ready.law (h : q.Ready) (wide : 2*p.precision ≤ q.key.d) (f : q.Fresh)
    (o : Observed A p.ρ) : Law p m A (q.hits A) q.keep := by
  refine law_of_increments (A:=A) h.kH h.small wide f ?_
  intro j w hw k v
  exact h.increment o hw k v

theorem Ready.represents (h : q.Ready) (wide : 2*p.precision ≤ q.key.d)
    (f : q.Fresh) (o : Observed A p.ρ) :
    Represents p m A (distance (fair p.k₁) (fair p.k₂) (fun _ _ => 1)
      (fun x y => (p.tag m y,A x y)) (fun x y => q.run (x,y))) :=
  ⟨_,_,h.law wide f o, q.exact_distance A h.small⟩

end PolylogExtractors.JointCells.Frame

end

/-! ## Exposing both short labels with the observation retained -/

section

open Classical
namespace PolylogExtractors.JointCells
variable {s e g n m d f u r : ℕ}

theorem unit_avg {X : Type} [Fintype X] [Nonempty X]
    {T : X → ℝ} (b : ∀ z, 0 ≤ T z ∧ T z ≤ 1) : 0 ≤ avg T ∧ avg T ≤ 1 :=
  ⟨Avg.nonneg fun z => (b z).1, Avg.le fun z => (b z).2⟩

theorem exchange {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    (F : X → Y → Z → W → ℝ) :
    (avg fun a => avg fun b => avg fun x => avg (F a b x)) =
      avg (fun x => avg fun y => avg fun a => avg fun b => F a b x y) := by
  have h := Avg.interchange (fun i : X × Y => fun j : Z × W => F i.1 i.2 j.1 j.2)
  simpa only [Avg.product] using h

theorem inside {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    (F : X → Y → Z → W → ℝ) :
    (avg fun a => avg fun b => avg fun x => avg (F a b x)) =
      avg (fun a => avg fun b => avg fun y => avg fun x => F a b x y) :=
  Avg.cong fun _ => Avg.cong fun _ => Avg.interchange _

namespace Side

variable {X : Side n s e g d} {Y : Side m s e g f}

theorem both (l : X.Good u r) (h : Y.Good u r) (A : Word n → Word m → Word u)
    (T : Word s → Word g → Word g → Word u → ℝ)
    (t : ∀ a c b i, 0 ≤ T a c b i ∧ T a c b i ≤ 1) :
    (avg fun a => avg fun x => avg fun y => T a (X.label a x) (Y.label a y) (A x y)) ≤
      (avg fun a => avg fun x => avg fun y => avg fun b => avg fun c => T a c b (A x y)) +
        4*(1/(2:ℝ)^r) := by
  have one := l.first A (fun a c y i => T a c (Y.label a y) i)
    (fun a c y i => t _ _ _ _)
  have two := h.first (fun y x => A x y) (fun a b _ i => avg fun c => T a c b i)
    (fun a b _ i => unit_avg fun c => t _ _ _ _)
  have swap (F : Word s → Word m → Word n → ℝ) :
      (avg fun a => avg fun y => avg (F a y)) =
        avg fun a => avg fun x => avg fun y => F a y x := Avg.cong fun _ => Avg.interchange _
  rw [swap,swap (fun a y x => avg fun b => avg fun c => T a c b (A x y))] at two
  linarith only [one,two]

end Side
end PolylogExtractors.JointCells

end

/-! ## Replacing both tails of a numerical pair -/

section

open Classical
namespace PolylogExtractors.JointCells.Side

variable {s e g n m d f u r : ℕ}
  {X : Side n s e g d} {Y : Side m s e g f}

theorem pair_tails (l : X.Good u r) (h : Y.Good u r) (A : Word n → Word m → Word u)
    (T : Word s → Word e → Word g → Word g → Word d → Word f → Word u → ℝ)
    (t : ∀ a b c v z w i, 0 ≤ T a b c v z w i ∧ T a b c v z w i ≤ 1) :
    (avg fun a => avg fun b => avg fun x => avg fun y =>
      T a b (X.label a x) (Y.label a y)
        (X.tail b (Y.label a y) x) (Y.tail b (X.label a x) y) (A x y)) ≤
      (avg fun a => avg fun b => avg fun x => avg fun y =>
        avg fun w => avg fun z => T a b (X.label a x) (Y.label a y) z w (A x y)) +
        12*(1/(2:ℝ)^r) := by
  obtain ⟨k,kh,q⟩ := h.1
  obtain ⟨k',k'h,q'⟩ := l.1
  have one := l.2 q (by omega) (fun _ => Equiv.refl _) A
    (fun a c y i b z => T a b c (Y.label a y) z (Y.tail b c y) i)
    (fun _ _ _ _ _ _ => t _ _ _ _ _ _ _)
  have two := h.2 q' (by omega) (fun _ => Equiv.refl _) (fun y x => A x y)
    (fun a v x i b w => avg fun z => T a b (X.label a x) v z w i)
    (fun _ _ _ _ _ _ => unit_avg fun _ => t _ _ _ _ _ _ _)
  rw [inside,inside (fun a b y x => avg fun w => avg fun z =>
    T a b (X.label a x) (Y.label a y) z w (A x y))] at two
  refine one.trans ?_
  simp only [Equiv.refl_apply] at two
  linarith only [two]

theorem pair (l : X.Good u r) (h : Y.Good u r) (A : Word n → Word m → Word u)
    (T : Word s → Word e → Word g → Word g → Word d → Word f → Word u → ℝ)
    (t : ∀ a b c v z w i, 0 ≤ T a b c v z w i ∧ T a b c v z w i ≤ 1) :
    (avg fun a => avg fun b => avg fun x => avg fun y =>
      T a b (X.label a x) (Y.label a y)
        (X.tail b (Y.label a y) x) (Y.tail b (X.label a x) y) (A x y)) ≤
      (avg fun x => avg fun y => avg fun a => avg fun b => avg fun v => avg fun c =>
        avg fun w => avg fun z => T a b c v z w (A x y)) + 20*(1/(2:ℝ)^r) := by
  have z := led fun b => both l h A (fun a c v i => avg fun w => avg fun z => T a b c v z w i)
    (fun _ _ _ _ => unit_avg fun _ => unit_avg fun _ => t _ _ _ _ _ _ _)
  rw [Avg.interchange,Avg.interchange (fun b a => avg fun x => avg fun y =>
      avg fun v => avg fun c => avg fun w => avg fun z => T a b c v z w (A x y))] at z
  rw [exchange (fun a b x y =>
      avg fun v => avg fun c => avg fun w => avg fun z => T a b c v z w (A x y))] at z
  exact (pair_tails l h A T t).trans (by linarith only [z,show 0 ≤ 1/(2:ℝ)^r by positivity])

end PolylogExtractors.JointCells.Side

end

/-! ## Pair construction on every product of flat supports -/

section

open Classical
namespace PolylogExtractors.JointCells.PairBox

variable {p : CellCase} (q : PairBox p)
  (X : Word p.k₁ ↪ Word p.n) (Y : Word p.k₂ ↪ Word p.n)

theorem pair_fresh : (q.frame X Y).Fresh := by
  intro A T bound
  let U := fun σ : Word q.s => fun τ : Word q.e => fun c v z w i =>
    T (0,i) (packPair q.len (Fin.append σ τ,v,c,w,z))
  have compare := Side.pair (q.first X) (q.second Y) A U
    (fun _ _ _ _ _ _ _ => bound _ _)
  have tag (y) : p.tag .pair y = 0 := by
    funext i
    exact Fin.elim0 i
  have eval (σ : Word q.s) (τ : Word q.e) (x y) :
      (q.frame X Y).out (Fin.append σ τ) (x,y) =
        packPair q.len (Fin.append σ τ,q.L σ (Y y),q.L σ (X x),
          q.S τ (q.L σ (X x)) (Y y),q.R τ (q.L σ (Y y)) (X x)) := by
    change q.atKey (Fin.append σ τ) (X x) (Y y) = _
    have e : Stagger.pieces q.s q.e (Fin.append σ τ) = (σ,τ) :=
      (Stagger.pieces q.s q.e).apply_symm_apply (σ,τ)
    simp only [atKey,e]
  change (avg fun s : Word (q.s+q.e) => avg fun x => avg fun y =>
      T (p.tag .pair y,A x y) ((q.frame X Y).out s (x,y))) ≤ _
  rw [key_avg]
  simp only [pack_pair_avg q.len,tag,eval]
  exact compare

theorem works : Works p .pair q.run := by
  intro X Y A h
  constructor
  · have e := (q.ready X Y).represents q.pay.precision (q.pair_fresh X Y) h
    simp only [q.output] at e
    exact e
  rintro ⟨⟩

end PolylogExtractors.JointCells.PairBox

end

/-! ## Product fibers for a numerical sum with the other support index fixed -/

section

open Classical Finset
namespace PolylogExtractors.JointCells.SumRead

variable {p : CellCase} (q : SumRead p)
  (X : Word p.k₁ ↪ Word p.n) (Y : Word p.k₂ ↪ Word p.n)

theorem same (z : Word (q.s+q.e)) (x y x' : Word p.n) :
    let σ := (Stagger.pieces q.s q.e z).1
    let τ := (Stagger.pieces q.s q.e z).2
    let k := q.L σ x + q.L σ y
    q.atKey z (x'+y) = q.atKey z (x+y) ↔
      q.L σ x' = q.L σ x ∧ q.R τ k x' = q.R τ k x := by
  intro σ τ k
  simp only [atKey,(packSum q.len).injective.eq_iff,Prod.ext_iff,true_and,q.addL,q.addR,
    add_left_inj]
  unfold k σ τ
  by_cases h : q.L (Stagger.pieces q.s q.e z).1 x' = q.L (Stagger.pieces q.s q.e z).1 x <;>
    simp [h]

@[expose] def frame : Frame p .sum where
  key := request p p.n (q.s+q.e)
  X := X
  Y := Y
  G := q.G
  out z w := q.atKey z (X w.1 + Y w.2)
  index v := ((packSum q.len).symm v).1
  index_out z w := by simp only [atKey,Equiv.symm_apply_apply]
  g := q.g
  left z x := q.L (Stagger.pieces q.s q.e z).1 (X x)
  right z y := q.L (Stagger.pieces q.s q.e z).1 (Y y)
  fst z c x :=
    let σ := (Stagger.pieces q.s q.e z).1
    let τ := (Stagger.pieces q.s q.e z).2
    let k := q.L σ (X x) + c
    univ.filter fun u => q.L σ (X u) = q.L σ (X x) ∧ q.R τ k (X u) = q.R τ k (X x)
  snd _ _ y := {y}
  fibers := by
    intro s x y x' y'
    simp only [mem_filter,mem_univ,true_and,mem_singleton,CellCase.tag]
    constructor
    · rintro ⟨h,e⟩
      change y' = y at h
      subst y'
      exact ⟨(q.same s (X x) (Y y) (X x')).mp e, rfl⟩
    rintro ⟨h,e⟩
    subst y'
    exact ⟨rfl,(q.same s (X x) (Y y) (X x')).mpr h⟩
  separate := by
    intro x y x' y' e h
    change y' = y at e
    subst y'
    change X x' + Y y = X x + Y y at h
    rw [add_left_inj] at h
    exact Prod.ext (X.injective h) rfl

end PolylogExtractors.JointCells.SumRead

namespace PolylogExtractors.JointCells.SumBox

variable {p : CellCase} (q : SumBox p)
  (X : Word p.k₁ ↪ Word p.n) (Y : Word p.k₂ ↪ Word p.n)

theorem ready : (q.frame X Y).Ready :=
  ⟨q.pay.joint,q.pay.levels.trans (Nat.le_add_left _ _),rfl,le_rfl,q.pay.reserve,
    q.pay.cap,q.pay.four,(Nat.le_mul_of_pos_left _
      (by decide : 0 < 2)).trans q.pay.precision,le_rfl⟩

end PolylogExtractors.JointCells.SumBox

end

/-! ## A numerical sum with the second support index disclosed -/

section

open Classical
namespace PolylogExtractors.JointCells.Side

variable {s e g n m d u r : ℕ}
  {X : Side n s e g d} {Y : Word s → Word m → Word g}

theorem sum (l : X.Good u r) {k : ℕ} (h : uniformError Y k r) (hk : k ≤ m)
    (A : Word n → Word m → Word u)
    (T : Word s → Word e → Word g → Word d → Word m → Word u → ℝ)
    (t : ∀ a b c z y i, 0 ≤ T a b c z y i ∧ T a b c z y i ≤ 1) :
    (avg fun a => avg fun b => avg fun x => avg fun y =>
      T a b (X.label a x) (X.tail b (X.label a x + Y a y) x) y (A x y)) ≤
      (avg fun x => avg fun y => avg fun a => avg fun b => avg fun c =>
        avg fun z => T a b c z y (A x y)) + 20*(1/(2:ℝ)^r) := by
  have one := l.2 h hk (fun x => Equiv.addLeft x) A (fun a c y i b z => T a b c z y i)
    (fun _ _ _ _ _ _ => t _ _ _ _ _ _)
  have two := led fun b => l.first A (fun a c y i => avg fun z => T a b c z y i)
    (fun _ _ _ _ => unit_avg fun _ => t _ _ _ _ _ _)
  rw [Avg.interchange,Avg.interchange (fun b a => avg fun x => avg fun y =>
      avg fun c => avg fun z => T a b c z y (A x y))] at two
  rw [exchange (fun a b x y => avg fun c => avg fun z => T a b c z y (A x y))] at two
  exact one.trans (by linarith only [two,show 0 ≤ 1/(2:ℝ)^r by positivity])

end PolylogExtractors.JointCells.Side

end

/-! ## Translating a sum output after disclosure of the other summand -/

section

open Classical
namespace PolylogExtractors.JointCells.SumRead

variable {p : CellCase} (q : SumRead p)
  (X : Word p.k₁ ↪ Word p.n) (Y : Word p.k₂ ↪ Word p.n)

@[expose] def translated (σ : Word q.s) (τ : Word q.e) (c : Word q.g) (z : Word q.a)
    (y : Word p.n) : Answer p .sum :=
  let k := c + q.L σ y
  packSum q.len (Fin.append σ τ,k,z + q.R τ k y)

theorem translation (σ : Word q.s) (τ : Word q.e) (x y : Word p.n) :
    q.atKey (Fin.append σ τ) (x+y) = q.translated σ τ (q.L σ x)
      (q.R τ (q.L σ x + q.L σ y) x) y := by
  have e : Stagger.pieces q.s q.e (Fin.append σ τ) = (σ,τ) :=
    (Stagger.pieces q.s q.e).apply_symm_apply (σ,τ)
  simp only [atKey,e,translated,q.addL,q.addR]

theorem uniform_translation (F : Answer p .sum → ℝ) (y : Word p.n) :
    avg F = avg fun σ => avg fun τ => avg fun c => avg fun z => F (q.translated σ τ c z y) := by
  rw [pack_sum_avg q.len F]
  refine Avg.cong fun σ => Avg.cong fun τ => ?_
  rw [← Avg.reindex (Equiv.addRight (q.L σ y))]
  exact Avg.cong fun c => (Avg.reindex (Equiv.addRight (q.R τ (c + q.L σ y) y))
    (fun z => F (packSum q.len (Fin.append σ τ,c + q.L σ y,z)))).symm

theorem sum_fresh : (q.frame X Y).Fresh := by
  intro A T bound
  let U := fun σ τ c z y i => T (p.tag .sum y,i) (q.translated σ τ c z (Y y))
  have hk : p.small/4 ≤ p.k₂ := by unfold Context.small;omega
  have compare := Side.sum (q.first X) (q.second Y) hk A U (fun _ _ _ _ _ _ => bound _ _)
  change (avg fun s : Word (q.s+q.e) => avg fun x => avg fun y =>
      T (p.tag .sum y,A x y) (q.atKey s (X x + Y y))) ≤ _
  rw [key_avg]
  have eq (x y) := q.uniform_translation (T (p.tag .sum y,A x y)) (Y y)
  simp only [eq,translation]
  exact compare

end PolylogExtractors.JointCells.SumRead

end
