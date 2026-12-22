module

public import PEBriefSlope
public import PEMultiPickPassing

public section
noncomputable section

/-! # Product path weights at fixed panel values -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Amplify

variable {I J X Y : Type} [LinearOrder I] [Fintype I] [LinearOrder J] [Fintype J]
  [Fintype X] [Fintype Y] {μ : ℝ} {S U : Finset I} {k e f l d : ℕ}

theorem passing_cells (hμ : 0 ≤ μ) (hm : μ < 1) (sub : U ⊆ S)
    (t : Run I J X) (u : Run I J Y) (x : X) (y : Y)
    (p : X → ℝ) (q : Y → ℝ)
    (a : X → Lex (U × J) → Site e f l) (b : Y → Lex (U × J) → Site e f l)
    (ht : t U x = cellChecks p a x) (hu : u U y = cellChecks q b y)
    (tag : Lex (U × J) → Word (e/2))
    (sep : ∀ i j, tag i = tag j → (ofLex i).2 = (ofLex j).2)
    (mul : Word f → Word f → Word f) (c : Word (e/2) → Word e → Word f)
    (π : Word f →ₗ[ZMod 2] Word d) (B : Lex (U × J) → Finset (Word d))
    (miss : ∀ i, read mul c π tag a b i (x,y) ∉ B i) :
    prob (tensor (pathWeight μ)) (fun ω => nice S k ω ∧
      ∀ i ∈ U, ¬ dropRow (scan t x) (scan u y) (20*k) U i ω) ≤
    fixedScore mul c π p q a b tag B (fun _ => True) μ (x,y) := by
  refine passing hμ hm sub t u x y tag sep
    (fun i z => markCenter μ (B i) (read mul c π tag a b i z))
    (fun i => markCenter_miss (miss i)) (admissible p q a b tag (fun _ => True)) ?_
  intro T inj hl hr
  refine ⟨trivial,inj,?_,?_⟩
  · intro i hi
    change cellChecks p a x _ _
    rw [← ht]
    exact hl i hi
  intro i hi
  change cellChecks q b y _ _
  rw [← hu]
  exact hr i hi

end PolylogExtractors.Mosaic.Joint

end

/-! ## At each deletion freeze precisely the remaining panels -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Amplify Tower
local notation "𝔽" => ZMod 2

variable {R I X Y : Type} [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l d n : ℕ} {p : X → ℝ} {q : Y → ℝ}
  {mul : Word f → Word f → Word f} {c : Word (e/2) → Word e → Word f}
  {π : Word f →ₗ[𝔽] Word d} {μ : ℝ} {P : FoldLayout j e f l}
  {tag : GridIndex (deg j) ↪ Word (e/2)}
  {word : R → I} {row : R → Cuts.State (deg j)}

theorem board_charge (hμ : 0 ≤ μ) (hm : μ < 1) {S U : Finset R} (sub : U ⊆ S)
    (p : X → ℝ) (q : Y → ℝ) (F : X → I → Word n) (L : Y → I → Word n)
    (x : X) (y : Y) (B : Bins U j e f l d)
    (miss : ∀ i, read mul c π (cellTag tag (inside row U))
      (cellView P (inside word U) F) (cellView P (inside word U) L) i (x,y) ∉
       B (panelView P (inside word U) (inside row U) F x)
         (panelView P (inside word U) (inside row U) L y) i) :
    prob (tensor (pathWeight μ)) (fun ω => nice S (deg j) ω ∧ ∀ i ∈ U,
      ¬ dropRow (scan (checks P word row F p) x) (scan (checks P word row L q) y)
        (20*deg j) U i ω) ≤
    rowScore mul c π P tag (inside word U) (inside row U) F L p q B (fun _ => True) μ x y := by
  let u := panelView P (inside word U) (inside row U) F
  let v := panelView P (inside word U) (inside row U) L
  let a := cellView P (inside word U) F
  let b := cellView P (inside word U) L
  let τ := cellTag tag (inside row U)
  have sep : ∀ i h, τ i = τ h → (ofLex i).2 = (ofLex h).2 := by
    intro i h eq
    exact (cellTag_eq (tag := tag) (row := inside row U) (u := i) (v := h) eq).2
  exact passing_cells (k := deg j) hμ hm sub (checks P word row F p) (checks P word row L q)
    x y (freeze p u (u x)) (freeze q v (v y)) a b rfl rfl τ sep mul c π (B (u x) (v y)) miss

end PolylogExtractors.Mosaic.Joint

end

/-! ## A missed batch with no poor record leaves a large set of passing rows -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Amplify Tower
local notation "𝔽" => ZMod 2

variable {R I X Y : Type} [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l d n m : ℕ} {p : X → ℝ} {q : Y → ℝ}
  {mul : Word f → Word f → Word f} {c : Word (e/2) → Word e → Word f}
  {π : Word f →ₗ[𝔽] Word d} {μ : ℝ} {P : FoldLayout j e f l}
  {tag : GridIndex (deg j) ↪ Word (e/2)}
  {word : R → I} {row : R → Cuts.State (deg j)} {F : X → I → Word n}
  {L : Y → I → Word n} {S : Finset R} {x : X} {y : Y}

/-- Some `nice` sample gives sparse scans in at least `m` rows under some schedule. -/
@[expose] def poorSample (P : FoldLayout j e f l) (p : X → ℝ) (F : X → I → Word n)
    (word : R → I) (row : R → Cuts.State (deg j)) (S : Finset R) (m : ℕ) (x : X) :=
  ∃ ω, nice S (deg j) ω ∧ tooMany S m
    (sparse (scan (checks P word row F p) x) (2*exceptions (deg j))) ω

/-- Every subfamily of `S` has all cell readings outside its panel-dependent bins. -/
@[expose] def missedCells (mul : Word f → Word f → Word f)
    (c : Word (e/2) → Word e → Word f) (π : Word f →ₗ[𝔽] Word d)
    (P : FoldLayout j e f l) (tag : GridIndex (deg j) ↪ Word (e/2))
    (word : R → I) (row : R → Cuts.State (deg j))
    (F : X → I → Word n) (L : Y → I → Word n)
    (B : (U : Finset R) → Bins U j e f l d) (S : Finset R) (x : X) (y : Y) :=
  ∀ U ⊆ S, ∀ i, read mul c π (cellTag tag (inside row U))
      (cellView P (inside word U) F) (cellView P (inside word U) L) i (x,y) ∉
       B U (panelView P (inside word U) (inside row U) F x)
         (panelView P (inside word U) (inside row U) L y) i

theorem retain (hk : IndexRange n (deg j)) (hμ : 0 < μ) (hm : μ ≤ 1/2)
    (rate : (2:ℝ)^deg j * μ ≤ deg j) (small : S.card ≤ n^8)
    (hg : 2 + (10*scale n)*S.card ≤ lostBits (deg j)*m)
    {B : (U : Finset R) → Bins U j e f l d}
    (miss : missedCells mul c π P tag word row F L B S x y)
    (left : ¬ poorSample P p F word row S m x) (right : ¬ poorSample P q L word row S m y) :
    1/4 ≤ (2:ℝ)^S.card * ∑ U ∈ largeParts S m,
      rowScore mul c π P tag (inside word U) (inside row U) F L p q (B U)
        (fun _ => True) μ x y ^ 2 := by
  have h1 := hm.trans_lt (by norm_num : (1:ℝ)/2 < 1)
  refine scan_keep hμ.le h1.le (scan_past (checks P word row F p) x)
    (scan_past (checks P word row L q) y) S m (by positivity) (scan_cost hk rate)
    (schedule_cost hk small hg) (nice S (deg j))
    (likely hk hμ.le h1.le (by simp [Cuts.State]) rate small)
    (fun ω good bad => left ⟨ω,good,bad⟩) (fun ω good bad => right ⟨ω,good,bad⟩)
    _ ?_
  intro U hu
  have sub := mem_powerset.mp (mem_filter.mp hu).1
  exact board_charge hμ.le h1 sub p q F L x y (B U) (miss U sub)

end PolylogExtractors.Mosaic.Joint

end

/-! ## A readout for the mixed grid -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic

local notation "𝔽" => ZMod 2
variable {I J B K X Y : Type} [Field K] [Algebra 𝔽 K] [Fintype B] {d e f l : ℕ}

/-- Bits for one address and `l` pairs of data words. -/
@[expose] def siteBits (e f l : ℕ) := e + 2*f*l

theorem site_card (e f l : ℕ) : Fintype.card (Site e f l) = 2^siteBits e f l := by
  have word (n : ℕ) : Fintype.card (Word n) = 2^n := by
    rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]
  rw [Fintype.card_prod,word,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,word,
    ← pow_add,← pow_mul,← pow_add,siteBits,two_mul]

theorem panel_card [DecidableEq B] (e f l : ℕ) :
    Fintype.card (B → Site e f l) = 2^(Fintype.card B * siteBits e f l) := by
  rw [Fintype.card_fun,site_card,← pow_mul,mul_comm]

/-- Cell tests on mixed outputs, sharing each side's panel across the row. -/
@[expose] def Mixer.readout (M : Mixer I J B K e f l d) (hit : I → J → Word d → Prop)
    (x : X → Slot I J B → Site e f l) (y : Y → Slot I J B → Site e f l) :
    Readout I J X Y (B → Site e f l) (Site e f l) where
  left i u b := x u ⟨i,.inr b⟩
  right i v b := y v ⟨i,.inr b⟩
  cell i j u := x u ⟨i,.inl j⟩
  other i j v := y v ⟨i,.inl j⟩
  test i j a b z w := hit i j (M.enc (
    M.π (taggedProduct M.mul M.coeff (M.tag ⟨i,.inl j⟩) (z+w)) +
    ∑ h, M.A j h * M.π (taggedProduct M.mul M.coeff (M.tag ⟨i,.inr h⟩) (a h + b h))))

end PolylogExtractors.Mosaic

end

/-! ## Moving frozen bundle contributions into the cell hit sets -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic
local notation "𝔽" => ZMod 2

variable {I J B K X Y U : Type} [Field K] [Algebra 𝔽 K] [Fintype B]
  {d e f l : ℕ}

/-- Linear projection to the mixing field followed by binary encoding. -/
@[expose] def Mixer.window (M : Mixer I J B K e f l d) : Word f →ₗ[𝔽] Word d :=
  M.enc.toLinearMap.comp M.π

/-- Encoded contribution of the paired panels to the mixed cell `(i,j)`. -/
@[expose] def Mixer.shift (M : Mixer I J B K e f l d) (i : I) (j : J)
    (a b : B → Site e f l) : Word d :=
  M.enc (∑ h, M.A j h * M.π
    (taggedProduct M.mul M.coeff (M.tag ⟨i,.inr h⟩) (a h + b h)))

/-- Words satisfying `P` after translation by `z`. -/
@[expose] def shifted (P : Word d → Prop) (z : Word d) : Finset (Word d) :=
  (univ.filter P).map (Equiv.addRight z).symm.toEmbedding

theorem shifted_mem (P : Word d → Prop) (z w : Word d) : w ∈ shifted P z ↔ P (w+z) := by
  simp only [shifted,mem_map_equiv,Equiv.symm_symm,mem_filter,mem_univ,true_and]
  rfl

/-- A bijection with `S × J` assigns each cell its row and column. -/
@[expose] def cellSlot {S : Finset I} (B : Type) (o : U ≃ S × J) : U ↪ Slot I J B :=
  ⟨fun u => ⟨(o u).1.val,.inl (o u).2⟩, by
    intro u v h
    exact o.injective (Prod.ext (Subtype.ext (congrArg Sigma.fst h))
      (Sum.inl.inj (congrArg (fun k : Slot I J B => k.2) h)))⟩

/-- Panel sites of the input restricted to rows in `S`. -/
@[expose] def panels (S : Finset I) (x : X → Slot I J B → Site e f l)
    (u : X) (i : S) (b : B) : Site e f l := x u ⟨i.val,.inr b⟩

/-- Cell labels in the order specified by the enumeration `o`. -/
@[expose] def cells {S : Finset I} (o : U ≃ S × J)
    (x : X → Slot I J B → Site e f l) (u : X) (v : U) : Site e f l := x u (cellSlot B o v)

theorem Mixer.readout_shift (M : Mixer I J B K e f l d) (hit : I → J → Word d → Prop)
    (x : X → Slot I J B → Site e f l) (y : Y → Slot I J B → Site e f l)
    {S : Finset I} (o : U ≃ S × J) (a b : S → B → Site e f l)
    (u : X) (v : Y) (ha : panels S x u = a) (hb : panels S y v = b) (k : U) :
    let i := (o k).1
    let j := (o k).2
    (M.readout hit x y).hit i.val j u v ↔
      M.window (taggedProduct M.mul M.coeff (M.tag (cellSlot B o k))
        (cells o x u k + cells o y v k)) ∈
        shifted (hit i.val j) (M.shift i.val j (a i) (b i)) := by
  subst a b
  intro i j
  rw [shifted_mem]
  dsimp only [Readout.hit,Mixer.readout]
  rw [map_add]
  rfl

end PolylogExtractors.Mosaic

end

/-! ## The actual miss event after freezing bundle readings -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

/-- Square grid mixer with `a`-bit indices and `3 * a`-bit outputs. -/
abbrev Engine (K : Type) [Field K] [Algebra (ZMod 2) K] (a e f l : ℕ) :=
  Mixer (Cuts.State a) (Cuts.State a) (BundleIndex a) K e f l (3*a)

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K]
  {j e f l n s a : ℕ}

/-- Cell acceptance sets translated back by the contributions of both panels. -/
@[expose] def bins (M : Engine K (deg j) e f l) (s : ℕ) (row : R → Cuts.State (deg j))
    (U : Finset R) : Bins U j e f l (3*deg j) :=
  fun u v i =>
    let r := (ofLex i).1
    let b := (ofLex i).2
    shifted (fineHit (deg j) s (row r.val) b) (M.shift (row r.val) b (u r) (v r))

theorem bins_size (M : Engine K (deg j) e f l) (row : R → Cuts.State (deg j)) (U : Finset R)
    (hs : 1 ≤ s) (ha : 4 ≤ deg j) (size : 3200*s ≤ 2^deg j)
    (u v : U → Panel j e f l) (i : BoardCell U j) :
    ((bins M s row U u v i).card : ℝ) = hitRate (deg j) s * 2^(3*deg j) := by
  simp only [bins,shifted,card_map,fine_card hs ha size,hitRate]
  exact (div_mul_cancel₀ _ (by positivity)).symm

theorem shifted_miss (P : FoldLayout j e f l) (M : Engine K (deg j) e f l)
    (word : R → I) (row : R → Cuts.State (deg j)) (F : X → I → Word n) (L : Y → I → Word n)
    {S : Finset R} {x : X} {y : Y}
    (empty : ∀ i ∈ S, (M.readout (fineHit (deg j) s) P.labels P.labels).count
      (F x (word i)) (L y (word i)) (row i) = 0) :
    missedCells M.mul M.coeff M.window P M.tag word row F L (bins M s row) S x y := by
  intro U sub i h
  obtain ⟨⟨r,b⟩,rfl⟩ := toLex.surjective i
  have eq := empty _ (sub r.property)
  unfold Readout.count at eq
  rw [card_eq_zero] at eq
  refine (notMem_empty b) (eq ▸ (mem_filter.mpr ⟨mem_univ _,?_⟩))
  dsimp only [Readout.hit,Mixer.readout]
  rw [map_add]
  exact (shifted_mem _ _ _).mp h

end PolylogExtractors.Mosaic.Joint

end

/-! ## Paying for the failed next tests in the two walks -/

section

namespace PolylogExtractors.Mosaic

/-- Combined allowance for exceptions from the two marginal tests. -/
@[expose] def missed (a : ℕ) := exceptions a + exceptions a

variable {a n H s : ℕ} {μ π : ℝ}

theorem IndexRange.walk (h : IndexRange n a) {x y r : ℕ} {p : ℝ}
    (hx : x ≤ n^4) (hr : r ≤ n^2) (hy : y ≤ n^2) (hp : (2:ℝ)^a*p ≤ y) :
    (x:ℝ)*((r*missed a+r*missed a:ℕ):ℝ)*p ≤ 1/2^lostBits a := by
  have hl := h.large
  have poly : x*r*4*y ≤ n^20 := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hx hr) (by omega : 4 ≤ n)) hy).trans ?_
    rw [← pow_add,← pow_succ,← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have eq : x*(r*missed a+r*missed a) = x*r*4*exceptions a := by unfold missed; ring
  rw [← Nat.cast_mul,eq]
  exact h.charge poly hp

theorem IndexRange.next_cell (h : IndexRange n a) (hh : H ≤ n) (spec : Calibration a s μ π) :
    (10*↑(a*emptyCount H):ℝ)*((emptyCount H*missed a+emptyCount H*missed a:ℕ):ℝ)*μ ≤ 1/4 := by
  have hl := h.large
  have q : emptyCount H ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul hl hh
  have x : 10*(a*emptyCount H) ≤ n^4 := by
    rw [← mul_assoc,show n^4 = n^2*n^2 by ring]
    exact Nat.mul_le_mul ((Nat.mul_le_mul (by omega) h.small).trans_eq (sq n).symm) q
  have y : a ≤ n^2 := h.small.trans (Nat.le_self_pow (by decide) n)
  have b := h.walk x q y spec.upper
  rw [Nat.cast_mul,Nat.cast_ofNat] at b
  exact b.trans (one_div_le_one_div_of_le (by norm_num)
    (by rw [show (4:ℝ) = 2^2 by norm_num]; exact pow_le_pow_right₀ one_le_two h.lost.1))

theorem IndexRange.next_row (h : IndexRange n a) (hs : s ≤ n) (spec : Calibration a s μ π) :
    (10*↑(400*s:ℕ):ℝ)*((missed a+missed a:ℕ):ℝ)*π ≤ 1/4 := by
  have hl := h.large
  have y : 400*s ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) hs
  have x : 10*(400*s) ≤ n^4 := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul (by omega : 10*400 ≤ n) hs).trans
      ((sq n).symm.trans_le (Nat.pow_le_pow_right (by omega) (by decide)))
  have b := h.walk x (Nat.one_le_pow _ _ (by omega) : 1 ≤ n^2)
    y (by push_cast; exact spec.last : (2:ℝ)^a*π ≤ ↑(400*s:ℕ))
  rw [one_mul,Nat.cast_mul,Nat.cast_ofNat] at b
  exact b.trans (one_div_le_one_div_of_le (by norm_num)
    (by rw [show (4:ℝ) = 2^2 by norm_num]; exact pow_le_pow_right₀ one_le_two h.lost.1))

end PolylogExtractors.Mosaic

end

/-! ## Passing tests after regrouping or relabeling the coordinates -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic
open Amplify Boxes

variable {I X A D U V : Type} [Fintype X] {p : X → ℝ} {a : I → X → A} {d : I → X → D}
  {a' : I → X → U} {d' : I → X → V} {ca cd u v : ℝ}

omit [Fintype X] in
private theorem weaker (hp : ∀ x, 0 ≤ p x) {f : X → A} {g : X → U}
    (eq : ∀ x y, g x = g y ↔ f x = f y) (h : ca ≤ u)
    {S : Finset X} {x : X} (test : labelCap p S f ca x) : labelCap p S g u x := by
  have same : (S.filter fun y => g y = g x) = S.filter fun y => f y = f x := by
    ext y
    simp only [mem_filter,eq]
  rw [labelCap,same]
  exact test.trans (mul_le_mul_of_nonneg_left h (nn hp S))

theorem mark_weaker (hp : ∀ x, 0 ≤ p x)
    (addr : ∀ i x y, a' i x = a' i y ↔ a i x = a i y)
    (data : ∀ i x y, d' i x = d' i y ↔ d i x = d i y)
    (ha : ca ≤ u) (hd : cd ≤ v) (x : X) (T : Finset I) (i : I)
    (test : markTest p a d ca cd x T i) : markTest p a' d' u v x T i := by
  have same : (univ.filter fun y => history a' d' T y = history a' d' T x) =
      univ.filter fun y => history a d T y = history a d T x := by
    ext y
    simp only [mem_filter,history_eq_iff,addr,data]
  simp only [markTest,same]
  exact ⟨weaker hp (addr i) ha test.1,weaker hp (data i) hd test.2⟩

theorem regular_weaker [Fintype I] (hp : ∀ x, 0 ≤ p x)
    (addr : ∀ i x y, a' i x = a' i y ↔ a i x = a i y)
    (data : ∀ i x y, d' i x = d' i y ↔ d i x = d i y)
    (ha : ca ≤ u) (hd : cd ≤ v) (B t : ℕ) :
    wt p (univ.filter fun x => ¬historyRegular (markTest p a' d' u v) B t x) ≤
      wt p (univ.filter fun x => ¬historyRegular (markTest p a d ca cd) B t x) := by
  refine up hp fun x hx => mem_filter.mpr ⟨mem_univ _,fun good => (mem_filter.mp hx).2 ?_⟩
  intro T ht
  refine le_trans (card_le_card ?_) (good T ht)
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, mt (mark_weaker hp addr data ha hd x T i)
    (mem_filter.mp hi).2⟩

end PolylogExtractors.Mosaic

end
