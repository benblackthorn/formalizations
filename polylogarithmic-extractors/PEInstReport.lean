module

public import PEDenseHashLengths

public section
noncomputable section

/-! # A common unbounded family for the three dense-source costs -/

section

namespace PolylogExtractors.Inst
open Classical Finset PolylogExtractors.Dense JointCells Maximum Density

/-- Each input has 16k bits. The dense side has rate 3/4 or 15/16. -/
abbrev level (k : ℕ) (high : Bool) := if high then 15*k else 12*k

/-- Logarithmic scale for `16k` input bits with four additional units of slack. -/
abbrev unitCost (k : ℕ) := scale (16*k)+4

/-- The first factor absorbs the H² charge at H = 512. -/
@[expose] def Room (M k : ℕ) :=
  64 ≤ k ∧ unitCost k ≤ k ∧ M*512^2*(unitCost k)^2 ≤ k

/-- Entropies covering the required costs paired with a choice of dense-side rate. -/
abbrev Cases (M : ℕ) := {k : ℕ // Room M k} × Bool

variable {M k : ℕ}

theorem sizes (M N : ℕ) : ∃ k, Room M k ∧ N ≤ k-3 := by
  let D := M*512^2+N+64
  obtain ⟨n,k,_,_,hn,hk⟩ := Examples.sizes 3 D 0
  have h : scale n+D ≤ k :=
    (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans hk
  have a : 2*(16*k) ≤ 2^(Nat.clog 2 (2*n)+4) := by
    rw [pow_add]
    have := Nat.le_pow_clog (by decide : 1 < 2) (2*n)
    omega
  have b : unitCost k ≤ scale n + D := by
    have := Nat.clog_le_of_le_pow a
    unfold unitCost scale D
    omega
  refine ⟨k,⟨by unfold D at h;omega,b.trans h,?_⟩,by unfold D at h;omega⟩
  refine le_trans ?_ hk
  rw [pow_succ' _ 2]
  exact Nat.mul_le_mul (by unfold D;omega) (Nat.pow_le_pow_left b 2)

end PolylogExtractors.Inst

end

/-! ## Parameters for both branches with error one quarter -/

section

namespace PolylogExtractors.Inst
open Classical Finset PolylogExtractors.Dense JointCells Maximum Density

/-- Rate margin separating the two branches at threshold `7/8`. -/
abbrev gap : ℝ := 1/8

/-- Two `16k`-bit inputs with entropies `k` and either `12k` or `15k`. -/
abbrev ctx (k : ℕ) (h : Bool) : Context := ⟨16*k,k,level k h,1,1⟩
/-- Dense hash instance losing two bits beyond the observation. -/
abbrev job (k : ℕ) (h : Bool) : HashJob := ⟨ctx k h,2⟩
/-- Length problem at error one quarter for either dense-side rate. -/
abbrev goal (k : ℕ) (h : Bool) : Goal := ⟨ctx k h,2⟩
/-- Cell experiment with two bits of additional loss and 512 factorial moments. -/
abbrev cell (k : ℕ) (h : Bool) : CellCase := ⟨ctx k h,2,512⟩

variable {M k : ℕ}

theorem levels (k : ℕ) (h : Bool) : 12*k ≤ level k h ∧ level k h ≤ 15*k := by
  unfold level
  split <;> omega

theorem dense_rate (w : Room M k) (h : Bool) :
    (1/2+gap)*(16*k:ℕ) + 4 ≤ level k h := by
  have a : (12:ℝ)*k ≤ level k h := by exact_mod_cast (levels k h).1
  have b : (64:ℝ) ≤ k := by exact_mod_cast w.1
  rw [Nat.cast_mul,Nat.cast_ofNat]
  unfold gap
  linarith only [a,b]

theorem branch (w : Room M k) (h : Bool) :
    ((3/4+gap)*(16*k:ℕ) ≤ level k h ↔ h = true) := by
  have a : (64:ℝ) ≤ k := by exact_mod_cast w.1
  cases h
  · simp only [gap,level,Bool.false_eq_true,↓reduceIte,Nat.cast_mul,Nat.cast_ofNat,iff_false]
    linarith only [a]
  simp only [gap,level,↓reduceIte,Nat.cast_mul,Nat.cast_ofNat,iff_true]
  linarith only [a]

theorem slack (w : Room M k) (h : Bool) : 4 ≤ 16*k - level k h + 1 := by
  have := w.1
  have := (levels k h).2
  omega

theorem long (w : Room M k) (h m : Bool) : k-3 ≤ (job k h).rev.length m 2 := by
  have a := (levels k h).1
  have b := w.1
  cases m <;> simp only [Context.length,HashJob.rev,Context.available,cond] <;> omega

end PolylogExtractors.Inst

end

/-! ## Joint admissibility for every choice of thresholds -/

section

namespace PolylogExtractors.Inst
open Classical Finset PolylogExtractors.Dense JointCells Maximum Density

variable {M k C : ℕ}

theorem pays (w : Room M k) (hc : C ≤ M) {a : ℕ}
    (h : a ≤ 512^2 * (unitCost k)^2) : C*a ≤ k := by
  refine (Nat.mul_le_mul hc h).trans ?_
  rw [← mul_assoc]
  exact w.2.2

theorem charge_cap (w : Room M k) (h : Bool) :
    (job k h).charge ≤ 512^2 * (unitCost k)^2 := by
  let a := scale (16*k)+1+2
  have b : readRatio a (16*k) ≤ unitCost k := by
    have c : a+1 ≤ k := by simpa only [unitCost,a,Nat.add_assoc] using w.2.1
    have d : max 1 ((16*k+a-1)/a) ≤ 2*(16*k) :=
      max_le (by omega) ((Nat.div_le_self _ _).trans (by omega))
    have := Nat.clog_mono_right 2 d
    unfold readRatio unitCost scale
    omega
  have f : 1 ≤ unitCost k := by unfold unitCost;omega
  change a*readRatio a (16*k) + 1 ≤ _
  calc
    _ ≤ a*unitCost k + unitCost k := Nat.add_le_add (Nat.mul_le_mul_left _ b) f
    _ = (unitCost k)^2 := by
      rw [← Nat.succ_mul,sq]
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)

theorem curve_cap (k : ℕ) (h : Bool) :
    cellCharge (cell k h) ≤ 512^2 * (unitCost k)^2 := by
  change 512^2 * (scale (16*k)+1+2) + 512*1 ≤ _
  have b : unitCost k ≤ (unitCost k)^2 := Nat.le_self_pow (by decide) _
  refine le_trans ?_ (Nat.mul_le_mul_left _ b)
  unfold unitCost
  omega

theorem length_cap (k : ℕ) :
    scale (16*k)+1+2+1 ≤ 512^2 * (unitCost k)^2 :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) (unitCost k)).trans (Nat.le_mul_of_pos_left _ (by decide))

end PolylogExtractors.Inst

end

/-! ## Shared inputs to the length, profile and dense hash evaluators -/

section

namespace PolylogExtractors.Inst
open Classical Finset PolylogExtractors.Dense JointCells Maximum Density

variable {M C : ℕ}

/-- Entropy of the shorter uniform support before padding. -/
abbrev short (x : Inst.Cases M) := x.1.val
/-- Entropy of the dense input selected by the rate flag. -/
abbrev other (x : Inst.Cases M) := level (short x) x.2
/-- Common input width, sixteen times the smaller entropy. -/
abbrev size (x : Inst.Cases M) := 16 * short x
/-- Sum output length after subtracting one observed bit and two additional bits. -/
abbrev output (x : Inst.Cases M) := short x - 3

theorem common (x : Inst.Cases M) :
    1 ≤ size x ∧ 2*short x ≤ size x ∧ other x ≤ size x ∧ (1/2+gap)*size x ≤ other x := by
  have a := x.1.property.1
  have b := (levels x.1.val x.2).2
  have c := dense_rate x.1.property x.2
  unfold size other short
  exact ⟨by omega,by omega,by omega,le_trans (le_add_of_nonneg_right (by positivity)) c⟩

/-- Use the instance’s cost bound to obtain an admissible length problem. -/
@[expose] def brief (hc : C ≤ M) (x : Inst.Cases M) : LengthCases gap C :=
  ⟨goal (short x) x.2, (common x).1, (common x).2.1, (common x).2.2.1, (common x).2.2.2,
    pays x.1.property hc (length_cap _)⟩

/-- Package the rate and cost bounds for the 512-moment error estimate. -/
@[expose] def precise (hc : C ≤ M) (x : Inst.Cases M) : CurveCases gap C :=
  ⟨cell (short x) x.2, (common x).1, (common x).2.1, (common x).2.2.1, (common x).2.2.2,
    show 4 ≤ 512 by decide, show 4 ∣ 512 by decide,
    pays x.1.property hc (curve_cap _ x.2)⟩

/-- Select the applicable rate hypothesis to construct a dense hash instance. -/
@[expose] def mixed (hc : C ≤ M) (x : Inst.Cases M) : HashCases gap C :=
  ⟨job (short x) x.2, (common x).1, (common x).2.1, (common x).2.2.1,
    (by
      by_cases u : x.2 = true
      · exact .inl ((branch x.1.property x.2).2 u)
      exact .inr (dense_rate x.1.property x.2)),
    pays x.1.property hc (charge_cap x.1.property x.2)⟩

end PolylogExtractors.Inst

end

/-! ## Coordinate subspaces and a two-sided one-bit report -/

section

namespace PolylogExtractors.Inst
open Classical Finset PolylogExtractors.Dense JointCells Maximum Density

variable {d n : ℕ}

/-- Push a uniform `d`-bit word through padding or truncation to length `n`. -/
abbrev law (n d : ℕ) : Word n → ℝ := marginalLaw (fair d) (window n 0)

theorem flat_law (a : d ≤ n) : Source (law n d) d ∧ Density.Triple (law n d) d 4 :=
  ⟨Density.pad_source (Examples.uniform le_rfl) a,Density.pad_triple _ (by omega)⟩

theorem positive (a : d ≤ n) (x : Word d) : 0 < law n d (window n 0 x) := by
  have hi : Function.Injective (window (n:=d) n 0) :=
    Function.LeftInverse.injective (g:=window d 0) (Density.crop_pad a)
  simp only [law,marginalLaw,hi.eq_iff,sum_ite_eq',mem_univ,↓reduceIte,fair]
  positivity

/-- Read the initial bit as a one-bit word. -/
abbrev bits (x : Word n) := window 1 0 x
/-- Reveal the parity of the two initial input bits. -/
abbrev report (x y : Word n) := bits x + bits y

theorem bit_witness (a : d ≤ n) (hd : 1 ≤ d) :
    ∃ x z : Word n, 0 < law n d x ∧ 0 < law n d z ∧ bits x ≠ bits z := by
  let x : Word d := 0
  let z : Word d := 1
  refine ⟨_,_,positive a x,positive a z,?_⟩
  intro e
  have h := congrFun e 0
  have hn : 0 < n := by omega
  have hp : 0 < d := by omega
  simp [bits,window,digit,hn,hp,x,z] at h

end PolylogExtractors.Inst

end

/-! ## A genuinely two-sided observation on the same pair of sources -/

section

namespace PolylogExtractors.Inst
open Classical Finset PolylogExtractors.Dense JointCells Maximum Density

variable {M n t : ℕ}

/-- The two products pick out the two possible first bits of y. -/
theorem on_parts (c : Word n → Word t) : OnParts c report 1 := by
  intro i z
  refine ⟨Word 1,inferInstance,fun _ => 1,
    fun v x => if bits x + v = z then 1 else 0,fun v y => if v = bits y then 1 else 0,
    ?_,?_,?_,?_⟩
  · simp
  · intro v x
    by_cases h : bits x + v = z <;> simp [h]
  · intro v y
    by_cases h : v = bits y <;> simp [h]
  intro x y _
  simp [mul_ite,report]

/-- Left input law with only the first `k` bits uniform. -/
abbrev left (x : Inst.Cases M) := law (size x) (short x)
/-- Right input law padded with zeros after the chosen dense prefix. -/
abbrev right (x : Inst.Cases M) := law (size x) (other x)

/-- Source and rate bounds with a permitted observation varying in both inputs on support. -/
@[expose] def Valid (i : Inst.Cases M) :=
  Source (left i) (short i) ∧ Source (right i) (other i) ∧
  Density.Triple (right i) (other i) 4 ∧ Large gap (job (short i) i.2) (right i) ∧
  ((3/4+gap)*size i ≤ other i ↔ i.2 = true) ∧
  4 ≤ size i - other i + 1 ∧ 1 ≤ output i ∧
  (∀ m, output i ≤ (job (short i) i.2).rev.length m 2) ∧
  (∀ c : Word (size i) → Word (Dense.width gap (size i)), OnParts c report 1) ∧
  ∃ x y a b, 0 < left i x ∧ 0 < right i y ∧ 0 < left i a ∧ 0 < right i b ∧
    report x y ≠ report a y ∧ report x y ≠ report x b

theorem valid (i : Inst.Cases M) : Valid i := by
  have h : 64 ≤ short i := i.1.property.1
  have e : short i ≤ size i := by unfold size;omega
  have r := (common i).2.2.1
  have v := (flat_law r).2
  have z : 12*short i ≤ other i := (levels _ _).1
  obtain ⟨x,a,x₀,a₀,hx⟩ := bit_witness e (by omega)
  obtain ⟨y,b,y₀,b₀,hy⟩ := bit_witness r (by omega)
  exact ⟨(flat_law e).1,(flat_law r).1,v,
    (by
      by_cases u : i.2 = true
      · exact .inl ((branch i.1.property i.2).2 u)
      exact .inr ⟨4,le_rfl,by simpa using dense_rate i.1.property i.2,v⟩),
    branch i.1.property i.2,Inst.slack i.1.property i.2,by unfold output;omega,
    long i.1.property i.2,on_parts,x,y,a,b,x₀,y₀,a₀,b₀,
    fun w => hx (add_right_cancel w),fun w => hy (add_left_cancel w)⟩

end PolylogExtractors.Inst

end
