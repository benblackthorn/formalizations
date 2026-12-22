module

public import PEBorderTransfer

public section
noncomputable section

/-! # The cost of transferring every coefficient -/

section

open Classical Finset

namespace PolylogExtractors.Border
open Real
variable {H B t : ℕ} {e a : ℝ} {X Y : Type} [Fintype X] {r : X → Y} {keep : X → Prop}

theorem bill (ht : t ≤ H) (hb : 1 ≤ B)
    (he : e ≤ 1/2^(35*(H*B))) :
    ((t:ℝ)+1)*(charge H B*e) ≤ 1/2^H := by
  have hx : (t:ℝ)+1 ≤ 2^H := by
    exact_mod_cast le_trans (show t+1 ≤ 2^t from Nat.lt_two_pow_self)
      (Nat.pow_le_pow_right (by decide : 0 < 2) ht)
  have hd : 2^H*(charge H B*(1/2^(35*(H*B)))) ≤ 1/2^H := by
    rw [charge,budget, ← pow_mul,← mul_assoc,← pow_add,mul_one_div,
        div_le_div_iff₀ (by positivity) (by positivity),one_mul, ← pow_add]
    exact pow_le_pow_right₀ one_le_two (by
      have h := Nat.le_mul_of_pos_right H hb
      rw [Nat.mul_comm B H]
      omega)
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (show 0 ≤ charge H B by unfold charge budget;positivity))
      (by positivity : 0 ≤ (t:ℝ)+1))
    ((mul_le_mul_of_nonneg_right hx (by unfold charge budget;positivity)).trans hd)

theorem normalized (h : 1 ≤ H) (ha : 1 ≤ a) :
    1/2^H/a ≤ 1/(2^H*√a) ∧ 1/(2^H*√a) ≤ 1/2^H ∧ 1/(2^H*√a) ≤ 1/((H:ℝ)*√a) := by
  have hz := zero_lt_one.trans_le ha
  have hs : 1 ≤ √a := Real.one_le_sqrt.mpr ha
  have ht : √a ≤ a := by nlinarith only [Real.sq_sqrt hz.le,hs]
  have hh : (H:ℝ) ≤ 2^H := by exact_mod_cast (Nat.lt_two_pow_self (n:=H)).le
  rw [div_div]
  exact ⟨one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left ht (by positivity)),
    one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_right (by positivity) hs),
    one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg _))⟩

end PolylogExtractors.Border

end

/-! ## Pool prices separately on each disclosure -/

section

open Classical Finset

namespace PolylogExtractors.JointCells
open Real Border
variable {J R L H B : ℕ} {p : CellCase} {m : Mode} {A : Obs p} {a : ℝ}

theorem group (A : Obs p) (m : Mode) (f : ℝ → ℝ)
    (h : ∀ z : Fin (2^p.u) → ℝ, Feasible (load p) z →
      (∑ i, f (z i)) / ((↑(2^p.u:ℕ):ℝ)*load p) ≤ a) :
    avg (fun x : p.Trial m => f (mean A x.1)) / load p ≤ a := by
  rw [Avg.product]
  simp only [Avg.const]
  rw [Avg.product,← Avg.div]
  apply Avg.le
  intro t
  let e : Word p.u ≃ Fin (2^p.u) := Fintype.equivFinOfCardEq (TV.card _)
  let z := fun i => mean (m := m) A (t,e.symm i)
  have he : Feasible (load p) z := by
    refine ⟨fun i => (mean_bounds A (t,e.symm i)).1,?_⟩
    have h₀ : avg z = load p := (Avg.reindex e.symm _).trans (row_mean A m t)
    rw [avg,Fintype.card_fin] at h₀
    exact (div_eq_iff (by positivity)).mp h₀ |>.trans (mul_comm _ _)
  have hh := h z he
  rw [← Avg.reindex e.symm,avg,Fintype.card_fin,div_div]
  exact hh

end PolylogExtractors.JointCells

end

/-! ## Accuracy ledger for the Poisson model -/

section

open Classical Finset

namespace PolylogExtractors.JointCells
open Real Border
variable {J R L H B : ℕ} {p : CellCase} {m : Mode} {A : Obs p} {a : ℝ}

/-- Logarithmic input scale plus the observation and loss bits. -/
@[expose] def height (p : CellCase) := scale p.n + p.u + p.r
/-- Poisson comparison error allowance of 2^(-H) divided by the square root of the load. -/
@[expose] def allowance (p : CellCase) := 1/(2^p.H * √(load p))

theorem load_one (p : CellCase) : 1 ≤ load p := one_le_pow₀ one_le_two

theorem height_one (p : CellCase) : 1 ≤ height p := by unfold height scale; omega

theorem cap_mean (h : 4 ≤ p.H) (A : Obs p) (x : p.Row m) :
    mean A x ≤ extent p.H (height p) := by
  have t : (1:ℝ) ≤ p.H := by exact_mod_cast (by omega : 1 ≤ p.H)
  refine (mean_bounds A x).2.trans ?_
  unfold extent
  exact (pow_le_pow_right₀ one_le_two
    (show p.u+p.r ≤ height p by unfold height;omega)).trans
      (le_mul_of_one_le_left (by positivity) t)

theorem payment (h : 4 ≤ p.H) :
    ((p.H:ℝ)+1)*(charge p.H (height p)*ε p)/load p ≤ allowance p ∧
    ε p ≤ allowance p := by
  have he : 35*(p.H*height p) ≤ p.precision := by
    unfold CellCase.precision height
    rw [Nat.mul_assoc]
    omega
  have hh : ε p ≤ 1/2^(35*(p.H*height p)) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two he)
  obtain ⟨h₁,_,_⟩ := normalized (by omega : 1 ≤ p.H) (load_one p)
  refine ⟨(div_le_div_of_nonneg_right (bill le_rfl (height_one p) hh)
    (by unfold load;positivity)).trans h₁,?_⟩
  rw [div_div] at h₁
  refine hh.trans (le_trans (one_div_le_one_div_of_le (by unfold load;positivity) ?_) h₁)
  unfold load
  rw [← pow_add]
  apply pow_le_pow_right₀ one_le_two
  have hx := Nat.le_mul_of_pos_right p.H (height_one p)
  have hy := Nat.le_mul_of_pos_left (height p) (show 0 < p.H by omega)
  have hr : p.r ≤ height p := by unfold height; omega
  omega

end PolylogExtractors.JointCells

end

/-! ## Bounding the retained deficit by the Poisson profile and error terms -/

section

open Classical Finset

namespace PolylogExtractors.JointCells
open Real Border
variable {J R L H B : ℕ} {p : CellCase} {m : Mode} {A : Obs p} {a : ℝ}

theorem price (A : Obs p) (m : Mode) (h : 4 ≤ p.H) (sharp : Bool)
    (hh : sharp = true → 128*2^p.r ≤ p.H) :
    avg (fun x : p.Trial m =>
      Cost sharp p.H (mean A x.1) (loss (mean A x.1))) / load p ≤
      psi (2^p.u) (load p) + margin sharp p.H (load p) := by
  refine group A m (fun z => Cost sharp p.H z (loss z)) ?_
  intro z hz
  have ht : (↑(2^p.r:ℕ):ℝ) = load p := by simp [load]
  rw [← ht] at hz ⊢
  exact poisson_average (by positivity) (by omega) (one_le_pow₀ (by decide)) hz sharp hh

theorem good {Z : p.Trial m → ℕ} {keep : p.Trial m → Prop}
    (d : Law p m A Z keep) (h : 4 ≤ p.H) (hd : 4 ∣ p.H) (sharp : Bool)
    (hh : sharp = true → 128*2^p.r ≤ p.H) :
    avg (fun x => if keep x then pos (mean A x.1 - Z x) else 0) / load p ≤
      psi (2^p.u) (load p) + margin sharp p.H (load p) + allowance p := by
  have s := fun x : p.Row m => infinite_series h hd (height_one p)
    (mean_bounds A x).1 (cap_mean h A x) sharp (by
      intro hy
      have h₁ := hh hy
      have h₂ : 0 < 2^p.r := by positivity
      omega)
  have h₀ := transfer (keep := keep) (Z := Z) (r := Prod.fst)
    (target := fun x j => (mean A x)^j) (e:=ε p)
    (cost := fun x => Cost sharp p.H (mean A x) (loss (mean A x)))
    (z := fun x => mean A x) s (fun _ _ => trivial)
    (fun j hj w hw => by simpa only [target_eq] using d.moment j hj w hw)
  have ht := div_le_div_of_nonneg_right h₀ (show 0 ≤ load p by unfold load; positivity)
  rw [add_div] at ht
  exact ht.trans (add_le_add (price A m h sharp hh) (payment h).1)

end PolylogExtractors.JointCells

end

/-! ## Trading proof precision for the distance margin -/

section

open Classical Finset

namespace PolylogExtractors.JointCells
open Real Border
variable {J R L H B : ℕ} {p : CellCase} {m : Mode} {A : Obs p} {a : ℝ}

theorem loose (h : 4 ≤ p.H) (sharp : Bool) :
    margin sharp p.H (load p) + 3*allowance p ≤ fee sharp p.H (load p) := by
  obtain ⟨_,h₁,h₂⟩ := normalized (by omega : 1 ≤ p.H) (load_one p)
  unfold allowance
  cases sharp <;> simp only [margin,fee,Bool.false_eq_true,↓reduceIte,
    div_eq_mul_inv] at * <;> linarith

theorem to_profile (ht : p.H ≤ p.toContext.lack m) :
    psi (2^p.u) (load p) - Profile p m ≤ allowance p := by
  have e : (volume p m : ℝ) = 2^(p.toContext.lack m) * load p := by
    simp [volume,load,pow_add]
  have h : p.u ≤ p.toContext.lack m := Nat.le_add_left _ _
  have h₁ : (↑(2^p.u:ℕ):ℝ) * load p ≤ volume p m := by
    rw [e,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two h)
      (zero_le_one.trans (load_one p))
  exact (Bin.gap (by positivity) (load_one p) h₁ e.ge ht).2

theorem Represents.curve {d : ℝ} (r : Represents p m A d)
    (h : 4 ≤ p.H) (hd : 4 ∣ p.H) (sharp : Bool)
    (hh : sharp = true → min (volume p m) (128*2^p.r) ≤ p.H)
    (hp : p.H < p.toContext.lack m) :
    d ≤ Profile p m + fee sharp p.H (load p) := by
  obtain ⟨Z,keep,g,rfl⟩ := r
  have hv : p.H < volume p m :=
    (hp.trans_le (Nat.le_add_right _ p.r)).trans Nat.lt_two_pow_self
  have u := good g h hd sharp (fun t => by have h' := hh t; omega)
  have v := g.discarded.trans (payment h).2
  unfold deficit
  simp only [target_eq] at v ⊢
  have e : ∀ x : p.Trial m, pos (mean A x.1 - Z x) =
      (if keep x then pos (mean A x.1 - Z x) else 0) +
      (if keep x then 0 else pos (mean A x.1 - Z x)) := by
    intro x; split <;> simp
  rw [Avg.cong e,Avg.add,add_div]
  linarith only [u,v,to_profile hp.le,loose h sharp]

end PolylogExtractors.JointCells

end

/-! ## Dyadic seed lengths for the line and the prefixes -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

/-- A is the logarithmic error budget, M the size budget, b the suffix
length and t the number of scales. -/
structure Plan where
  /-- Ambient input length setting the logarithmic scale for the direction seed. -/
  n : ℕ
  /-- Logarithmic error budget shared across the dyadic scales. -/
  A : ℕ
  /-- Size budget for address blocks and the common field representation. -/
  M : ℕ
  /-- Suffix bits indexing preimages of each retained output. -/
  b : ℕ
  /-- Number of dyadic scales contributing shifts. -/
  t : ℕ

/-- Scale j is the (j+1)-st power of two. -/
@[expose] def arity (j : ℕ) := 2^(j+1)

namespace Plan

/-- Positive depth with bounds on arity, size budget and suffix length. -/
structure Valid (p : Plan) : Prop where
  depth : 1 ≤ p.t
  scales : 2^p.t ≤ 2*p.A
  budget : scale p.n + p.A*p.t ≤ p.M
  suffix : 2^p.t*p.b ≤ 2*p.A + 2^p.t*p.t

variable (p : Plan)

/-- Ceiling of 128A divided by the number of tests at scale `j`. -/
@[expose] def precision (j : ℕ) := (128*p.A + arity j - 1) / arity j

/-- Tower level for shift seeds, allowing for precision and the size budget. -/
@[expose] def sIndex (j : ℕ) :=
  level (p.precision j + 40 + Nat.clog 2 (2*p.M))

/-- Bits per field element in a shift seed at scale `j`. -/
abbrev s (j : ℕ) := deg (p.sIndex j)

/-- Tower level accommodating the quotient tests and their 128A precision margin. -/
@[expose] def eIndex (j : ℕ) := level (128*p.A + arity j * p.s j)

/-- Binary dimension of the field used for ratios at scale `j`. -/
abbrev e (j : ℕ) := deg (p.eIndex j)

/-- Tower level for the direction seed using the error budget and ambient length. -/
@[expose] def vIndex := level (256*(p.A+scale p.n))

/-- Bits per field element in the two-element direction seed. -/
abbrev v := deg p.vIndex

/-- Address bits for two polynomials with `arity j` coefficients each. -/
@[expose] def aSize (j : ℕ) := (p.s j+p.s j) * arity j

/-- Bits for the denominator and numerator of one field quotient. -/
@[expose] def eSize (j : ℕ) := p.e j+p.e j

/-- Offset after the direction seed and first k interpolation blocks. -/
@[expose] def aStart (k : ℕ) := p.v+p.v + ∑ j : Fin k, p.aSize j.val

/-- Total address length including the direction seed and all interpolation coefficients. -/
@[expose] def addr := p.aStart p.t

/-- Prefix length needed to store the suffix index and address. -/
@[expose] def d := p.b + p.addr

/-- Offset past the prefix and the first k quotient blocks. -/
@[expose] def zStart (k : ℕ) := p.d + ∑ j : Fin k, p.eSize j.val

/-- Tower level large enough for the prefix and every quotient block. -/
@[expose] def J := level (p.zStart p.t)

/-- Binary width of the common field and of each padded tail block. -/
abbrev L := deg p.J

/-- Number of L-bit blocks required to hold an m-bit tail. -/
@[expose] def chunks (m : ℕ) := (m+p.L-1)/p.L

/-- Tail length rounded up to a whole number of field blocks. -/
@[expose] def padded (m : ℕ) := p.chunks m * p.L

/-- Binary coordinate map for the common field of width L. -/
@[expose] def encode := bits p.J

/-- Interpret an L-bit block as an element of the common field. -/
@[expose] def decode := (bits p.J).symm

end Plan

end PolylogExtractors.MultiShift

end

/-! ## The finite model and its shift parameters -/

section

open Classical Finset

namespace PolylogExtractors.JointCells
open Real Border
variable {J R L H B : ℕ} {p : CellCase} {m : Mode} {A : Obs p} {a : ℝ}

/-- Derive the shift plan from the cell parameters and extraction mode. -/
@[expose] def plan (p : CellCase) (m : Mode) : MultiShift.Plan :=
  ⟨p.n, p.H * bits p m, size p m, suffix p m, layers p m⟩

/-- A volume bound and weighted binomial moment estimates. -/
structure Bounded (p : CellCase) (m : Mode) (A : Obs p)
    (Z : p.Trial m → ℕ) : Prop where
  bound : ∀ x, Z x ≤ volume p m
  moment : ∀ j ≤ min p.H (volume p m), ∀ w : p.Row m → ℝ, Weight w →
    |avg (fun x : p.Trial m =>
      w x.1 * (((Z x).choose j : ℝ) -
        (↑((volume p m).choose j) : ℝ) * (mean A x.1 / volume p m)^j))| ≤ 1/2^(35*(p.H*bits p m))

theorem volume_pos (p : CellCase) (m : Mode) : 0 < volume p m := by
  unfold volume; positivity

theorem volume_mean (A : Obs p) (x : p.Row m) : mean A x ≤ volume p m := by
  have h : p.u ≤ p.toContext.lack m := Nat.le_add_left _ _
  have e := Nat.add_le_add_right h p.r
  refine (mean_bounds A x).2.trans ?_
  rw [volume,Nat.cast_pow,Nat.cast_ofNat]
  exact pow_le_pow_right₀ one_le_two e

theorem bits_one (p : CellCase) (m : Mode) : 1 ≤ bits p m := Nat.le_add_right _ _

theorem volume_fit (h : 4 ≤ p.H) (m : Mode) :
    (volume p m:ℝ) ≤ extent p.H (bits p m) := by
  have ht : suffix p m ≤ Nat.log 2 p.H + bits p m := by unfold bits;omega
  have hh : 2^(Nat.log 2 p.H) ≤ p.H := Nat.pow_log_le_self 2 (by omega)
  unfold extent
  have hn : volume p m ≤ p.H * 2^bits p m := calc
    _ ≤ 2^(Nat.log 2 p.H + bits p m) := Nat.pow_le_pow_right (by decide) ht
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ hh
  exact_mod_cast hn

end PolylogExtractors.JointCells

end

/-! ## Dyadic costs for the product comparison -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

theorem arity_pos (j : ℕ) : 2 ≤ arity j :=
  (by decide : 2 ≤ 2^1).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem arity_double (j : ℕ) : arity j = 2 * 2^j := by rw [arity, pow_succ']

namespace Plan

variable (p : Plan)

/-- Permitted comparison error after j scales for at most 2^j samples. -/
@[expose] def err (j : ℕ) : ℝ := 2^(6*2^j) / 2^(64*p.A)

/-- Target bias of a nontrivial character of the shift at scale `j`. -/
@[expose] def eta (j : ℕ) : ℝ := 1/2^(p.precision j)

theorem err_pos (j : ℕ) : 0 < p.err j := by unfold err; positivity

theorem eta_pos (j : ℕ) : 0 < p.eta j := by unfold eta; positivity

theorem precision_price (j : ℕ) :
    128*p.A ≤ p.precision j * arity j ∧ p.precision j * arity j < 128*p.A + arity j := by
  have ha := arity_pos j
  have he := Nat.div_add_mod (128*p.A+arity j-1) (arity j)
  rw [Nat.mul_comm] at he
  have hr := Nat.mod_lt (128*p.A+arity j-1) (show 0 < arity j by omega)
  unfold precision
  omega

theorem eta_power (j : ℕ) : (p.eta j)^(2^j) ≤ (1:ℝ)/2^(64*p.A) := by
  rw [eta, div_pow, one_pow, ← pow_mul]
  apply Vary.cheaper
  have h := (p.precision_price j).1
  rw [arity, pow_succ, ← Nat.mul_assoc] at h
  omega

theorem err_lo (j : ℕ) : (1:ℝ)/2^(64*p.A) ≤ p.err j :=
  div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity)

theorem err_hi (h : p.Valid) : p.err p.t ≤ (1:ℝ)/2^(50*p.A) := by
  rw [err, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by have := h.scales; omega)

end Plan

end PolylogExtractors.MultiShift

end
