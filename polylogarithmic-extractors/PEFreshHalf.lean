module

public import PEMatchedTail

public section
noncomputable section

open PolylogExtractors.Compression renaming ind → bit

/-! # Shifts from two seeds and the common prefix -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

/-- The constant coefficients of y, yx, … in the power basis. -/
@[expose] def shift (j m : ℕ) (r : Word (deg j + deg j)) : Word m :=
  fun i => Bit.code j r (Pi.single i 1 : Word m)

/-- Divide the second field element by the first and retain the low bits. -/
@[expose] def quotient (j w : ℕ) (r : Word (deg j + deg j)) : Word w :=
  window w 0 (bits j (((bits j).symm (window (deg j) (deg j) r)) /
    ((bits j).symm (window (deg j) 0 r))))

namespace Plan

variable (p : Plan)

/-- Denominator coordinate of the scale `j` quotient in the common field encoding. -/
@[expose] def zCoord (j : ℕ) (T : K p.J) : K (p.eIndex j) :=
  (bits (p.eIndex j)).symm (window (p.e j) (p.zStart j) (p.encode T))

/-- Low 2s bits of the quotient of the second coordinate by the first. -/
@[expose] def prefixKey (j : ℕ) (x : Word p.L) : Word (p.s j+p.s j) :=
  quotient (p.eIndex j) (p.s j+p.s j) (window (p.eSize j) (p.zStart j) x)

/-- Randomize many prefixes with one common field element. -/
@[expose] def P (T : K p.J) : Word p.d :=
  window p.d 0 (p.encode T) +
    ∑ j : Fin p.t, shift (p.sIndex j.val) p.d (p.prefixKey j.val (p.encode T))

end Plan

end PolylogExtractors.MultiShift

end

/-! ## A single common line through the padded tail -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

namespace Plan

variable (p : Plan)

/-- Evaluate two address polynomials at the suffix bits selected for scale `j`. -/
@[expose] def keys (j : ℕ) (i : Word p.b) (z : Word (p.aSize j)) : Word (p.s j+p.s j) :=
  Interp.family (p.sIndex j) (arity j - 1) (p.s j+p.s j) (p.s j+p.s j)
    (window (p.s j) 0 i) z

/-- Scalar along the common line obtained by summing all suffix-dependent shifts. -/
@[expose] def alpha (a : Word p.addr) (i : Word p.b) : K p.J :=
  p.decode (∑ j : Fin p.t, shift (p.sIndex j.val) p.L
    (p.keys j.val i (window (p.aSize j.val) (p.aStart j.val) a)))

/-- Padded line direction generated from the first two field elements of the address. -/
@[expose] def direction (m : ℕ) (a : Word p.addr) : Word (p.padded m) :=
  shift p.vIndex (p.padded m) (window (p.v+p.v) 0 a)

/-- Multiply each complete block of the padded word by the same field scalar. -/
@[expose] def scaled (m : ℕ) (u : K p.J) (x : Word (p.padded m)) : Word (p.padded m) :=
  Strip.pack fun j : Fin (p.chunks m) => p.encode (u * p.decode (Strip.unpack x j))

/-- Keep the first `m` bits after scaling all field blocks. -/
@[expose] def proj (m : ℕ) (u : K p.J) (x : Word (p.padded m)) : Word m :=
  window m 0 (p.scaled m u x)

/-- Tail displacement along the address direction at the suffix's scalar. -/
@[expose] def W (m : ℕ) (a : Word p.addr) (i : Word p.b) : Word m :=
  p.proj m (p.alpha a i) (p.direction m a)

end Plan

end PolylogExtractors.MultiShift

end

/-! ## Projection of an intact block of a shifted tail -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

namespace Plan

variable (p : Plan)

theorem padded_bounds (m : ℕ) : m ≤ p.padded m ∧ p.padded m < m+p.L :=
  Readout.blocks m (d := p.L) (degree_pos _)

theorem proj_block {m j : ℕ} (hj : (j+1)*p.L ≤ m) (u : K p.J) (x : Word (p.padded m)) :
    p.decode (window p.L (j*p.L) (p.proj m u x)) =
      u * p.decode (window p.L (j*p.L) x) := by
  have h : j < p.chunks m :=
    Nat.lt_of_mul_lt_mul_right ((Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self j)
      (degree_pos p.J)).trans_le (hj.trans (p.padded_bounds m).1))
  rw [Nat.succ_mul] at hj
  rw [proj, Readout.Stream.in_prefix hj, Nat.mul_comm j]
  let i : Fin (p.chunks m) := ⟨j,h⟩
  change p.decode (window p.L (p.L*i.val) (p.scaled m u x)) =
    u * p.decode (window p.L (p.L*i.val) x)
  erw [← Strip.block (p.scaled m u x) i, ← Strip.block x i, scaled, Strip.read]
  exact LinearEquiv.symm_apply_apply _ _

theorem W_block {m j : ℕ} (hj : (j+1)*p.L ≤ m) (a : Word p.addr) (i : Word p.b) :
    p.decode (window p.L (j*p.L) (p.W m a i)) =
      p.alpha a i * p.decode (window p.L (j*p.L) (p.direction m a)) :=
  p.proj_block hj _ _

end Plan

end PolylogExtractors.MultiShift

end

/-! ## Reading complete coordinates from each half -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}

theorem nested {b d t : ℕ} (h : b+d ≤ m) (x : Word n) :
    window d b (window m t x) = window d (t+b) x := by
  funext k
  rw [window,digit,dite_eq_left (show b+k.val < m by omega)]
  simp only [window,Nat.add_assoc]

variable (p : MultiShift.Plan)
theorem route {j : ℕ} (h : (j+q)*p.L ≤ m) (a : Word p.addr) (i : Word p.b) :
    view p.encode q (window (q*p.L) (j*p.L) (p.W m a i)) =
      fun t => p.alpha a i * view p.encode q
        (window (q*p.L) (j*p.L) (p.direction m a)) t := by
  funext t
  have ht : t.val*p.L+p.L ≤ q*p.L := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ t.isLt
  rw [view_apply,view_apply,nested ht,nested ht,← add_mul]
  exact p.W_block ((Nat.mul_le_mul_right _
    (show j+t.val+1 ≤ j+q by omega)).trans h) a i

theorem lead_route (h : q*p.L+q*p.L ≤ m) (a : Word p.addr) (i : Word p.b) :
    view p.encode q (ends (q*p.L) (p.W m a i)).1 =
      fun t => p.alpha a i * view p.encode q
        (ends (q*p.L) (p.direction m a)).1 t := by
  simpa only [ends,zero_mul] using
    route p (j := 0) (q := q) (m := m) (by rw [zero_add];omega) a i

theorem late_route (h : q*p.L+q*p.L ≤ m) (a : Word p.addr) (i : Word p.b) :
    view p.encode q (ends (q*p.L) (p.W m a i)).2 =
      fun t => p.alpha a i * view p.encode q
        (ends (q*p.L) (p.direction m a)).2 t :=
  route p (j := q) (q := q) (by rwa [add_mul]) a i

end PolylogExtractors.Matched

end

/-! ## Only one polar value enters every offset -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}
variable (p : MultiShift.Plan)

/-- Field dot product of the first `q` blocks with the next `q`. -/
@[expose] def base (q : ℕ) (c : Word m) :=
  blocks p.encode q c

/-- Polar form of the tail and the direction selected by the address. -/
@[expose] def drift (q : ℕ) (a : Word p.addr) (c : Word m) :=
  against p.encode q c (p.direction m a)

/-- Quadratic increment along the indexed line with prescribed polar term `B`. -/
@[expose] def shift (q m : ℕ) (a : Word p.addr) (B : K p.J) (i : Word p.b) :=
  p.alpha a i * B + p.alpha a i ^ 2 * base p q (p.direction m a)

theorem scaled (h : q*p.L+q*p.L ≤ m) (a : Word p.addr) (i : Word p.b) :
    base p q (p.W m a i) = p.alpha a i ^ 2 * base p q (p.direction m a) := by
  unfold base blocks form pair
  rw [lead_route p h,late_route p h,mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  dsimp only
  rw [sq]
  ac_rfl

theorem polar_scaled (h : q*p.L+q*p.L ≤ m) (a : Word p.addr)
    (c : Word m) (i : Word p.b) :
    against p.encode q c (p.W m a i) = p.alpha a i * drift p q a c := by
  unfold drift against polar pair
  rw [lead_route p h,late_route p h,mul_add,mul_sum,mul_sum]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem translated (h : q*p.L+q*p.L ≤ m) (a : Word p.addr)
    (c : Word m) (i : Word p.b) :
    base p q (c+p.W m a i) =
      base p q c + shift p q m a (drift p q a c) i := by
  rw [base,blocks,ends_add,form_add]
  change base p q c + base p q (p.W m a i) + against p.encode q c (p.W m a i) = _
  rw [scaled p h,polar_scaled p h,shift]
  ac_rfl

end PolylogExtractors.Matched

end

/-! ## Factoring a character at a block boundary -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}

theorem phase_append (x y : Word n) (u v : Word m) :
    phase (Fin.append x u) (Fin.append y v) = phase x y * phase u v := by
  simp only [phase,Fin.sum_univ_add,Fin.append_left,Fin.append_right,Amplify.binary_mul]

theorem word_twice (x : Word n) : x+x = 0 := by
  funext i
  exact (show ∀ z : 𝔽, z+z=0 by decide) _

end PolylogExtractors.Matched

end

/-! ## Discarding exactly the suffix of the permutation -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}
variable (p : MultiShift.Plan)

/-- Prefix of length `d` paired with the original m-bit tail. -/
abbrev Input (m : ℕ) := Word p.d × Word m
/-- Address and translated tail retained after separating the suffix. -/
abbrev Kept (m : ℕ) := Word p.addr × Word m
/-- The b-bit index selecting a preimage of the retained pair. -/
abbrev Suffix := Word p.b

/-- Pack the suffix first and the address second into the prefix. -/
@[expose] def code (i : Suffix p) (a : Word p.addr) : Word p.d := Fin.append i a

/-- Read the first b bits as the suffix index and the rest as address. -/
@[expose] def parse (x : Word p.d) : Suffix p × Word p.addr :=
  (Fin.appendEquiv p.b p.addr).symm x

theorem unpack (i : Suffix p) (a : Word p.addr) : parse p (code p i a) = (i,a) :=
  (Fin.appendEquiv p.b p.addr).symm_apply_apply (i,a)

theorem repack (x : Word p.d) : code p (parse p x).1 (parse p x).2 = x :=
  (Fin.appendEquiv p.b p.addr).apply_symm_apply x

theorem cancel (x y : Word n) : x+y+y = x := by rw [add_assoc,word_twice,add_zero]

/-- Mask the prefix, separate the suffix index and translate the tail. -/
@[expose] def push (q : ℕ) (x : Input p m) : Kept p m × Suffix p :=
  let t := parse p (x.1+p.P (base p q x.2))
  ((t.2,x.2+p.W m t.2 t.1),t.1)

/-- Recover the input by undoing the tail translation before removing the prefix mask. -/
@[expose] def pull (q : ℕ) (y : Kept p m) (i : Suffix p) : Input p m :=
  let z := y.2+p.W m y.1 i
  (code p i y.1 + p.P (base p q z),z)

theorem forward (q : ℕ) (x : Input p m) : pull p q (push p q x).1 (push p q x).2 = x := by
  simp only [push,pull,cancel,repack]

theorem backward (q : ℕ) (y : Kept p m) (i : Suffix p) :
    push p q (pull p q y i) = (y,i) := by
  simp only [push,pull,cancel,unpack]

/-- Bijection separating each input into its retained pair and preimage index. -/
@[expose] def permute (q m : ℕ) : Input p m ≃ Kept p m × Suffix p where
  toFun := push p q
  invFun z := pull p q z.1 z.2
  left_inv := forward p q
  right_inv z := backward p q z.1 z.2

end PolylogExtractors.Matched

end

/-! ## Reading all selected preimages from two field elements -/

section

open Classical Finset

namespace PolylogExtractors.Matched
local notation "𝔽" => ZMod 2
open Tower
variable {q n m l j : ℕ}
variable (p : MultiShift.Plan)

/-- Mask the packed prefix using the prescribed base value and quadratic increment. -/
@[expose] def tag (q m : ℕ) (a : Word p.addr) (v b : K p.J) (i : Suffix p) :=
  code p i a + p.P (v + shift p q m a b i)

/-- Candidate preimage with a translated tail and prefix determined by two field values. -/
@[expose] def sample (q : ℕ) (a : Word p.addr) (v b : K p.J) (c : Word m)
    (i : Suffix p) : Input p m :=
  (tag p q m a v b i,c+p.W m a i)

theorem realize (h : q*p.L+q*p.L ≤ m) (a : Word p.addr) (c : Word m) (i : Suffix p) :
    sample p q a (base p q c) (drift p q a c) c i = pull p q (a,c) i := by
  simp only [sample,tag,pull,translated p h]

/-- Product of `F` over selected suffixes sharing the same base and polar values. -/
@[expose] def drawn (q : ℕ) (I : Finset (Suffix p)) (a : Word p.addr)
    (F : Input p m → ℝ) (c : Word m) (v b : Word p.L) : ℝ :=
  ∏ i ∈ I, F (sample p q a (p.decode v) (p.decode b) c i)

theorem draw (h : q*p.L+q*p.L ≤ m) (I : Finset (Suffix p)) (a : Word p.addr)
    (F : Input p m → ℝ) (c : Word m) :
    drawn p q I a F c (p.encode (base p q c)) (p.encode (drift p q a c)) =
      ∏ i ∈ I, F (pull p q (a,c) i) := by
  simp only [drawn,MultiShift.Plan.decode,MultiShift.Plan.encode,
    LinearEquiv.symm_apply_apply,realize p h]

/-- Average the product over a fresh base value while retaining the actual polar term. -/
@[expose] def redraw (q : ℕ) (I : Finset (Suffix p)) (a : Word p.addr)
    (F : Input p m → ℝ) (c : Word m) : ℝ :=
  avg fun v => drawn p q I a F c v (p.encode (drift p q a c))

end PolylogExtractors.Matched

end

/-! ## Passing from products of signs to level sets -/

section

open Classical Finset

namespace PolylogExtractors.Fresh
variable {n m l u d h k ρ : ℕ}

private theorem half {x y z t : ℝ} (e : 2*x = y+z) (a : |y| ≤ t) (b : |z| ≤ t) :
    |x| ≤ t := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp a
  obtain ⟨h₃,h₄⟩ := abs_le.mp b
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable {I X Y : Type} [Fintype X] [Fintype Y]

theorem tests (s : Finset I) (g : I → X → Y → Prop) (f : X → Y → ℝ) {t : ℝ}
    (hb : ∀ a ⊆ s, |∑ x, ∑ y, f x y * ∏ i ∈ a, sign (g i x y)| ≤ t) :
    |∑ x, ∑ y, f x y * ∏ i ∈ s, bit (g i x y)| ≤ t := by
  induction s using Finset.induction_on generalizing f with
  | empty => simpa only [prod_empty] using hb ∅ (empty_subset _)
  | @insert i s hi ih =>
    have h₀ := ih f (fun u hu => hb u (hu.trans (subset_insert _ _)))
    have h₁ := ih (fun x y => f x y * sign (g i x y)) (by
      intro u hu
      simpa only [prod_insert (mt (@hu i) hi),mul_assoc] using
        hb (insert i u) (insert_subset_insert i hu))
    refine half ?_ h₀ h₁
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [prod_insert hi]
    by_cases e : g i x y
    · simp only [bit,sign,ite_eq_left e,one_mul,mul_one,two_mul]
    · simp [bit,sign,e]

end PolylogExtractors.Fresh

end
