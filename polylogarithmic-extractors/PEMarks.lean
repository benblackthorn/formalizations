module

public import PEMixed

public section
noncomputable section

/-! # Address the points in a fiber without conditioning the distinguished pair -/

section

open Classical

namespace PolylogExtractors

namespace Ordered

open Finset

variable {X Y : Type} [Fintype X] [Fintype Y] {j n d t : ℕ}

/-- A partial bijection from a fixed address space, totalized at unused addresses. -/
structure Slots (I : Type) (R : X → Prop) where
  /-- Value read at this address, arbitrary outside the live addresses. -/
  read : I → X
  /-- Used addresses. -/
  live : I → Prop
  /-- Used addresses have distinct entries. -/
  unique : ∀ a b, live a → live b → read a = read b → a = b
  /-- A point is in the fiber exactly when it has a live address. -/
  covers : ∀ x, R x ↔ ∃ a, live a ∧ read a = x

namespace Slots

variable {I J : Type} {R : X → Prop} {S : Y → Prop}

theorem exists_slots [Nonempty X] [Fintype I]
    (h : Nat.card {x // R x} ≤ Fintype.card I) : Nonempty (Slots I R) := by
  rw [Nat.card_eq_fintype_card] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  let l := fun a => ∃ x, e x = a
  let f := fun a => if g : l a then g.choose.val else Classical.arbitrary X
  have m (a : I) (p : l a) : f a = p.choose.val := by
    simp [f,p]
  refine ⟨⟨f,l,?_,?_⟩⟩
  · intro a b p q e'
    rw [m a p,m b q] at e'
    exact p.choose_spec.symm.trans ((congrArg e (Subtype.ext e')).trans q.choose_spec)
  · intro x
    constructor
    · intro hx
      let y : {x // R x} := ⟨x,hx⟩
      have hy : l (e y) := ⟨y,rfl⟩
      exact ⟨e y,hy,(m _ hy).trans (congrArg Subtype.val (e.injective hy.choose_spec))⟩
    rintro ⟨a,g,rfl⟩
    rw [m a g]
    exact g.choose.property

/-- Number the two fibers independently. -/
@[expose] def prod (a : Slots I R) (b : Slots J S) :
    Slots (I × J) (fun z : X × Y => R z.1 ∧ S z.2) where
  read t := (a.read t.1,b.read t.2)
  live t := a.live t.1 ∧ b.live t.2
  unique i j l k e := Prod.ext (a.unique _ _ l.1 k.1 (congrArg Prod.fst e))
    (b.unique _ _ l.2 k.2 (congrArg Prod.snd e))
  covers x := by
    rw [a.covers,b.covers]
    constructor
    · rintro ⟨⟨i,l,g⟩,⟨j,k,h⟩⟩
      exact ⟨(i,j),⟨l,k⟩,Prod.ext g h⟩
    rintro ⟨t,⟨l,k⟩,h⟩
    exact ⟨⟨t.1,l,congrArg Prod.fst h⟩,⟨t.2,k,congrArg Prod.snd h⟩⟩

theorem lists [Fintype I] (a : Slots I R) (P : Finset X) (A : X → Prop)
    (g : ∀ x, x ∈ P ↔ R x ∧ A x) (f : (Fin j → X) → ℝ) :
    total P f = ∑ t : Fin j → I,
      if Function.Injective t ∧ (∀ i, a.live (t i)) ∧ (∀ i, A (a.read (t i))) then
        f (a.read ∘ t) else 0 := by
  rw [total,← sum_filter,← sum_filter]
  symm
  refine sum_bij (fun t _ => a.read ∘ t) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    obtain ⟨_,i,l,k⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_univ _,fun _ _ h => i (a.unique _ _ (l _) (l _) h),
      fun z => (g _).mpr ⟨(a.covers _).mpr ⟨_,l z,rfl⟩,k z⟩⟩
  · intro t ht v hv e
    exact funext fun i => a.unique _ _ ((mem_filter.mp ht).2.2.1 i)
      ((mem_filter.mp hv).2.2.1 i) (congrFun e i)
  intro u hu
  obtain ⟨_,i,h⟩ := mem_filter.mp hu
  choose t l k using fun z => (a.covers _).mp ((g _).mp (h z)).1
  refine ⟨t,mem_filter.mpr ⟨mem_univ _,?_,l,?_⟩,funext k⟩
  · exact fun m n e => i ((k m).symm.trans ((congrArg a.read e).trans (k n)))
  intro z
  rw [k]
  exact ((g _).mp (h z)).2

end Slots
end Ordered
end PolylogExtractors

end

/-! ## Evaluating Frobenius powers modulo a relative trinomial root -/

section

open Classical

namespace PolylogExtractors

namespace Vertex

open Finset Tower Polynomial

variable {n i j h k u r : ℕ}

theorem relative (j i : ℕ) : eval₂ (algebraMap (ZMod 2) (K (j+i)))
    (alpha (j+i) ^ q i) (poly j) = 0 := by
  rw [expansion j,eval₂_add,eval₂_add,eval₂_X_pow,eval₂_X_pow,eval₂_one,
    ← pow_mul,← pow_mul]
  have a : q i*q j = q (j+i) := by rw [q,q,q,pow_add,mul_comm]
  have b : q i*deg j = deg (j+i) := by rw [deg,deg,← a]; ring
  rw [a,b,Tower.top,add_assoc,add_comm (alpha _ ^ q _ : K (j+i)),ZModModule.add_self]

/-- Within the larger field the smaller generator is a known power. -/
@[expose] def embed (j i : ℕ) : K j →+* K (j+i) :=
  AdjoinRoot.lift _ _ (relative j i)

theorem generator (j i : ℕ) : embed j i (alpha j) = alpha (j+i) ^ q i :=
  AdjoinRoot.lift_root _

/-- Encode the binary string as a single extension field element. -/
@[expose] def big (j i : ℕ) (x : Word n) : K (j+i) :=
  point x (alpha (j+i))

theorem distinct (j : ℕ) (a : n ≤ q i) : Function.Injective (big (n := n) j i) := by
  have f : q i ≤ deg (j+i) := by
    rw [deg,q,q,pow_add,← mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have b (x : Word n) (p : Fin n) :
      bits (j+i) (big j i x) ⟨p,p.isLt.trans_le (a.trans f)⟩ = x p := by
    simp only [big,point,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    have d (r : Fin n) := coordinate (j := j+i) r (r.isLt.trans_le (a.trans f))
    simp [d,Fin.val_inj]
  intro x y e
  funext p
  rw [← b x p,← b y p,e]

/-- One power, reduced explicitly by division of its exponent. -/
@[expose] def reduced (j i b : ℕ) : (K j)[X] :=
  monomial (b % q i) (alpha j ^ (b / q i))

/-- One vertex polynomial for the h-th Frobenius power. -/
@[expose] def row (j i h : ℕ) (x : Word n) : (K j)[X] :=
  ∑ p, x p • reduced j i (p.val*2^h)

theorem row_degree (x : Word n) (j i h : ℕ) :
    (row j i h x).natDegree ≤ q i - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro p _
  refine (natDegree_smul_le _ _).trans ?_
  apply (natDegree_monomial_le _).trans
  exact Nat.le_sub_one_of_lt (Nat.mod_lt _ (Tower.pos i))

theorem row_add (j i h : ℕ) (x y : Word n) : row j i h (x+y) = row j i h x + row j i h y :=
  by simp [row,add_smul,sum_add_distrib]

theorem reduce_eval (j i b : ℕ) :
    eval₂ (embed j i) (alpha (j+i)) (reduced j i b) = alpha (j+i) ^ b := by
  rw [reduced,eval₂_monomial,map_pow,generator,← pow_mul,← pow_add,
    add_comm (q i * _),Nat.mod_add_div]

theorem power (j i h : ℕ) (x : Word n) :
    eval₂ (embed j i) (alpha (j+i)) (row j i h x) = big j i x ^ 2^h := by
  have : CharP (K (j+i)) 2 := by
    constructor
    intro d
    let φ := algebraMap (ZMod 2) (K (j+i))
    rw [← map_natCast φ, map_eq_zero_iff φ φ.injective]
    exact CharP.cast_eq_zero_iff (ZMod 2) 2 d
  have : ExpChar (K (j+i)) 2 := .prime Nat.prime_two
  rw [row,eval₂_finsetSum,big,point,← iterateFrobenius_def,map_sum]
  apply sum_congr rfl
  intro p _
  rcases Bit.cases (x p) with b|b
  · rw [b,zero_smul,zero_smul,eval₂_zero,map_zero]
  rw [b,one_smul,one_smul,reduce_eval,iterateFrobenius_def,pow_mul]

end Vertex
end PolylogExtractors

end

/-! ## Distinct exponents after Frobenius substitution -/

section

open Classical

namespace PolylogExtractors

namespace Vertex

open Finset Tower Polynomial

variable {n i j h k u r : ℕ}

/-- A multilinear polynomial evaluated at a tuple of field elements. -/
@[expose] def value (c : Word r → K j) (v : Fin r → K j) :=
  ∑ a, c a * ∏ t, v t ^ (a t).val

/-- A multilinear polynomial evaluated on all r remainders. -/
@[expose] def test (i : ℕ) (c : Word r → K j) (x : Word n) :=
  ∑ a, C (c a) * ∏ t : Fin r, row j i t x ^ (a t).val

/-- The auxiliary univariate polynomial over the large field. -/
@[expose] def finalPoly (i : ℕ) (c : Word r → K j) : (K (j+i))[X] :=
  ∑ a, monomial (number a) (embed j i (c a))

theorem degree (i : ℕ) (c : Word r → K j) :
    (finalPoly i c).natDegree ≤ 2^r :=
  natDegree_sum_le_of_forall_le _ _ fun a _ =>
    (natDegree_monomial_le _).trans (Place.number_bound a).le

theorem nonzero (i : ℕ) {c : Word r → K j} (h : c ≠ 0) : finalPoly i c ≠ 0 := by
  intro f
  apply h
  funext a
  apply (embed j i).injective
  have s := congrArg (fun p : (K (j+i))[X] => p.coeff (number a)) f
  simp only [finalPoly,finsetSum_coeff,coeff_monomial,Finsupp.single_apply,
    Place.inj.eq_iff,coeff_zero] at s
  simpa using s

theorem final_eval (i : ℕ) (c : Word r → K j) (x : Word n) :
    eval (big j i x) (finalPoly i c) =
    eval₂ (embed j i) (alpha (j+i)) (test i c x) := by
  let f := eval₂RingHom (embed j i) (alpha (j+i))
  change _ = f (test i c x)
  rw [test,map_sum,finalPoly,eval_finsetSum]
  have pow (t : Fin r) : f (row j i t x) = big j i x ^ 2^t.val := power _ _ _ _
  apply sum_congr rfl
  intro a _
  rw [eval_monomial,map_mul,map_prod]
  have g : f (C (c a)) = embed j i (c a) := eval₂_C _ _
  rw [g]
  simp_rw [map_pow,pow,← pow_mul]
  rw [prod_pow_eq_pow_sum,number]
  congr 2
  exact sum_congr rfl fun t _ => mul_comm _ _

end Vertex
end PolylogExtractors

end

/-! ## List recovery from projections of one word -/

section

open Classical

namespace PolylogExtractors

namespace Vertex

open Finset Tower Polynomial

variable {n i j h k u r : ℕ}

/-- Interpret a word as a tuple from the small field. -/
@[expose] def decode (j r : ℕ) (y : Word (r*deg j)) :=
  fun t : Fin r => (bits j).symm (Strip.unpack y t)

variable {I : Type} [Fintype I]

end Vertex
end PolylogExtractors

end

/-! ## Evaluating a vertex projection in polynomial time -/

section

open Classical

namespace PolylogExtractors

namespace Vertex

open Finset Tower Polynomial

variable {n i j h k u r : ℕ}

theorem row_eval (j i h : ℕ) (x : Word n) (z : K j) :
    eval z (row j i h x) =
    ∑ p : Fin n, x p • (alpha j ^ (p.val*2^h/q i) * z ^ (p.val*2^h%q i)) := by
  rw [row,eval_finsetSum]
  apply sum_congr rfl
  intro p _
  rcases Bit.cases (x p) with b|b <;> simp [b,reduced,eval_monomial]

end Vertex

namespace Program

open Tower

variable {X : Type} {n m i j r t k h : X → ℕ} {v : X → ℕ → ℕ}
  {z : (x : X) → K (j x)} {y : (x : X) → Word (m x)}

theorem monomialK
    (s : Small n v (fun x => q (j x))) (u : Small n v (fun x => q (i x)))
    (a : Program n v (fun x => encoded (z x))) (b : Program n v k) :
    Program n v (fun x => encoded
      (alpha (j x) ^ (k x / q (i x)) * z x ^ (k x % q (i x)))) := by
  have r : Small n v (fun x => k x % q (i x)) :=
    ⟨b.mod u.p,u.b.of_le fun _ => (Nat.mod_lt _ (Tower.pos _)).le⟩
  exact mulK s (rootPow s (b.div u.p)) (powK s a r)

theorem rowKValue
    (s : Small n v (fun x => q (j x))) (u : Small n v (fun x => q (i x)))
    (c : Small n v h) (d : Small n v m) (a : Program n v (fun x => encoded (z x)))
    (b : Program n v (fun x => number (y x))) :
    Program n v (fun x => encoded (Polynomial.eval (z x)
      (Vertex.row (j x) (i x) (h x) (y x)))) := by
  have e := monomialK (j := fun w : Steps m => j w.1) (i := fun w : Steps m => i w.1)
    (z := fun w : Steps m => z w.1) (s.ix m) (u.ix m) (a.ix m) (d.index.p.mul (c.ix m).shift)
  have f := scaleK (j := fun w : Steps m => j w.1)
    ((b.ix m).bit (i := fun z => z.2) d.index) e
  simp only [Vertex.row_eval]
  apply sumK (j := j) s.degree d
  exact f

end Program
end PolylogExtractors

end

/-! ## Marking heavy original projection values -/

section

open Classical

namespace PolylogExtractors

namespace Net

open Finset Tower

variable {n k j V h : ℕ}

variable {X Y : Type} [Fintype X] [Fintype Y] {μ : X → ℝ}

omit [Fintype Y] in
/-- A nonnegative weight has nonnegative marginals. -/
theorem marg_pos (p : ∀ x, 0 ≤ μ x) (f : X → Y) (y : Y) :
    0 ≤ marginalLaw μ f y := by
  unfold marginalLaw
  apply sum_nonneg
  intro x _
  split
  · exact p _
  · exact le_rfl

/-- A marginal preserves the sum of the weights. -/
theorem marg_sum (μ : X → ℝ) (f : X → Y) :
    ∑ y, marginalLaw μ f y = ∑ x, μ x := by
  unfold marginalLaw
  rw [sum_comm]
  simp

/-- Lists are made from the unconditional law. -/
@[expose] def heavy (μ : X → ℝ) (k : ℕ) (f : X → Y) :=
  univ.filter fun y => 1/(2:ℝ)^k < marginalLaw μ f y

/-- The unit mass bounds the number of heavy values at a site. -/
theorem short (p : Source μ h) (k : ℕ) (f : X → Y) : (heavy μ k f).card ≤ 2^k := by
  have l : ((heavy μ k f).card:ℝ)*(1/2^k) ≤ 1 := by
    calc
      _ = ∑ _ ∈ heavy μ k f, 1/(2:ℝ)^k := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ y ∈ heavy μ k f, marginalLaw μ f y :=
        sum_le_sum fun _ e => (mem_filter.mp e).2.le
      _ ≤ ∑ y, marginalLaw μ f y :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => marg_pos p.1 _ y
      _ = 1 := (marg_sum _ _).trans p.2.1
  rw [← mul_div_assoc,mul_one,div_le_one (by positivity)] at l
  exact_mod_cast l

end Net
end PolylogExtractors

end
