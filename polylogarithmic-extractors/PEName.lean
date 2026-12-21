module

public import PEHash
public import WalshRank
import WGeoParseval
import WWord

public section
noncomputable section

/-! # Walsh characters of binary words -/

section

open Classical

namespace PolylogExtractors

namespace Fourier

open Finset

variable {t : ℕ}

/-- Compatibility with the normalization in the product and sum estimates. -/
theorem walsh_eq (x y : Word t) : phase x y = WalshRank.walsh x y := by
  unfold phase sign WalshRank.walsh
  split <;> simp_all

/-- Interchanging the two inputs does not change the pairing. -/
theorem swap (w z : Word t) : phase w z = phase z w := by
  simp only [walsh_eq]
  exact WalshRank.walsh_symm w z

/-- Translation multiplies characters. -/
theorem add (x y z : Word t) : phase (x+y) z = phase x z * phase y z := by
  simp only [walsh_eq]
  exact WalshRank.walsh_add x y z

/-- The character group is also the binary cube. -/
theorem sum_input (r x y : Word t) : phase r (x+y) = phase r x * phase r y := by
  simp only [walsh_eq]
  exact WalshRank.walsh_add_right r x y

/-- The pairing only takes real signs as values. -/
theorem signs (x y : Word t) : phase x y = 1 ∨ phase x y = -1 := by
  unfold phase sign
  split <;> simp

@[simp] theorem abs_phase (x y : Word t) : |phase x y| = 1 := by
  rcases signs x y with h|h <;> simp [h]

@[simp] theorem self (x y : Word t) : phase x y * phase x y = 1 := by
  rcases signs x y with h|h <;> simp [h]

/-- The sum of a character vanishes unless it is trivial. -/
theorem sum_word (w : Word t) :
    (∑ z, phase w z) = if w = 0 then (Fintype.card (Word t) : ℝ) else 0 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_natCast,
    Complex.ofReal_zero]
  simp only [walsh_eq]
  by_cases h : w = 0 <;>
    simpa only [h, ↓reduceIte, WalshRank.Bridge.wordWalsh] using
      (WalshRank.Bridge.wordWalsh t).delta w

/-- The sum of all characters realizes the equality predicate. -/
theorem orth (w z : Word t) :
    (∑ r, phase r w * phase r z) =
    (Fintype.card (Word t) : ℝ) * (if w = z then 1 else 0) := by
  have hs := sum_word (w + z)
  simp_rw [← sum_input, swap _ (w+z)]
  simp only [hs, (WalshRank.Bridge.wordWalsh t).add_eq_zero_iff]
  split <;> simp

end Fourier

end PolylogExtractors

end

/-! ## Little bias in every joint choice of block parities -/

section

open Classical

namespace PolylogExtractors

namespace Pivot

open Finset Tower

variable {m l k j d h e : ℕ}

/-- The binary pairing. -/
@[expose] def dot (x y : Word l) : ZMod 2 := ∑ i, x i * y i

theorem add (x y z : Word l) : dot x (y+z) = dot x y + dot x z := by
  simp [dot,mul_add,sum_add_distrib]

theorem delta (x : Word l) (i : Fin l) : dot x (Pi.single i 1) = x i := by
  simp [dot,Pi.single_apply]

end Pivot
end PolylogExtractors

end

/-! ## Testing an affine hull by a polar form -/

section

open Classical

namespace PolylogExtractors

namespace Pivot

open Finset Tower

variable {m l k j d h e : ℕ}

/-- A quadratic computation together with its additive cross term. -/
structure Cross {m l : ℕ} (Q : Word m → Word l) (P : Word m → Word m → Word l) : Prop where
  /-- Decomposition. -/
  expansion : ∀ x y, Q (x+y) = Q x + Q y + P x y
  /-- Additive in the first input. -/
  left : ∀ x y z, P (x+y) z = P x z + P y z
  /-- Additive in the second. -/
  right : ∀ x y z, P x (y+z) = P x y + P x z

variable {Q : Word m → Word l} {P : Word m → Word m → Word l}

theorem pair (F : Word m → Word m → Word l)
    (a : ∀ x y z, F (x+y) z = F x z + F y z)
    (b : ∀ x y z, F x (y+z) = F x y + F x z) :
    Cross (fun x => F x x) (fun x y => F x y + F y x) := by
  refine ⟨?_,?_,?_⟩ <;> intros <;> simp only [a,b] <;> abel

variable {A B : Set (Word m)} {r : Word l} {t : ZMod 2}

end Pivot
end PolylogExtractors

end

/-! ## An affine spanning test from a single field product -/

section

open Classical

namespace PolylogExtractors

namespace Compression

open Finset Tower

variable {m l j n k d r a p R t u v b : ℕ}

/-- The two coordinate maps, each in the power basis. -/
@[expose] def first (j : ℕ) (x : Word (deg j+deg j)) : K j :=
  (bits j).symm (fun i => x (i.castAdd (deg j)))

/-- The second half of the input. -/
@[expose] def last (j : ℕ) (x : Word (deg j+deg j)) : K j :=
  (bits j).symm (fun i => x (i.natAdd (deg j)))

/-- Truncation to the desired length after multiplication. -/
@[expose] def take (l : ℕ) (a : K j) := window l 0 (bits j a)

/-- Applying the product to inputs from opposite sides. -/
@[expose] def prod (j l : ℕ) (x y : Word (deg j+deg j)) :=
  take l (first j x * last j y)

/-- The compression used in the seed theorem. -/
@[expose] def compress (j l : ℕ) (x : Word (deg j+deg j)) := prod j l x x

/-- Its polar pairing. -/
@[expose] def polar (j l : ℕ) (x y : Word (deg j+deg j)) := prod j l x y + prod j l y x

theorem front (a b : K j) : first j (Fin.append (bits j a) (bits j b)) = a := by
  simp [first,Fin.append_left]

theorem back (a b : K j) : last j (Fin.append (bits j a) (bits j b)) = b := by
  simp only [last,Fin.append_right,LinearEquiv.symm_apply_apply]

theorem zero {x : Word (deg j+deg j)} (a : first j x = 0) (b : last j x = 0) :
    x = 0 := by
  have f := congrArg (bits j) a
  have g := congrArg (bits j) b
  simp only [first,last,LinearEquiv.apply_symm_apply,map_zero] at f g
  funext i
  refine Fin.addCases (fun h => ?_) (fun h => ?_) i
  · exact congrFun f h
  · exact congrFun g h

theorem more (j l : ℕ) : Pivot.Cross (compress j l) (polar j l) := by
  have ca (x y : Word (deg j+deg j)) : first j (x+y) = first j x + first j y :=
    map_add (bits j).symm
      (fun i : Fin (deg j) => x (i.castAdd (deg j)))
      (fun i : Fin (deg j) => y (i.castAdd (deg j)))
  have cb (x y : Word (deg j+deg j)) : last j (x+y) = last j x + last j y :=
    map_add (bits j).symm
      (fun i : Fin (deg j) => x (i.natAdd (deg j)))
      (fun i : Fin (deg j) => y (i.natAdd (deg j)))
  exact Pivot.pair (prod j l)
    (fun x y z => by simp only [prod,ca,add_mul,take,map_add,Window.add])
    (fun x y z => by simp only [prod,cb,mul_add,take,map_add,Window.add])

theorem hit (a : l ≤ deg j) (x : Word (deg j+deg j)) (b : x ≠ 0) :
    Function.Surjective (polar j l x) := by
  intro y
  obtain ⟨t,rfl⟩ := Window.onto a y
  let u := (bits j).symm t
  by_cases z : first j x = 0
  · have h : last j x ≠ 0 := fun v => b (zero z v)
    refine ⟨Fin.append (bits j (u / last j x)) (bits j 0),?_⟩
    rw [polar,prod,prod,back,front,mul_zero,div_mul_cancel₀ _ h,take,take,map_zero,
      show window l 0 (0 : Word (deg j)) = 0 by ext; simp [window,digit],zero_add]
    simp [u]
  refine ⟨Fin.append (bits j 0) (bits j (u / first j x)),?_⟩
  rw [polar,prod,prod,back,front,zero_mul,mul_div_cancel₀ _ z,take,take,map_zero,
    show window l 0 (0 : Word (deg j)) = 0 by ext; simp [window,digit],add_zero]
  simp [u]

end Compression
end PolylogExtractors

end

/-! ## Concatenating binary data and indexing equal-length blocks -/

section

open Classical

namespace PolylogExtractors

namespace Strip

open Finset

variable {n m l r : ℕ}

theorem read (x : Fin r → Word l) : unpack (pack x) = x := by
  funext i t
  simp [pack,unpack]

theorem inj : Function.Injective (pack (r := r) (l := l)) :=
  Function.LeftInverse.injective read

theorem block (x : Word (r*l)) (i : Fin r) :
    unpack x i = window l (l*i.val) x := by
  funext t
  rw [unpack,← Window.get x (finProdFinEquiv (i,t))]
  change digit x (t.val+l*i.val) = _
  rw [add_comm]
  rfl

theorem value (x : Fin r → Word l) :
    number (pack x) = ∑ i : Fin r, number (x i)*2^(l*i.val) := by
  rw [number,← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [number,sum_mul]
  apply sum_congr rfl
  intro t _
  have a : pack x (finProdFinEquiv (i,t)) = x i t := congrFun (congrFun (read x) i) t
  rw [a]
  change _ * 2^(t.val+l*i.val) = _
  rw [pow_add,mul_assoc]

theorem concat (x : Word n) (y : Word m) :
    number (Fin.append x y) = number x + 2^n*number y := by
  rw [number,Fin.sum_univ_add,number,number,mul_sum]
  simp only [Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd,pow_add]
  congr 1
  apply sum_congr rfl
  intros
  ring

/-- Change only a length index, preserving the numeric representation. -/
@[expose] def relabel (e : n = m) (x : Word n) : Word m := fun t => x (Fin.cast e.symm t)

theorem relabel_inj (e : n = m) : Function.Injective (relabel e) := by
  subst m; exact fun _ _ h => h

theorem relabel_value (e : n = m) (x : Word n) : number (relabel e x) = number x := by
  subst m
  rfl

end Strip

namespace Program

variable {X : Type} {n r l m : X → ℕ} {v : X → ℕ → ℕ}

theorem pack {x : (a : X) → Fin (r a) → Word (l a)}
    (t : Small n v r) (b : Small n v l)
    (p : Program (fun z : Steps r => n z.1) (indexed v r)
      (fun z => number (x z.1 z.2))) :
    Program n v (fun a => number (Strip.pack (x a))) := by
  simp only [Strip.value]
  exact finSum t (q := fun a i => number (x a i)*2^(l a*i.val))
    (p.mul ((b.ix r).mul t.index).shift)

theorem concat {x : (a : X) → Word (l a)} {y : (a : X) → Word (m a)}
    (p : Program n v (fun a => number (x a)))
    (q : Program n v (fun a => number (y a))) (t : Small n v l) :
    Program n v (fun a => number (Fin.append (x a) (y a))) :=
  (p.add (t.shift.mul q)).agree fun _ => (Strip.concat _ _).symm

theorem relabel {x : (a : X) → Word (l a)}
    (p : Program n v (fun a => number (x a))) (e : ∀ a, l a = m a) :
    Program n v (fun a => number (Strip.relabel (e a) (x a))) :=
  p.agree fun _ => (Strip.relabel_value _ _).symm

end Program
end PolylogExtractors

end

/-! ## Prefixes, evaluation labels and the two field computations -/

section

open Classical

namespace PolylogExtractors

namespace Compression

open Finset Tower

variable {m l j n k d r a p R t u v b : ℕ}

/-- Evaluate the binary coefficient word at the specified field element. -/
@[expose] def value (j : ℕ) (x : Word n) (t : Word (deg j)) :=
  bits j (point x ((bits j).symm t))

/-- A prefix together with the evaluation at that prefix. -/
@[expose] def name (j : ℕ) (x : Word n) (t : Word (deg j)) :=
  Fin.append t (value j x t)

/-- One final application of the affine-data routine. -/
@[expose] def reply (j : ℕ) (C : Word l → Word (deg j+deg j) → Word d)
    (x : Word n) (w : Word l) :=
  C w (name j x (window (deg j) 0 w))

theorem split (j : ℕ) (x y : Word n) (t : Word (deg j)) :
    value j (x+y) t = value j x t + value j y t := by
  rw [value,point_add,map_add]
  rfl

theorem collision {x y : Word n} (a : x ≠ y) (j : ℕ) :
    (univ.filter fun t => value j x t = value j y t).card ≤ n := by
  have e := collisions a j
  have h := (bits j).symm.injective
  refine le_trans (card_le_card_of_injOn (bits j).symm ?_ h.injOn) e
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _,(bits j).injective (mem_filter.mp hz).2⟩

theorem conflict {x y : Word n} {t u : Word (deg j)} (e : name j x t = name j y u) :
    value j x t = value j y t := by
  have h := congrArg (fun z : Word (deg j+deg j) => first j z) e
  have g := congrArg (fun z : Word (deg j+deg j) => last j z) e
  simp only [name,first,last,Fin.append_left,Fin.append_right] at h g
  have v : t = u := (bits j).symm.injective h
  subst u
  exact (bits j).symm.injective g

theorem before (x : Word (deg j+deg j)) :
    encoded (first j x) = number (window (deg j) 0 x) := by
  simp only [first,encoded,LinearEquiv.apply_symm_apply]
  congr 1
  funext i
  exact (Window.get x (i.castAdd _)).symm.trans (by simp [window])

theorem after (x : Word (deg j+deg j)) :
    encoded (last j x) = number (window (deg j) (deg j) x) := by
  simp only [last,encoded,LinearEquiv.apply_symm_apply]
  congr 1
  funext i
  exact (Window.get x (i.natAdd _)).symm

section

variable {X : Type} {s l j n : X → ℕ} {f : X → ℕ → ℕ}

theorem program {x : (z : X) → Word (deg (j z)+deg (j z))}
    (a : Small s f (fun z => q (j z))) (b : Small s f l)
    (e : Program s f (fun z => number (x z))) :
    Program s f (fun z => number (compress (j z) (l z) (x z))) := by
  have u : Program s f (fun z => encoded (first (j z) (x z))) :=
    (e.extract a.degree (.const 0)).agree fun z => (before _).symm
  have v : Program s f (fun z => encoded (last (j z) (x z))) :=
    (e.extract a.degree a.degree).agree fun z => (after _).symm
  exact Program.extract (a := fun z => bits _ (first (j z) (x z) * last (j z) (x z)))
    (Program.mulK (j := j) a u v) b (.const 0)

theorem name_program {x : (z : X) → Word (n z)} {w : (z : X) → Word (l z)}
    (a : Small s f (fun z => q (j z))) (b : Small s f n)
    (e : Program s f (fun z => number (x z))) (u : Program s f (fun z => number (w z))) :
    Program s f (fun z => number
      (name (j z) (x z) (window (deg (j z)) 0 (w z)))) := by
  have t := u.extract a.degree (.const 0)
  have r : Program s f (fun z =>
      encoded ((bits (j z)).symm (window (deg (j z)) 0 (w z)))) :=
    t.agree fun _ => by rw [encoded,LinearEquiv.apply_symm_apply]
  exact t.concat (y := fun z => value (j z) (x z) (window (deg (j z)) 0 (w z)))
    (Program.pointK (j := j) a b r e) a.degree

end

end Compression
end PolylogExtractors

end
