module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Relation
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Finite mate sets with one shore fixed

Theorem 3.1 of *Finite reciprocal Fourier fibres and the cyclic 14- and
22-root schemes*. The first conclusion ranges over all lengths through
44 in the ternary case. The second binds the explicitly named rows
and circles to their finite lists.
-/

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
abbrev Time := ZMod 26
abbrev Phase := ZMod 9
structure Move where
  time : Time
  phase : Phase
  swap : Bool
  reverse : Bool → Bool
  shift : Bool → Time
inductive Input where
  | ternary : Fin 32 → Input
  | circle : Fin 29 → Fin 6 → Input
  | rigid : Input
end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.LaurentImages
abbrev Row := Time → ℂ
abbrev Point := Bool → Row
abbrev Presentation := ℂ → Point
structure Frame where
  time : Timeˣ
  swap : Bool
  rev : Bool → Bool
  shift : Bool → Time
structure Turn where
  a : ℂ
  twelfth : a ^ 12 = 1
  reflect : Bool
end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.LaurentImages
namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Further
open NinthRoster NinthRoster.LaurentImages
structure Raw where
  color : Bool → Time → ℂ
  height : Bool → Time → ℤ
  base : Bool → ℤ
end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Further
namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster
open NinthRoster NinthRoster.LaurentImages
abbrev Target := Fin 18
structure Lists where
  third : ℂ
  further : Fin 6 → ThreePower.Circle.Further.Raw
  circle : Target → Presentation
  opposite : Target
end Legendre.Kary.Signed.Laurent.FourierNewton.Roster
namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth
open NinthRoster NinthRoster.LaurentImages
structure SignedData where
  third : ℂ
  extra : Fin 6 → ThreePower.Circle.Further.Raw
  label : Target → ThreePower.Circle.Further.Raw
  opposite : Target
end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth
namespace RFT31.OriginalTernaryPremises
structure Row where
  n : ℕ
  nonzero : n ≠ 0
  upto : n ≤ 44
  code : Bool → Fin n → Fin 3
end RFT31.OriginalTernaryPremises
namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Mod60
open NinthRoster NinthRoster.LaurentImages
structure Digits where
  color : Bool → Time → ℕ
  height : Bool → Time → ℤ
  base : Bool → ℤ
structure Inventory where
  extra : Fin 6 → Digits
  target : Target → Digits
  opposite : Target
end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Mod60
namespace RFT31.OriginalTernaryPremises.CompactLiteralRoster
structure PackedRow where
  nMinusOne : Fin 44
  a : ℕ
  b : ℕ
end RFT31.OriginalTernaryPremises.CompactLiteralRoster


/-! ## Torsion mates with the coordinate at zero fixed to one -/
namespace ShoreData.CongruenceTorus
variable {n : ℕ} [NeZero n]
noncomputable abbrev lag (x : ZMod n → ℂ) (h : ZMod n) : ℂ :=
  ∑ j, x (j + h) / x j
@[expose] def torsion (x : ZMod n → ℂ) : Prop := ∀ j, IsOfFinOrder (x j)
end ShoreData.CongruenceTorus
namespace ShoreData.CongruenceTorus.Indexed
open scoped Classical
variable {n : ℕ} [NeZero n]
@[expose] def mating (v x : ZMod n → ℂ) : Prop :=
  ∀ h : ZMod n, h ≠ 0 → lag v h + lag x h = -2
end ShoreData.CongruenceTorus.Indexed
namespace ShoreData.CongruenceTorus.Indexed
variable {n : ℕ} [NeZero n]
@[expose] def mateFibre (v : ZMod n → ℂ) : Set (ZMod n → ℂ) :=
  {x | x 0 = 1 ∧ torsion x ∧ mating v x}
end ShoreData.CongruenceTorus.Indexed
namespace ShoreData.Ternary
open CongruenceTorus CongruenceTorus.Indexed
variable {n : ℕ} [NeZero n]
@[expose] def ternaryBullet : Prop :=
  ∀ (m : ℕ) [NeZero m], m ≤ 44 →
    ∀ A B : ZMod m → ℂ, (∀ j, A j ^ 3 = 1) → (∀ j, B j ^ 3 = 1) →
      (∀ h : ZMod m, h ≠ 0 → lag A h + lag B h = -2) →
        (mateFibre A).Finite ∧ (mateFibre B).Finite
end ShoreData.Ternary

/-! ## Words of length 26 over the ninth roots and their equivalence -/
namespace ShoreData.NinthRoster
abbrev Time := Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.Time
abbrev Phase := Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.Phase
abbrev Word := Time → Phase
abbrev Pair := Bool → Word
abbrev Index := Fin 49
abbrev Move := Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.Move
abbrev toggle (e b : Bool) := if e then !b else b
abbrev orient {A : Type*} [Neg A] (e : Bool) (x : A) : A := if e then -x else x
abbrev Valid (g : Move) : Prop := IsUnit g.time ∧ IsUnit g.phase
abbrev act (g : Move) (x : Pair) : Pair :=
  fun b j => orient (g.reverse b) g.phase *
    x (toggle g.swap b) (orient (g.reverse b) g.time * j + g.shift b)
abbrev Same (x y : Pair) : Prop := ∃ g : Move, Valid g ∧ act g x = y
abbrev rotated (g : Move) (x : Pair) : Pair :=
  fun b j => orient (g.reverse b) g.phase *
    x (toggle g.swap b) (orient (g.reverse b) g.time * (j + g.shift b))
abbrev ReaderSame (x y : Pair) : Prop := ∃ g : Move, Valid g ∧ rotated g x = y
abbrev Primitive (w : Word) : Prop := ∃ j, IsUnit (w j)
abbrev Input := Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.Input
abbrev unpack (n : ℕ) : Word := fun j => ((n / 16 ^ j.val % 16 : ℕ) : Phase)
abbrev readPair (a b : ℕ) : Pair := fun second => unpack (if second then b else a)
end ShoreData.NinthRoster
namespace ShoreData.NinthRoster
abbrev orderThree (i : Fin 32) : Pair :=
  match i.val with
  | 0 => readPair 0x12221022021101221210110000 0x11012120211120220122021000
  | 1 => readPair 0x12021012102221021221110000 0x11122120122201210120210000
  | 2 => readPair 0x12120212201121221002110000 0x12210110012021212222100100
  | 3 => readPair 0x21200121012212202112110000 0x11211202212210121002120000
  | 4 => readPair 0x12102112121202200122110000 0x11221002202121211201210000
  | 5 => readPair 0x21122100121221212100210000 0x12120012001221121221210000
  | 6 => readPair 0x21122100121221212100210000 0x12211200212112121200120000
  | 7 => readPair 0x12211200212121211200210000 0x12002112121212002112210000
  | 8 => readPair 0x12211200212121211200210000 0x12122112121200210021120000
  | 9 => readPair 0x12121200121221211200210000 0x12210021001221122121210000
  | 10 => readPair 0x12221210221201021110210000 0x12011120102122012122210000
  | 11 => readPair 0x12121220122201110210210000 0x12012011102221022121210000
  | 12 => readPair 0x12122121122100210021210000 0x12120012001221121221210000
  | 13 => readPair 0x21120012002121211221210000 0x12122112121200210021120000
  | 14 => readPair 0x11021222121211002221001000 0x12120012122021021112012000
  | 15 => readPair 0x21021022120201122211101000 0x12012011210102211122202000
  | 16 => readPair 0x11220011021202212212101000 0x10121221220212011002211000
  | 17 => readPair 0x22212210212101012210011000 0x11121120121202021120022000
  | 18 => readPair 0x21222022100121010211211000 0x11211201012100122022212000
  | 19 => readPair 0x21201222202001210211110100 0x21112202012001222110102100
  | 20 => readPair 0x12202122202002110121110100 0x22102111202001120122210100
  | 21 => readPair 0x22102122202001120121110100 0x12122201022002121110201100
  | 22 => readPair 0x21202212202001210112110100 0x22201121102001110221220100
  | 23 => readPair 0x21202212202001210112110100 0x12221102022002111220101100
  | 24 => readPair 0x12202221202002110111210100 0x22112101022001122120201100
  | 25 => readPair 0x22201221202001110211210100 0x22201221202001110211210100
  | 26 => readPair 0x22201221202001110211210100 0x11102121102002220121220100
  | 27 => readPair 0x22201221202001110211210100 0x21112102022001222120101100
  | 28 => readPair 0x22201221202001110211210100 0x12211101012002112220202100
  | 29 => readPair 0x12101221102002120211220100 0x12111102022002122220101100
  | 30 => readPair 0x11102121102002220121220100 0x11102121102002220121220100
  | _ => readPair 0x11102121102002220121220100 0x12211101012002112220202100
abbrev ternary (i : Fin 32) : Pair := fun b j => 3 * orderThree i b j
abbrev rigid : Pair :=
  readPair 0x16423615757808357638424210 0x48727563156805127243684310
end ShoreData.NinthRoster
namespace ShoreData.NinthRoster
abbrev shape (p : Fin 29) : Fin 32 × Pair :=
  match p.val with
  | 0 => (1, readPair 0x11100110101111110011010111 0x10110011111101011001111110)
  | 1 => (3, readPair 0x11011001011111110011101011 0x01110011111110100110111101)
  | 2 => (4, readPair 0x01011111011000111110111011 0x11011111000110111110101101)
  | 3 => (5, readPair 0x00810081818181810081818100 0x81008100008181810081818181)
  | 4 => (6, readPair 0x11111111111100001111001100 0x88888888888800008888008800)
  | 5 => (6, readPair 0x81818181818100008181008100 0x81818181818100008181008100)
  | 6 => (7, readPair 0x81818181818100008181008100 0x00818100008181818181810081)
  | 7 => (8, readPair 0x81008181000081818181818100 0x00008181008100818181818181)
  | 8 => (9, readPair 0x81008181000081818181818100 0x81818181008100818100008181)
  | 9 => (9, readPair 0x00810081818181810081818100 0x81008100008181810081818181)
  | 10 => (11, readPair 0x10110011111101011001111110 0x11100110101111110011010111)
  | 11 => (12, readPair 0x81818100810000818181008181 0x00818181000081008181818181)
  | 12 => (13, readPair 0x00111111000011001111111111 0x11111100110000111111001111)
  | 13 => (13, readPair 0x00818181000081008181818181 0x81818100810000818181008181)
  | 14 => (17, readPair 0x11001111000011111111111100 0x88008888000088888888888800)
  | 15 => (18, readPair 0x01011111101110110110001111 0x10001101101110111111010111)
  | 16 => (25, readPair 0x11111100110101111110011010 0x88888800880808888880088080)
  | 17 => (25, readPair 0x18181800180808181810081010 0x81818100810101818180018080)
  | 18 => (27, readPair 0x08081818081800101818101810 0x00180808181810081010181818)
  | 19 => (27, readPair 0x18181800180808181810081010 0x18101008180818180800181018)
  | 20 => (28, readPair 0x08081818081800101818101810 0x81018100808181808180010181)
  | 21 => (29, readPair 0x10180018181808081008181810 0x00810101818180018080818181)
  | 22 => (29, readPair 0x10180018181808081008181810 0x18081800101818101810080818)
  | 23 => (29, readPair 0x08081818081800101818101810 0x81018100808181808180010181)
  | 24 => (29, readPair 0x08081818081800101818101810 0x00180808181810081010181818)
  | 25 => (30, readPair 0x11111100110101111110011010 0x88888800880808888880088080)
  | 26 => (30, readPair 0x18181800180808181810081010 0x81818100810101818180018080)
  | 27 => (31, readPair 0x10180018181808081008181810 0x18081800101818101810080818)
  | _ => (31, readPair 0x18181800180808181810081010 0x18101008180818180800181018)
abbrev exponent (u : Fin 6) : Phase :=
  match u.val with
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 5
  | 4 => 7
  | _ => 8
abbrev specialization (p : Fin 29) (u : Fin 6) : Pair :=
  fun b j => ternary (shape p).1 b j + exponent u * (shape p).2 b j
abbrev entry : Input → Pair
  | .ternary i => ternary i
  | .circle p u => specialization p u
  | .rigid => rigid
end ShoreData.NinthRoster
namespace ShoreData.NinthRoster

/-! ## The 49 keys, with the earliest entry in the least significant digit -/
abbrev key (i : Index) : Pair :=
  if h : i.val < 32 then ternary ⟨i.val, h⟩ else
  match i.val with
  | 32 => readPair 0x43476371477704641361741110 0x53586382588805652362852220
  | 33 => readPair 0x47744711747436364711361100 0x11631174636347471174477400
  | 34 => readPair 0x74477411474763637411631100 0x11361147363674741147744700
  | 35 => readPair 0x36143641141477773641774100 0x14771463777741411463416300
  | 36 => readPair 0x63176371171744446371447100 0x17441736444471711736713600
  | 37 => readPair 0x63276381272754546381548100 0x27542736545481812736813600
  | 38 => readPair 0x54275481272763635481638100 0x27542781545436362781368100
  | 39 => readPair 0x27542781545463632781638100 0x54275481272736365481368100
  | 40 => readPair 0x36273681272754543681548100 0x27542763545481812763816300
  | 41 => readPair 0x46473671477704341631741110 0x56583682588805352632852220
  | 42 => readPair 0x65684572687803431542731210 0x42467218461605753278153830
  | 43 => readPair 0x65684572687803431542731210 0x51578136573704842186342620
  | 44 => readPair 0x76783645784802321635421510 0x42467218461605753278153830
  | 45 => readPair 0x46483672487805351632751210 0x56573681578704342631842120
  | 46 => readPair 0x46483672487805351632751210 0x61678154675703832184532420
  | 47 => readPair 0x42487263486805751273651310 0x34375481378706562451862120
  | _ => rigid
abbrev circleIndex (p : Fin 29) (u : Fin 6) : Index :=
  match p.val with
  | 0 => 32
  | 1 => if u.val % 2 = 0 then 33 else 34
  | 2 => if u.val % 2 = 0 then 35 else 36
  | 3 => 37
  | 4 => if u.val % 2 = 0 then 34 else 33
  | 5 => 38
  | 6 => 39
  | 7 => 38
  | 8 => 39
  | 9 => 40
  | 10 => 41
  | 11 => 40
  | 12 => if u.val % 2 = 0 then 36 else 35
  | 13 => 37
  | 14 => if u.val % 2 = 0 then 33 else 34
  | 15 => if u.val % 2 = 0 then 36 else 35
  | 16 => 32
  | 17 => 42
  | 18 => if u.val % 2 = 0 then 43 else 44
  | 19 => if u.val % 2 = 0 then 43 else 44
  | 20 => 42
  | 21 => 45
  | 22 => if u.val % 2 = 0 then 46 else 47
  | 23 => 45
  | 24 => if u.val % 2 = 0 then 46 else 47
  | 25 => 41
  | 26 => 45
  | 27 => if u.val % 2 = 0 then 43 else 44
  | _ => if u.val % 2 = 0 then 47 else 46
abbrev index : Input → Index
  | .ternary i => Fin.castAdd 17 i
  | .circle p u => circleIndex p u
  | .rigid => 48
abbrev firstInput (i : Index) : Input :=
  if h : i.val < 32 then .ternary ⟨i.val, h⟩ else
  match i.val with
  | 32 => .circle 0 0
  | 33 => .circle 1 0
  | 34 => .circle 1 1
  | 35 => .circle 2 0
  | 36 => .circle 2 1
  | 37 => .circle 3 0
  | 38 => .circle 5 0
  | 39 => .circle 6 0
  | 40 => .circle 9 0
  | 41 => .circle 10 0
  | 42 => .circle 17 0
  | 43 => .circle 18 0
  | 44 => .circle 18 1
  | 45 => .circle 21 0
  | 46 => .circle 22 0
  | 47 => .circle 22 1
  | _ => .rigid
end ShoreData.NinthRoster
namespace ShoreData.NinthRoster
@[expose] def labelledPartition : Prop :=
  (∀ i, Same (entry i) (key (index i))) ∧
  (∀ k, index (firstInput k) = k) ∧
  (∀ i j, Same (entry i) (entry j) ↔ index i = index j) ∧
  (∀ p u, 32 ≤ (circleIndex p u).val ∧ (circleIndex p u).val < 48) ∧
  (∀ a : Phase, IsUnit a ↔ ∃ u, exponent u = a) ∧
  Function.Injective exponent ∧
  (∀ x y, ReaderSame x y ↔ Same x y) ∧
  (∀ i b j, ¬ IsUnit (ternary i b j)) ∧
  (∀ p u b, Primitive (specialization p u b)) ∧
  (∀ b, Primitive (rigid b))
end ShoreData.NinthRoster

/-! ## Full reciprocal fibres over the complex numbers -/
namespace ShoreData.BoundaryFibre
variable {I K : Type} [Fintype I] [Fintype K]
noncomputable abbrev read (A : K → I → ℂ) (x : I → ℂ) (k : K) : ℂ :=
  ∑ i : I, A k i * x i
noncomputable abbrev inverse (x : I → ℂ) (i : I) : ℂ := (x i)⁻¹
noncomputable abbrev profile (A B : K → I → ℂ) (x : I → ℂ) (k : K) : ℂ :=
  read A x k * read B (inverse x) k
@[expose] def torus (A B : K → I → ℂ) (w : K → ℂ) (x : I → ℂ) : Prop :=
  (∀ i : I, x i ≠ 0) ∧ ∀ k : K, profile A B x k = w k
@[expose] def fibre (A B : K → I → ℂ) (w : K → ℂ) (o : I) : Set (I → ℂ) :=
  {x | x o = 1 ∧ torus A B w x}
open MvPolynomial
noncomputable abbrev equations (A B : K → I → ℂ) (w : K → ℂ) (o : I) :
    Option (I ⊕ K) → MvPolynomial (I ⊕ I) ℂ
  | none => X (.inl o) - 1
  | some (.inl i) => X (.inl i) * X (.inr i) - 1
  | some (.inr k) =>
      (∑ i : I, C (A k i) * X (.inl i)) * (∑ i : I, C (B k i) * X (.inr i)) - C (w k)
abbrev scheme (A B : K → I → ℂ) (w : K → ℂ) (o : I) :=
  MvPolynomial (I ⊕ I) ℂ ⧸ Ideal.span (Set.range (equations A B w o))
@[expose] def finiteFibre (A B : K → I → ℂ) (w : K → ℂ) (o : I) : Prop :=
  Module.Finite ℂ (scheme A B w o) ∧ (fibre A B w o).Finite
end ShoreData.BoundaryFibre
namespace ShoreData.NinthRoster.CyclicFibre
open BoundaryFibre
noncomputable abbrev forward (ω : ℂ) (k j : Time) := (ω ^ k.val) ^ j.val
noncomputable abbrev backward (ω : ℂ) (k j : Time) :=
  (starRingEnd ℂ) (forward ω k j)
noncomputable abbrev period (x : Time → ℂ) (h : Time) :=
  ∑ j : Time, x (j + h) / x j
@[expose] def unitRow (x : Time → ℂ) : Prop := ∀ j, ‖x j‖ = 1
@[expose] def isPair (x y : Time → ℂ) : Prop :=
  unitRow x ∧ unitRow y ∧ ∀ h : Time, h ≠ 0 → period x h + period y h = -2
@[expose] def mates (x : Time → ℂ) : Set (Time → ℂ) := {y | y 0 = 1 ∧ isPair x y}
@[expose] def torsionMates (x : Time → ℂ) : Set (Time → ℂ) :=
  {y | y ∈ mates x ∧ ∀ j, IsOfFinOrder (y j)}
noncomputable abbrev actual (ω : ℂ) (w : Time → ℂ) :=
  fibre (forward ω) (backward ω) w 0
abbrev full (ω : ℂ) (w : Time → ℂ) := finiteFibre (forward ω) (backward ω) w 0
end ShoreData.NinthRoster.CyclicFibre
namespace ShoreData.NinthRoster.RigidTrace
noncomputable abbrev amplitude (w : Word) (ξ ω : ℂ) (k : Time) : ℂ :=
  ∑ j : Time, ξ ^ (w j).val * (ω ^ k.val) ^ j.val
noncomputable abbrev energy (w : Word) (ξ ω : ℂ) (k : Time) : ℂ :=
  amplitude w ξ ω k * (starRingEnd ℂ) (amplitude w ξ ω k)
noncomputable abbrev autocorrelation (w : Word) (ξ : ℂ) (h : Time) : ℂ :=
  ∑ j : Time, ξ ^ (w (j + h) - w j).val
@[expose] def twoTests (W : Time → ℂ) : Prop :=
  (∀ (S : Finset Time) (q : ℚ), ∑ k ∈ S, W k = (q : ℂ) →
    (q : ℂ) = 27 * (S.card : ℂ) - (if (0 : Time) ∈ S then 26 else 0)) ∧
  (∀ (S : Finset Time) (z : ℤ), ∑ k ∈ S, W k = 26 * (z : ℂ) →
    S = ∅ ∨ S = Finset.univ)
end ShoreData.NinthRoster.RigidTrace
namespace ShoreData.NinthRoster.RigidTrace
@[expose] def orbitScreen (x : Pair) : Prop :=
  ∀ (b : Bool) (ξ ω : ℂ), IsPrimitiveRoot ξ 9 → IsPrimitiveRoot ω 26 →
    twoTests (energy (x b) ξ ω)
end ShoreData.NinthRoster.RigidTrace
namespace ShoreData.NinthRoster.NinthFibre
open BoundaryFibre CyclicFibre RigidTrace
noncomputable abbrev row (w : Word) (ξ : ℂ) (j : Time) :=
  ξ ^ (w j - w 0).val
@[expose] def validAtRoots (x : Pair) : Prop :=
  ∀ (ξ : ℂ), IsPrimitiveRoot ξ 9 → ∀ h : Time, h ≠ 0 →
    autocorrelation (x false) ξ h + autocorrelation (x true) ξ h = -2
@[expose] def fixedRow (x : Pair) (b : Bool) (ξ ω : ℂ) : Prop :=
  let a := row (x b) ξ
  let m := row (x (!b)) ξ
  let w := energy (x (!b)) ξ ω
  a 0 = 1 ∧ (∀ j, IsOfFinOrder (a j)) ∧ m ∈ torsionMates a ∧ full ω w ∧
    (∀ z, z ∈ mates a ↔ unitRow z ∧ z ∈ actual ω w) ∧
    (mates a).Finite ∧ (torsionMates a).Finite
@[expose] def fixedClass (x : Pair) : Prop :=
  ∀ y : Pair, ReaderSame x y → ∀ b : Bool, ∀ ξ ω : ℂ,
    IsPrimitiveRoot ξ 9 → IsPrimitiveRoot ω 26 → fixedRow y b ξ ω
end ShoreData.NinthRoster.NinthFibre
namespace ShoreData.NinthRoster.NamedNine
open RigidTrace NinthFibre
@[expose] def readerFinite : Prop :=
  labelledPartition ∧
  (∀ (r : Input) (k : Index), ReaderSame (entry r) (key k) ↔ index r = k) ∧
  (∀ r : Input, ReaderSame (entry r) (key 9) ↔ r = .ternary 9) ∧
  (∀ r : Input, r ≠ .ternary 9 →
    validAtRoots (entry r) ∧ orbitScreen (entry r) ∧ fixedClass (entry r)) ∧
  (∀ k : Index, k.val ≠ 9 →
    ∃ r : Input, r ≠ .ternary 9 ∧ index r = k ∧ ReaderSame (entry r) (key k))
end ShoreData.NinthRoster.NamedNine
namespace ShoreData.NinthRoster.NamedNine
open NinthFibre CyclicFibre
abbrev ListedItem := {y : Pair // ∃ r : Input, ReaderSame (entry r) y}
abbrev readRelation (x y : ListedItem) : Prop := ReaderSame x.val y.val
abbrev ListedClasses := Quot readRelation
abbrev band (lo hi : ℕ) := {k : Index // lo ≤ k.val ∧ k.val < hi}
abbrev smallGood := {k : Index // k.val < 32 ∧ k.val ≠ 9}
@[expose] def readerCounts : Prop :=
  Nat.card Input = 207 ∧ Nat.card ListedClasses = 49 ∧
    Nat.card (band 0 32) = 32 ∧ Nat.card smallGood = 31 ∧
    Nat.card (band 32 48) = 16 ∧ Nat.card (band 48 49) = 1 ∧
    Nat.card (band 32 49) = 17
@[expose] def namedLabels : Prop :=
  (∃ e : ListedClasses ≃ Index, ∀ (x : ListedItem) (k : Index),
    e (Quot.mk readRelation x) = k ↔ ReaderSame (key k) x.val) ∧
  (∀ k : Index,
    ((∃ i, ReaderSame (ternary i) (key k)) ↔ k.val < 32) ∧
    ((∃ p u, ReaderSame (specialization p u) (key k)) ↔
      32 ≤ k.val ∧ k.val < 48) ∧
    (ReaderSame rigid (key k) ↔ k.val = 48) ∧
    (∀ b, Primitive (key k b) ↔ 32 ≤ k.val))
@[expose] def allConductors (y : Pair) : Prop :=
  ∀ (b : Bool) (ξ : ℂ), IsPrimitiveRoot ξ 9 →
    let a := row (y b) ξ
    let m := row (y (!b)) ξ
    a 0 = 1 ∧ m ∈ torsionMates a ∧ (torsionMates a).Finite
end ShoreData.NinthRoster.NamedNine

/-! ## Which pairs the keys cover -/
namespace ShoreData.T39Reader
open NinthRoster NinthRoster.NinthFibre NinthRoster.CyclicFibre
open NamedNine
@[expose] def allNamed : Prop :=
  readerFinite ∧ readerCounts ∧ namedLabels ∧
    (∀ (k : Index) (y : Pair), ReaderSame (key k) y →
      allConductors y ∧ fixedClass y) ∧
    ∀ (r : Input) (y : Pair), ReaderSame (entry r) y →
      allConductors y ∧ fixedClass y
end ShoreData.T39Reader

/-! ## The first conclusion. One exponent works for every coordinate of a mate. -/
namespace ShoreData.MateRange
open CongruenceTorus CongruenceTorus.Indexed
@[expose] def conclusion : Prop :=
  Ternary.ternaryBullet ∧
    (∀ (n : ℕ) [NeZero n], 1 < n → n ≤ 44 →
      ∀ A B : ZMod n → ℂ, (∀ j, A j ^ 3 = 1) → (∀ j, B j ^ 3 = 1) →
        (∀ h : ZMod n, h ≠ 0 → lag A h + lag B h = -2) →
          ∀ x ∈ mateFibre A, ∃ r : ℕ, 0 < r ∧ r ≤ 2 ^ (n - 1) ∧
            ∀ j, x j ^ (primorial (2 * n) * r) = 1) ∧
    T39Reader.allNamed
end ShoreData.MateRange

/-! ## Signed actions and changes of parameter on the circles -/
namespace ShoreData.NinthRoster.LaurentImages
open CyclicFibre
abbrev Row := Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.LaurentImages.Row
abbrev Point := Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.LaurentImages.Point
abbrev Presentation :=
  Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.LaurentImages.Presentation
abbrev Frame := Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.LaurentImages.Frame
abbrev Turn := Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.LaurentImages.Turn
noncomputable abbrev turn (p : Turn) (t : ℂ) :=
  p.a * (if p.reflect then t⁻¹ else t)
noncomputable abbrev sample (r : Timeˣ) (s : Time) (e : Bool) (x : Row) (j : Time) : ℂ :=
  if e then x s / x (s - (r : Time) * j) else x (s + (r : Time) * j) / x s
noncomputable abbrev view (g : Frame) (X : Point) : Point :=
  fun b => sample g.time (g.shift b) (g.rev b) (X (toggle g.swap b))
noncomputable abbrev weights (ω : ℂ) (x : Row) :=
  BoundaryFibre.profile (forward ω) (backward ω) x
@[expose] def tracked (F G : Presentation) : Prop :=
  ∃ p : Turn, ∀ t : ℂ, ‖t‖ = 1 → ∃ g : Frame, G t = view g (F (turn p t))
end ShoreData.NinthRoster.LaurentImages
namespace ShoreData.ThreePower.Circle
open CongruenceTorus CongruenceTorus.Indexed
variable {n : ℕ} [NeZero n]
noncomputable abbrev original (c : ZMod n → ℂ) (h : ZMod n → ℤ) (t : ℂ)
    (j : ZMod n) : ℂ := c j * t ^ h j
end ShoreData.ThreePower.Circle
namespace ShoreData.ThreePower.Circle.Finite29
open CongruenceTorus CongruenceTorus.Indexed
abbrev tone (p j : ℕ) := p / 9 ^ j % 9 % 3
abbrev liftHeight (p j : ℕ) := p / 9 ^ j % 9 / 3
@[expose] def source : ℕ → ℕ × ℕ
  | 1 => (5722039894223267631805983, 5414877986598904760065767)
  | 2 => (6352485333455109629006007, 3508261871966850565775823)
  | 3 => (3552055068662296268085663, 5636692148137175888741607)
  | 4 => (3925893474176578648649841, 1396484295155795176164537)
  | 5 => (6372437331580046999472567, 896275290960901535906883)
  | 6 => (2011207056367482004375281, 1380856432651186535362137)
  | 7 => (1380856432653473865981681, 3276642963448954694834457)
  | 8 => (1404490979320546095075441, 3311106342757870979193657)
  | 9 => (1396612797095901354757977, 1380725559213470277492561)
  | 10 => (3287664668237925769938777, 1404363663130346786394321)
  | 11 => (5494547168352073471702863, 5721164392215580580366007)
  | 12 => (1373081966548426403180241, 3287240825626207283940537)
  | 13 => (3979214618202493263995127, 5734302934475430138429663)
  | 14 => (3925372370424229596762321, 1373080765608329687495097)
  | 15 => (6430552282059754247143527, 838164393028627580722323)
  | 16 => (4201008327006227793777687, 5393473867121435254296807)
  | 17 => (6458998271116985589779607, 1613195861125696426608987)
  | 18 => (5974418029992796877543553, 2097776102249885138845041)
  | 19 => (3794138805416514780773073, 3972144759294852070178913)
  | 20 => (5974418029992796877543553, 5889858435191687000997393)
  | 21 => (3794138805416514780773073, 1407436802764849239149841)
  | 22 => (5486668235652822662094969, 3286708548888456624295977)
  | 23 => (5486668235652822662094969, 5222038327986592484102889)
  | 24 => (3067377862928113907567769, 1398574016592855710629497)
  | 25 => (3067377862928113907567769, 3333903795690991570436409)
  | 26 => (5652568146875416004937207, 806765736884126841766587)
  | 27 => (5167987905751227292701153, 1291345978008315554002641)
  | 28 => (5406999053899653950457873, 5230901114158586012623233)
  | 29 => (5167987905751227292701153, 5260480257759820029775233)
  | _ => (0, 0)
abbrev ordered (i : Fin 29) : ℕ × ℕ := source (i.val+1)
noncomputable abbrev start (p : ℕ) (u : ℂ) (j : ZMod 26) : ℂ := u ^ tone p j.val
abbrev height (p : ℕ) (j : ZMod 26) : ℤ := (liftHeight p j.val : ℤ) - 1
noncomputable abbrev shore (p : ℕ) (u t : ℂ) := original (start p u) (height p) t
end ShoreData.ThreePower.Circle.Finite29
namespace ShoreData.ThreePower.Circle.Finite29.AnchorSlot
open NinthRoster
abbrev word (i : Fin 29) (b : Bool) : ℕ := if b then (ordered i).2 else (ordered i).1
noncomputable abbrev member (i : Fin 29) (b : Bool) (u t : ℂ) :=
  shore (word i b) u t
end ShoreData.ThreePower.Circle.Finite29.AnchorSlot
namespace ShoreData.ThreePower.Circle.Finite29.Dephase
open NinthRoster NinthRoster.CyclicFibre AnchorSlot
noncomputable abbrev fixedZero (x : Time → ℂ) (j : Time) := x j / x 0
noncomputable abbrev strand (i : Fin 29) (b : Bool) (u t : ℂ) :=
  fixedZero (member i b u t)
end ShoreData.ThreePower.Circle.Finite29.Dephase
namespace ShoreData.NinthRoster.LaurentImages
open ThreePower.Circle.Finite29.Dephase
noncomputable abbrev started (i : Fin 29) (u : ℂ) : Presentation :=
  fun t b => strand i b u t
end ShoreData.NinthRoster.LaurentImages
namespace ShoreData.ThreePower.Circle.Further
open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open CongruenceTorus.Indexed Finite29.Dephase
abbrev Raw := Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Further.Raw
noncomputable abbrev signed (P : Raw) (b : Bool) (t : ℂ) :=
  original (P.color b) (P.height b) t
noncomputable abbrev source (P : Raw) : Presentation :=
  fun t b => fixedZero (signed P b t)
end ShoreData.ThreePower.Circle.Further
namespace ShoreData.Roster
open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase
abbrev Origin := Fin 29 ⊕ Fin 6
abbrev Target := Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Target
abbrev Lists := Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Lists
noncomputable abbrev supplied (D : Lists) : Origin → Presentation
  | .inl i => started i D.third
  | .inr j => Further.source (D.further j)
end ShoreData.Roster
namespace ShoreData.Roster.Fifth
open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase
abbrev SignedData := Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.SignedData
noncomputable abbrev asList (B : SignedData) : Lists :=
  ⟨B.third,B.extra,fun j => Further.source (B.label j),B.opposite⟩
end ShoreData.Roster.Fifth
namespace ShoreData.Roster.Fifth.TorsionPoint
open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase
@[expose] def inOrbit (F : Presentation) (X : Point) : Prop :=
  ∃ t : ℂ, ‖t‖ = 1 ∧ ∃ g : Frame, X = view g (F t)
@[expose] def torsionPair (X : Point) : Prop :=
  ∀ (b : Bool) (j : Time), IsOfFinOrder (X b j)
end ShoreData.Roster.Fifth.TorsionPoint

/-! ## The circle and ninth-root assertions on the original data -/
namespace ShoreData.Roster.Fifth.Displayed
open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase
open TorsionPoint
@[expose] def candidates {n : ℕ} [NeZero n] (v : ZMod n → ℂ) : Set (ZMod n → ℂ) :=
  {x | x 0 = 1 ∧ (∀ j, IsOfFinOrder (x j)) ∧
    ∀ h : ZMod n, h ≠ 0 → (∑ j, v (j + h) / v j) + (∑ j, x (j + h) / x j) = -2}
@[expose] def fixedRows (X : Point) : Prop :=
  ∀ b, X b 0 = 1 ∧ X (!b) ∈ candidates (X b) ∧ (candidates (X b)).Finite
@[expose] def schemes (ω : ℂ) (X : Point) : Prop :=
  ∀ b : Bool,
    let w := weights ω (X (!b))
    X b 0 = 1 ∧ X (!b) ∈ mates (X b) ∧
      BoundaryFibre.finiteFibre (forward ω) (backward ω) w 0 ∧
      (∀ z, z ∈ mates (X b) ↔ unitRow z ∧ z ∈ actual ω w) ∧
      (mates (X b)).Finite ∧ (candidates (X b)).Finite
noncomputable abbrev decoded (y : Pair) (ξ : ℂ) : Point :=
  fun b => NinthFibre.row (y b) ξ
@[expose] def ninthClause : Prop :=
  NamedNine.readerCounts ∧ NamedNine.namedLabels ∧
  ∀ (k : Index) (y : Pair), ReaderSame (key k) y →
  ∀ ξ : ℂ, IsPrimitiveRoot ξ 9 →
    fixedRows (decoded y ξ) ∧
    ((k.val < 32 ∧ k.val ≠ 9) ∨ 32 ≤ k.val →
      ∀ ω : ℂ, IsPrimitiveRoot ω 26 → schemes ω (decoded y ξ))
@[expose] def onOrbit (F : Presentation) : Prop :=
  ∀ X, inOrbit F X → torsionPair X → fixedRows X
end ShoreData.Roster.Fifth.Displayed
namespace ShoreRoster.OriginalTernaryPremises
abbrev Row := RFT31.OriginalTernaryPremises.Row
abbrev Roster := Fin 155 → Row
@[expose] def word (r : Row) (side : Bool) (j : ZMod r.n) : Fin 3 :=
  letI : NeZero r.n := ⟨r.nonzero⟩
  r.code side ⟨j.val, j.val_lt⟩
@[expose] def decoded (r : Row) (ξ : ℂ) (side : Bool) (j : ZMod r.n) : ℂ :=
  ξ ^ (word r side j).val
abbrev boundedLiteral (k : Fin 44) (code : Bool → Fin k.val.succ → Fin 3) : Row :=
  ⟨k.val.succ, Nat.succ_ne_zero _, Nat.succ_le_of_lt k.isLt, code⟩
end ShoreRoster.OriginalTernaryPremises
namespace ShoreData.Roster.Fifth.Mod60
open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase
abbrev Digits := Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Mod60.Digits
noncomputable abbrev raw (ζ : ℂ) (X : Digits) : Further.Raw :=
  ⟨fun b j => (ζ ^ 10) ^ X.color b j,X.height,X.base⟩
abbrev indexedStart (i : Fin 29) : Digits :=
  ⟨fun b j => 2 * Finite29.tone (Finite29.AnchorSlot.word i b) j.val,
    fun b => Finite29.height (Finite29.AnchorSlot.word i b),fun _ => -1⟩
abbrev Inventory := Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Mod60.Inventory
noncomputable abbrev display (ζ : ℂ) (B : Inventory) : SignedData :=
  ⟨ζ^20,raw ζ ∘ B.extra,raw ζ ∘ B.target,B.opposite⟩
end ShoreData.Roster.Fifth.Mod60
namespace ShoreData.Roster.Fifth.Action
abbrev leader (k : Fin 12) : Fin 29 :=
  match k.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 5
  | 5 => 6
  | 6 => 9
  | 7 => 10
  | 8 => 17
  | 9 => 18
  | 10 => 21
  | 11 => 22
  | _ => 0
end ShoreData.Roster.Fifth.Action
namespace ShoreData.Roster.Fifth.Action.Eighteen
abbrev Blocks := Fin 12 ⊕ Fin 6
end ShoreData.Roster.Fifth.Action.Eighteen
namespace ShoreData.Roster.Fifth.SixInputs
@[expose] def cell (i : Fin 6) (b : Bool) (j : Fin 26) : ℤ × ℤ :=
  match i.val, b with
  | 0, false =>
      (([11,11,11,0,3,4,3,7,8,4,7,11,3,7,7,7,0,3,8,3,11,4,8,11,7,3] : List ℤ).get j,
       ([1,1,1,0,1,0,1,1,0,0,1,1,1,1,1,1,0,1,0,1,1,0,0,1,1,1] : List ℤ).get j)
  | 0, true =>
      (([0,11,11,11,3,7,11,8,4,11,3,8,3,0,7,7,7,3,11,7,4,8,7,3,4,3] : List ℤ).get j,
       ([0,-1,-1,-1,-1,-1,-1,0,0,-1,-1,0,-1,0,-1,-1,-1,-1,-1,-1,0,0,-1,-1,0,-1] : List ℤ).get j)
  | 1, false =>
      (([0,0,3,9,4,8,3,9,11,1,4,8,4,8,7,5,7,5,3,9,11,1,7,5,11,1] : List ℤ).get j,
       ([0,0,-1,-1,0,0,-1,-1,-1,-1,0,0,0,0,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1] : List ℤ).get j)
  | 1, true =>
      (([3,9,0,0,7,5,11,1,7,5,3,9,11,1,11,1,8,4,8,4,7,5,3,9,8,4] : List ℤ).get j,
       ([1,1,0,0,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,1,1,1,1,0,0] : List ℤ).get j)
  | 2, false =>
      (([0,0,11,1,3,9,11,1,8,4,3,9,3,9,7,5,7,5,11,1,8,4,7,5,8,4] : List ℤ).get j,
       ([0,0,-1,-1,-1,-1,-1,-1,0,0,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,0,0,-1,-1,0,0] : List ℤ).get j)
  | 2, true =>
      (([11,1,11,1,3,9,3,9,4,8,7,5,3,9,7,5,0,0,4,8,11,1,4,8,7,5] : List ℤ).get j,
       ([1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,1,0,0,0,0,1,1,0,0,1,1] : List ℤ).get j)
  | 3, false =>
      (([0,11,11,11,3,7,11,4,8,11,3,4,3,0,7,7,7,3,11,7,8,4,7,3,8,3] : List ℤ).get j,
       ([0,-1,-1,-1,-1,-1,-1,0,0,-1,-1,0,-1,0,-1,-1,-1,-1,-1,-1,0,0,-1,-1,0,-1] : List ℤ).get j)
  | 3, true =>
      (([11,11,11,0,3,8,3,7,4,8,7,11,3,7,7,7,0,3,4,3,11,8,4,11,7,3] : List ℤ).get j,
       ([1,1,1,0,1,0,1,1,0,0,1,1,1,1,1,1,0,1,0,1,1,0,0,1,1,1] : List ℤ).get j)
  | 4, false =>
      (([0,3,4,3,1,8,4,7,5,3,1,7,1,0,9,8,9,11,4,8,5,7,9,11,5,11] : List ℤ).get j,
       ([0,-1,0,-1,-1,0,0,-1,-1,-1,-1,-1,-1,0,-1,0,-1,-1,0,0,-1,-1,-1,-1,-1,-1] : List ℤ).get j)
  | 4, true =>
      (([0,9,4,9,7,8,4,1,11,9,7,1,7,0,3,8,3,5,4,8,11,1,3,5,11,5] : List ℤ).get j,
       ([0,-1,0,-1,-1,0,0,-1,-1,-1,-1,-1,-1,0,-1,0,-1,-1,0,0,-1,-1,-1,-1,-1,-1] : List ℤ).get j)
  | _, false =>
      (([0,11,5,11,9,7,5,4,8,11,9,4,9,0,1,7,1,3,5,7,8,4,1,3,8,3] : List ℤ).get j,
       ([0,-1,-1,-1,-1,-1,-1,0,0,-1,-1,0,-1,0,-1,-1,-1,-1,-1,-1,0,0,-1,-1,0,-1] : List ℤ).get j)
  | _, true =>
      (([11,1,3,5,11,5,0,9,8,9,7,4,8,1,11,9,7,1,7,0,3,4,3,5,8,4] : List ℤ).get j,
       ([1,1,1,1,1,1,0,1,0,1,1,0,0,1,1,1,1,1,1,0,1,0,1,1,0,0] : List ℤ).get j)
@[expose] def X (i : Fin 6) : Mod60.Digits where
  color b j :=
    let p := cell i b ⟨j.val, ZMod.val_lt j⟩
    ((p.1 + p.2) % 12).toNat / 2
  height b j := (cell i b ⟨j.val, ZMod.val_lt j⟩).2
  base b :=
    match i.val, b with
    | 0, false => 0
    | 0, true => -1
    | 4, true => -1
    | _, false => -1
    | _, true => 0
end ShoreData.Roster.Fifth.SixInputs
namespace ShoreRoster.OriginalSix.Pilot.FaceBridge
open ShoreData
open ShoreData.ThreePower.Circle
open ShoreData.Roster
open ShoreData.Roster.Fifth
open ShoreData.Roster.Fifth.Action.Eighteen
@[expose] def number18 : Blocks → Target
  | .inl k => ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right 12 6)⟩
  | .inr i => ⟨12 + i.val, Nat.add_lt_add_left i.isLt 12⟩
@[expose] def address18 (j : Target) : Blocks :=
  if h : j.val < 12 then .inl ⟨j.val, h⟩
  else .inr ⟨j.val - 12, Nat.sub_lt_right_of_lt_add (Nat.le_of_not_lt h) j.isLt⟩
@[expose] def selected18 : Blocks → Mod60.Digits
  | .inl k => Mod60.indexedStart (Action.leader k)
  | .inr i => SixInputs.X i
@[expose] def candidate18 : Mod60.Inventory where
  extra := SixInputs.X
  target j := selected18 (address18 j)
  opposite := number18 (.inl 0)
end ShoreRoster.OriginalSix.Pilot.FaceBridge

/-! ## Finitely many exceptional unit parameters on each circle -/
namespace ShoreData.Roster.Fifth.Displayed.Numbered
open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase
noncomputable abbrev originalDisplay (ζ : ℂ) : Lists :=
  asList (Mod60.display ζ ShoreRoster.OriginalSix.Pilot.FaceBridge.candidate18)
@[expose] def CircleCore (ζ : ℂ) : Prop :=
  let D := originalDisplay ζ
  (∀ j : Target, onOrbit (D.circle j)) ∧
    ∀ ω : ℂ, IsPrimitiveRoot ω 26 →
      (∀ (i : Origin) (t : ℂ), IsOfFinOrder t → t ^ 12 ≠ 1 → schemes ω (supplied D i t)) ∧
      (∀ j : Target, ∃ E : Set ℂ, E.Finite ∧
        ∀ t : ℂ, ‖t‖ = 1 → t ∉ E → schemes ω (D.circle j t))
end ShoreData.Roster.Fifth.Displayed.Numbered
namespace ShoreData.Roster.Fifth.Displayed.Numbered
open NinthRoster NinthRoster.LaurentImages
@[expose] def PrintedFourParameterClauses : Prop :=
  ∀ j : Target, (j = 0 ∨ j = 7 ∨ j = 8 ∨ j = 10) →
    ∀ ζ ω : ℂ, IsPrimitiveRoot ζ 60 → IsPrimitiveRoot ω 26 →
      ∀ t : ℂ, IsOfFinOrder t → schemes ω ((originalDisplay ζ).circle j t)
end ShoreData.Roster.Fifth.Displayed.Numbered

/-! ## The 155 pairs in source order. Fields give length minus one and two base-three words. -/
namespace ShoreRoster.OriginalTernaryPremises.CompactLiteralRoster
abbrev PackedRow := RFT31.OriginalTernaryPremises.CompactLiteralRoster.PackedRow
abbrev decodePacked (p : PackedRow) : Row :=
  boundedLiteral p.nMinusOne (fun side j =>
    ⟨(if side then p.b else p.a) / 3 ^ j.val % 3, Nat.mod_lt _ (Nat.zero_lt_succ 2)⟩)
@[expose] def packedRoster : Fin 155 → PackedRow := ![
  ⟨1, 7, 7⟩,
  ⟨4, 156, 156⟩,
  ⟨7, 6357, 5637⟩,
  ⟨7, 4197, 4197⟩,
  ⟨10, 150606, 111096⟩,
  ⟨10, 154476, 111150⟩,
  ⟨13, 4537791, 4561059⟩,
  ⟨13, 2626515, 2792457⟩,
  ⟨16, 109758078, 65677536⟩,
  ⟨16, 109633122, 108363072⟩,
  ⟨16, 61994268, 80846730⟩,
  ⟨16, 74398284, 79317774⟩,
  ⟨19, 2142690003, 1845913761⟩,
  ⟨19, 2184122961, 1877658507⟩,
  ⟨19, 2257494327, 1926246807⟩,
  ⟨19, 3309143895, 1706590125⟩,
  ⟨19, 3051229527, 2994963687⟩,
  ⟨19, 2273969727, 3267926325⟩,
  ⟨19, 3376007127, 1402451235⟩,
  ⟨19, 3351210435, 2872746435⟩,
  ⟨19, 2280201543, 1497521691⟩,
  ⟨19, 1935811737, 2492897097⟩,
  ⟨19, 2824898193, 3382604823⟩,
  ⟨19, 2278673073, 2477550411⟩,
  ⟨19, 2276343027, 2047027149⟩,
  ⟨19, 3311125785, 2304805761⟩,
  ⟨22, 82494380988, 50676735546⟩,
  ⟨22, 61419117348, 60551611650⟩,
  ⟨22, 61289839404, 78764806062⟩,
  ⟨25, 1676862140859, 1188155351817⟩,
  ⟨25, 1487478537603, 1313609911353⟩,
  ⟨25, 1578245277843, 1636540082073⟩,
  ⟨25, 2171576212713, 1367935828083⟩,
  ⟨25, 1532876032827, 1392297745617⟩,
  ⟨25, 2158562872593, 1571018051547⟩,
  ⟨25, 2158562872593, 1649586815163⟩,
  ⟨25, 1649587996305, 1438734131451⟩,
  ⟨25, 1649587996305, 1595637141003⟩,
  ⟨25, 1586730217707, 1634555024865⟩,
  ⟨25, 1682161309899, 1459967386401⟩,
  ⟨25, 1589065706259, 1466170424073⟩,
  ⟨25, 1596421548081, 1571018051547⟩,
  ⟨25, 2135886808545, 1595637141003⟩,
  ⟨25, 1213254882891, 1571237882523⟩,
  ⟨25, 2053554273603, 1466306749233⟩,
  ⟨25, 1382427845667, 1024696450611⟩,
  ⟨25, 2508495698889, 1303135464771⟩,
  ⟨25, 2252213021457, 1367283774249⟩,
  ⟨25, 2186114338233, 2131272906777⟩,
  ⟨25, 1628229183993, 2379824461233⟩,
  ⟨25, 2381374142217, 1597450854483⟩,
  ⟨25, 2195412424137, 2464540355025⟩,
  ⟨25, 2195412424137, 1678034265651⟩,
  ⟨25, 1631328545961, 2409871110345⟩,
  ⟨25, 2468156277321, 2468156277321⟩,
  ⟨25, 2468156277321, 1251140144553⟩,
  ⟨25, 2468156277321, 2127829171257⟩,
  ⟨25, 2468156277321, 1646222758785⟩,
  ⟨25, 1526595939459, 1552510105947⟩,
  ⟨25, 1251140144553, 1251140144553⟩,
  ⟨25, 1251140144553, 1646222758785⟩,
  ⟨28, 27100268331084, 44110632179556⟩,
  ⟨28, 57306331312560, 44510813552556⟩,
  ⟨28, 39774900043404, 32722559273844⟩,
  ⟨28, 27613690177194, 44872618067046⟩,
  ⟨28, 42849327324402, 60846918192828⟩,
  ⟨31, 1063313221308255, 737087393892033⟩,
  ⟨31, 1180582895413845, 754336001514825⟩,
  ⟨31, 1711138092711615, 1160508114813969⟩,
  ⟨31, 820297084354605, 917138940165459⟩,
  ⟨31, 977622607875483, 775718343840429⟩,
  ⟨31, 981294983485659, 1202133266921691⟩,
  ⟨31, 1529909361841275, 873062047081107⟩,
  ⟨31, 1359363045276009, 938498514012549⟩,
  ⟨34, 41327430395280390, 17829106241737770⟩,
  ⟨34, 25185893674467888, 31625775838073736⟩,
  ⟨34, 42677883301079232, 23328780595493508⟩,
  ⟨34, 37727720413150194, 26728449331353894⟩,
  ⟨34, 47072327794901208, 19345478965562304⟩,
  ⟨34, 43432827000205680, 30968318055865554⟩,
  ⟨34, 42563109962091798, 43277645619049158⟩,
  ⟨34, 48313883585945952, 35862823863901386⟩,
  ⟨34, 24270062585604480, 36320506137357678⟩,
  ⟨34, 24270062585604480, 31452334105411296⟩,
  ⟨34, 40871300830147080, 21046571412697908⟩,
  ⟨34, 31611264000225246, 41878345926035322⟩,
  ⟨34, 40435976920389372, 20334402808359678⟩,
  ⟨34, 31863834972044118, 32185779838261776⟩,
  ⟨37, 1196041251598043787, 1176391956223675089⟩,
  ⟨37, 1159570255325289507, 811367002225877067⟩,
  ⟨37, 836603905947960879, 794734887973574421⟩,
  ⟨37, 1159623350955404829, 631621427014629783⟩,
  ⟨37, 1294441487020393281, 1115255602970141589⟩,
  ⟨40, 23613778089690624828, 14545818589827653388⟩,
  ⟨40, 16475039651843226666, 21539348062653313170⟩,
  ⟨40, 23381519976357156666, 17488547216003860524⟩,
  ⟨43, 862418432033823557439, 850096632931270367211⟩,
  ⟨43, 603078762743403810759, 809373977500452171507⟩,
  ⟨43, 838102872348559998495, 597298368927184593417⟩,
  ⟨43, 830313591413432777397, 648065178370539518931⟩,
  ⟨43, 497910594302880980535, 812192571177686700705⟩,
  ⟨43, 612674929002052666413, 807456256658768321955⟩,
  ⟨43, 495583818619028668461, 576789853196872909161⟩,
  ⟨43, 526171760135928085365, 926290609130096953515⟩,
  ⟨43, 531773851949170797789, 916421904016325865963⟩,
  ⟨43, 653648842786261520421, 807452581120780675347⟩,
  ⟨43, 859018017977838588321, 574820147809685915703⟩,
  ⟨43, 546535811460954902193, 582789415722246549621⟩,
  ⟨43, 919726047728514178965, 854251466834872020195⟩,
  ⟨43, 832704513623574993621, 890092183402803092193⟩,
  ⟨43, 529348843318772856951, 581838280878994691553⟩,
  ⟨43, 812255612274527399415, 538196119700655477915⟩,
  ⟨43, 610049039256726739821, 909838863813607024329⟩,
  ⟨43, 939639563503334821575, 567172994455817183169⟩,
  ⟨43, 599058158843597237559, 898081636271922221193⟩,
  ⟨43, 807173121048467903235, 574970471212902674175⟩,
  ⟨43, 829239022718271157221, 800364469636123127865⟩,
  ⟨43, 519838800556710098907, 802077060210778083429⟩,
  ⟨43, 642314696102487469503, 811619649023823004779⟩,
  ⟨43, 533484761503362725817, 468384079748625421605⟩,
  ⟨43, 639744050422040133699, 915846713670693244383⟩,
  ⟨43, 838301958058546703403, 512694378837855281151⟩,
  ⟨43, 600854098046320580715, 804755103113557648917⟩,
  ⟨43, 510504036391856751381, 641264121490884316587⟩,
  ⟨43, 947744533159592744493, 641264183342952803955⟩,
  ⟨43, 869184918691183897605, 844222393146574652355⟩,
  ⟨43, 859879051302951704925, 461758930998792678225⟩,
  ⟨43, 919177550363462902947, 823665934159491239613⟩,
  ⟨43, 647339488668306459711, 917089059914676611955⟩,
  ⟨43, 485498558398586656059, 938298978946647273789⟩,
  ⟨43, 946184701942883312109, 916701767962902732123⟩,
  ⟨43, 540879155108802296325, 921120672070154639475⟩,
  ⟨43, 528002517816766393461, 923892114136406006763⟩,
  ⟨43, 626436803264581358523, 604878078955707312309⟩,
  ⟨43, 934461054990655493301, 957694257702584422515⟩,
  ⟨43, 848934908175762448515, 646964605540682095797⟩,
  ⟨43, 607503054758922516069, 625217549024496506283⟩,
  ⟨43, 928855668919442506245, 796520093294567747745⟩,
  ⟨43, 652132428332600647125, 588316942185799305051⟩,
  ⟨43, 597475744843552867431, 506237377903236580491⟩,
  ⟨43, 831893916847274607789, 801890671967915706297⟩,
  ⟨43, 517951530420575262795, 612467981018625225645⟩,
  ⟨43, 569155556882491672023, 815352754342230344169⟩,
  ⟨43, 972433625112053202573, 817134461638052148945⟩,
  ⟨43, 600576755065800441435, 804304753119169466013⟩,
  ⟨43, 931533504234699864123, 915265546551454278159⟩,
  ⟨43, 971886107212644231243, 624015227564697605031⟩,
  ⟨43, 527481834394906341243, 586844870298695423829⟩,
  ⟨43, 653782432239442308357, 786030054498641935305⟩,
  ⟨43, 528754836387933573525, 592418885791731999795⟩,
  ⟨43, 813801912292162553355, 605104824684782716605⟩,
  ⟨43, 832452580828417940271, 889404438391241962761⟩,
  ⟨43, 979700359437252099495, 781341646524683138865⟩,
  ⟨43, 821515849783030793799, 889388188243001973297⟩,
  ⟨43, 617516788568454959823, 451734033314108557161⟩
]
@[expose] def compactRoster : Roster := fun i => decodePacked (packedRoster i)
end ShoreRoster.OriginalTernaryPremises.CompactLiteralRoster
namespace ShoreData.Roster.Fifth.Displayed.Numbered
open ShoreRoster.OriginalTernaryPremises (decoded)
open ShoreRoster.OriginalTernaryPremises.CompactLiteralRoster (compactRoster)
@[expose] def CompactLiteralRosterFinite : Prop :=
  ∀ ξ : ℂ, ξ ^ 3 = 1 → ξ ≠ 1 →
    ∀ (i : Fin 155) (side : Bool),
      letI : NeZero (compactRoster i).n := ⟨(compactRoster i).nonzero⟩
      (candidates (ShoreRoster.OriginalTernaryPremises.decoded (compactRoster i) ξ side)).Finite
@[expose] def PrintedCompactClauses : Prop :=
  CompactLiteralRosterFinite ∧ ninthClause ∧
    (∀ ζ : ℂ, IsPrimitiveRoot ζ 60 → CircleCore ζ) ∧ PrintedFourParameterClauses
end ShoreData.Roster.Fifth.Displayed.Numbered
namespace ShoreData.Roster.Fifth.Displayed.Numbered
open NinthRoster NinthRoster.LaurentImages TorsionPoint
open ShoreRoster.OriginalTernaryPremises (decoded)
open ShoreRoster.OriginalTernaryPremises.CompactLiteralRoster (compactRoster)
@[expose] def CompactPhysical26Clauses : Prop :=
  (∀ i : Fin 155, (compactRoster i).n = 26 ↔ 29 ≤ i.val ∧ i.val < 61) ∧
    ∀ (k : Fin 32) (ξ : ℂ), ξ ^ 3 = 1 → ξ ≠ 1 →
      let r := compactRoster (Fin.castAdd 94 (Fin.natAdd 29 k))
      ∃ hn : r.n = 26,
        let X : Point := fun b j =>
            ShoreRoster.OriginalTernaryPremises.decoded r ξ b (cast (congrArg ZMod hn.symm) j)
        fixedRows X ∧ (k.val ≠ 9 → ∀ ω : ℂ, IsPrimitiveRoot ω 26 → schemes ω X)

/-! ## Indices here start at zero. The printed list starts at one. -/
@[expose] def CompactMarkedOrdinalClauses : Prop :=
  ∀ ζ ω : ℂ, IsPrimitiveRoot ζ 60 → IsPrimitiveRoot ω 26 →
    ∀ i : Fin 29, (i = 16 ∨ i = 17 ∨ i = 25 ∨ i = 26) →
      (∀ t : ℂ, IsOfFinOrder t → schemes ω (supplied (originalDisplay ζ) (.inl i) t)) ∧
        ∀ X, inOrbit (supplied (originalDisplay ζ) (.inl i)) X → torsionPair X → schemes ω X
@[expose] def CompactOriginalRosterClauses : Prop :=
  ∀ ζ : ℂ, IsPrimitiveRoot ζ 60 →
    let D := originalDisplay ζ
    (∀ (j k : Target), tracked (D.circle j) (D.circle k) → j = k) ∧
      ∃ f : Origin → Target, Function.Surjective f ∧
        ∀ i, tracked (supplied D i) (D.circle (f i))
@[expose] def PrintedCompactFullClauses : Prop :=
  PrintedCompactClauses ∧ CompactPhysical26Clauses ∧
    CompactMarkedOrdinalClauses ∧ CompactOriginalRosterClauses
end ShoreData.Roster.Fifth.Displayed.Numbered

namespace FixedShore
open ShoreData

/-- Every ternary pair through length 44 has finitely many dephased torsion
mates for each shore. At lengths above one, each mate has a bounded common
exponent. Full reciprocal fibres are finite for all 49 named ninth-root classes,
including key 9. -/
theorem allTernaryAndNinth : MateRange.conclusion :=
  by sorry

/-- For the 18 circle orbits the full fibres are finite off a finite
set of unit parameters on each circle. This also holds at torsion parameters
outside the twelfth roots in all 35 presentations, and at every torsion parameter
on the four marked orbits. Read the clauses for key 9 with the preceding theorem. -/
theorem namedPairsAndOrbits : Roster.Fifth.Displayed.Numbered.PrintedCompactFullClauses :=
  by sorry

end FixedShore
