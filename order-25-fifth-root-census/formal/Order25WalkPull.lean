module

public import Order25WalkLines

/-! Separate the row and fibre actions by taking powers of the pullback. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.Walk
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open Offsets CountAct
open Reversal (plain)
open LegendrePairs.Order25.Lines.Orbit (clock mass mass_fixed)

/-- Pull back along s ↦ s+c, preserving the actual zero gauge. -/
@[expose]
def translate (c : F) : W →ₗ[F] W where
  toFun w := ⟨fun s => w.val (s+c)-w.val c,by
    change w.val (0+c)-w.val c = 0
    rw [zero_add,sub_self]⟩
  map_add' x y := by
    apply Subtype.ext
    funext s
    change x.val (s+c)+y.val (s+c)-(x.val c+y.val c) =
      (x.val (s+c)-x.val c)+(y.val (s+c)-y.val c)
    ring
  map_smul' a x := by
    apply Subtype.ext
    funext s
    change a*x.val (s+c)-a*x.val c = a*(x.val (s+c)-x.val c)
    ring

theorem translate_pair (i j : F) (w : W) :
    translate i (translate j w) = translate (i+j) w := by
  apply Subtype.ext
  funext s
  change w.val (s+i+j)-w.val j-(w.val (i+j)-w.val j) = w.val (s+(i+j))-w.val (i+j)
  rw [add_assoc s]
  ring

theorem translate_zero (w : W) : translate 0 w = w := by
  apply Subtype.ext
  funext s
  have h : w.val 0 = 0 := w.property
  change w.val (s+0)-w.val 0 = w.val s
  rw [add_zero,h,sub_zero]

/-- Shift a row function by one and subtract its old value at one to keep it anchored. -/
abbrev slide : W →ₗ[F] W := translate 1

theorem fifth (w : W) : slide (slide (slide (slide (slide w)))) = w := by
  unfold slide
  rw [translate_pair,translate_pair,translate_pair,translate_pair,
    show (1:F)+1+1+1+1 = 0 by decide,translate_zero]

theorem plain_fixed : slide (Cycles.v plain) = Cycles.v plain := by
  apply Subtype.ext
  funext s
  change s+1-1 = s
  rw [add_sub_cancel_right]

/-- Apply the affine fibre substitution and the anchored unit row shift together. -/
@[expose]
def raw (a : Aff) : (F → W) →ₗ[F] (F → W) where
  toFun d k := slide (d (key a k))
  map_add' x y := funext fun k => map_add slide (x (key a k)) (y (key a k))
  map_smul' c x := funext fun k => map_smul slide c (x (key a k))

theorem actual (a : Aff) (d : F → W) (k s : F) :
    (raw a d k).val s = (d (clock (step,a) k)).val (step s) -
      (d (clock (step,a) k)).val (step 0) := by
  change (d (key a k)).val (s+1)-(d (key a k)).val 1 =
    (d (key a k)).val (s+1)-(d (key a k)).val (0+1)
  rw [zero_add]

theorem allowed (a : Aff) (d : F → W) (hd : d ∈ Gauge base) :
    raw a d ∈ Gauge base := by
  obtain ⟨f,g,h,hd'⟩ := (relation base d).mp hd
  refine (relation base _).mpr ⟨slide f + a.2 • slide g,a.1.val • slide g,
    fun k => h (key a k),?_⟩
  intro k
  change slide (d (key a k)) = slide f + a.2 • slide g + k • (a.1.val • slide g) -
    h (key a k) • Cycles.v plain
  rw [hd',map_sub,map_add,map_smul,map_smul]
  change slide f + (a.1.val*k+a.2) • slide g - h (key a k) • slide (Cycles.v plain) = _
  rw [plain_fixed,add_smul,← mul_smul,mul_comm k a.1.val]
  rw [add_comm ((a.1.val*k) • slide g) (a.2 • slide g),add_assoc]

/-- The induced map on phase classes for the constant identity direction. -/
def turn (a : Aff) : Space base →ₗ[F] Space base := descend base (raw a) (allowed a)
/-- Classes invariant under the unit row shift combined with the given affine fibre map. -/
abbrev held (a : Aff) := fixed base (turn a)

theorem turn_mk (a : Aff) (d : F → W) :
    turn a ((Gauge base).mkQ d) = (Gauge base).mkQ (raw a d) :=
  descend_mk base (raw a) (allowed a) d

theorem fixed_mass (a : Aff) : mass (step,a) base = Nat.card ↥(held a) :=
  mass_fixed (step,a) base (raw a) (allowed a) (actual a)

/-- The affine map that leaves every fibre label unchanged. -/
abbrev still : Aff := translation 0

theorem idle_key (k : F) : key still k = k := clock_idle step k
theorem tame_still : Tame still := by intro k; simp only [idle_key]

/-- Taking a fourth power kills the key actor, not the row actor. Multiplying
by one pure row shift then restores the original cell. -/
theorem fifth_split (a : Aff) (ha : Tame a) (x : Space base) :
    turn still (turn a (turn a (turn a (turn a x)))) = x := by
  obtain ⟨d,rfl⟩ := (Gauge base).mkQ_surjective x
  rw [turn_mk,turn_mk,turn_mk,turn_mk,turn_mk]
  apply congrArg (Gauge base).mkQ
  funext k
  change slide (slide (slide (slide (slide (d (key a (key a (key a (key a (key still k)))))))))) =
    d k
  rw [idle_key,ha k,fifth]

theorem row_held (a : Aff) (ha : Tame a) {x : Space base} (hx : x ∈ held a) :
    x ∈ held still := by
  have h : turn a x = x := hx
  have u := fifth_split a ha x
  rw [h,h,h,h] at u
  exact u

end Order25.RowIncidence.Geometry.Walk
