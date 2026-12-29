module

public import BHT4MonicTransfer
public import BHT4IndependentRotations
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.Normal.Basic

/- The carrier, one common finite Galois extension, and two
   labelled factorizations are inputs. Distinctness, the two transitive
   actions, and a pair of different parities are not assumed. -/
namespace BHP3CRT.Cubic

open BHP3CRT.Rotations

universe u

/-- One field automorphism performs both designated permutations of the two root triples. -/
@[expose] public def realizes (K : Type u) {L : Type u} [Field K] [Field L] [Algebra K L]
    (r s : Label → L) (p q : Move) : Prop :=
  ∃ g : L ≃ₐ[K] L, (∀ i, g (r i) = r (act p i)) ∧ (∀ i, g (s i) = s (act q i))

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

/-- Labelled roots via all three coefficients of a monic cubic. -/
public structure RootTriple (a b c : K) (r : Label → L) : Prop where
  /-- Quadratic coefficient of the monic cubic from the sum of its labeled roots. -/
  sumEq : algebraMap K L a = -(r Label.o + r Label.a + r Label.b)
  /-- Linear coefficient from the sum of the pairwise products. -/
  pairEq : algebraMap K L b =
    r Label.o*r Label.a + r Label.o*r Label.b + r Label.a*r Label.b
  /-- Constant term from the negative product of the roots. -/
  prodEq : algebraMap K L c = -(r Label.o*r Label.a*r Label.b)

/-- Vieta conditions for the generic cubic at parameter `t`. -/
@[expose] public def tripleAt (t : K) (r : Label → L) : Prop :=
  RootTriple (-(t+t^2)/2) (-(t+t^2)/2) (t^3) r

/-- Vandermonde product detecting coincidences among the three roots. -/
@[expose] public def vand (r : Label → L) :=
  (r Label.o-r Label.a)*(r Label.o-r Label.b)*(r Label.a-r Label.b)

variable {r s : Label → L} {a b c d e f : K}

private theorem vand_sq (T : RootTriple a b c r) :
    vand r ^ 2 = algebraMap K L (disc3 a b c) := by
  unfold vand disc3
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, T.sumEq, T.pairEq, T.prodEq]
  ring

private theorem distinct_of_vand (h : vand r ≠ 0) : Function.Injective r := by
  intro i j he
  cases i <;> cases j <;>
    first | rfl | (exfalso; apply h; unfold vand; rw [he]; ring)

private theorem sign_vand (g : L ≃ₐ[K] L) (p : Move)
    (hp : ∀ i, g (r i) = r (act p i)) :
    g (vand r) = if odd p = true then -vand r else vand r := by
  unfold vand
  simp only [map_mul, map_sub, hp]
  cases p <;> simp [odd, act] <;> ring

private theorem factored (T : RootTriple a b c r) (x : L) :
    Polynomial.aeval x (cubicP a b c) =
      (x-r Label.o)*(x-r Label.a)*(x-r Label.b) := by
  rw [Polynomial.aeval_def, eval_cubicP, T.sumEq, T.pairEq, T.prodEq]
  ring

private theorem vanishes (T : RootTriple a b c r) (i : Label) :
    Polynomial.aeval (r i) (cubicP a b c) = 0 := by
  rw [factored T]
  cases i <;> simp

private theorem encoded (T : RootTriple a b c r) (ir : Function.Injective r)
    (g : L ≃ₐ[K] L) : ∃ p, ∀ i, g (r i) = r (act p i) := by
  have image (i : Label) : ∃ j, g (r i) = r j := by
    have h := congrArg g (vanishes T i)
    rw [Polynomial.aeval_def, eval_cubicP] at h
    have k : Polynomial.aeval (g (r i)) (cubicP a b c) = 0 := by
      rw [Polynomial.aeval_def, eval_cubicP]
      simpa only [map_zero, map_pow, map_add, map_mul, AlgEquiv.commutes] using h
    rw [factored T] at k
    rcases mul_eq_zero.mp k with k | k
    · rcases mul_eq_zero.mp k with k | k
      · exact ⟨Label.o, sub_eq_zero.mp k⟩
      · exact ⟨Label.a, sub_eq_zero.mp k⟩
    · exact ⟨Label.b, sub_eq_zero.mp k⟩
  have diff {x y i j : Label} (hx : g (r x) = r i) (hy : g (r y) = r j)
      (hxy : x ≠ y) : i ≠ j := fun he =>
    hxy (ir (g.injective (hx.trans ((congrArg r he).trans hy.symm))))
  obtain ⟨i, hi⟩ := image Label.o
  obtain ⟨j, hj⟩ := image Label.a
  obtain ⟨k, hk⟩ := image Label.b
  obtain ⟨u0,u1,u2⟩ := BHP3CRT.Rotations.encode i j k (diff hi hj (by intro he; cases he))
    (diff hj hk (by intro he; cases he)) (diff hk hi (by intro he; cases he))
  refine ⟨code i j, ?_⟩
  intro l
  cases l
  · rw [u0, hi]
  · rw [u1, hj]
  · rw [u2, hk]

private theorem closed_pair (r s : Label → L) : BHP3CRT.Rotations.Closed (realizes K r s) := by
  intro p q m n h k
  obtain ⟨g,gr,gs⟩ := h
  obtain ⟨v,vr,vs⟩ := k
  exact ⟨v.trans g, fun i => by rw [AlgEquiv.trans_apply, vr, gr, act_comp],
    fun i => by rw [AlgEquiv.trans_apply, vs, gs, act_comp]⟩

private theorem reaches [Normal K L] (T : RootTriple a b c r) (U : RootTriple d e f s)
    (ir : Function.Injective r) (js : Function.Injective s) (irr : Irreducible (cubicP a b c)) :
    Reaches (realizes K r s) := by
  have mover (j : Label) : ∃ p q, realizes K r s p q ∧ act p Label.o = j := by
    have ne : cubicP a b c ≠ 0 := by
      intro he
      have hd := degree_cubicP a b c
      rw [he] at hd
      simp at hd
    have alg : IsAlgebraic K (r j) := ⟨cubicP a b c, ne, vanishes T j⟩
    have mp := minpoly.eq_of_irreducible_of_monic irr (vanishes T j) (monic_cubicP a b c)
    obtain ⟨g,hg⟩ := minpoly.exists_algEquiv_of_root (x := r Label.o) alg
      (by rw [← mp]; exact vanishes T Label.o)
    obtain ⟨p,hp⟩ := encoded T ir g
    obtain ⟨q,hq⟩ := encoded U js g
    exact ⟨p,q,⟨g,hp,hq⟩,ir ((hp Label.o).symm.trans hg)⟩
  exact ⟨mover Label.a, mover Label.b⟩

private theorem opposite [IsGalois K L] [FiniteDimensional K L]
    (T : RootTriple a b c r) (U : RootTriple d e f s)
    (ir : Function.Injective r) (js : Function.Injective s)
    (nb : ∀ w : K, algebraMap K L w ≠ vand r * vand s) :
    ∃ p q, realizes K r s p q ∧ odd p ≠ odd q := by
  apply Classical.byContradiction
  intro bad
  have fixed (g : L ≃ₐ[K] L) : g (vand r * vand s) = vand r * vand s := by
    obtain ⟨p,hp⟩ := encoded T ir g
    obtain ⟨q,hq⟩ := encoded U js g
    have he : odd p = odd q := Classical.byContradiction fun hn =>
      bad ⟨p,q,⟨g,hp,hq⟩,hn⟩
    rw [map_mul, sign_vand g p hp, sign_vand g q hq, he]
    cases odd q <;> simp
  have mem : vand r * vand s ∈
      IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) :=
    (IntermediateField.mem_fixedField_iff _ _).mpr (fun g _ => fixed g)
  rw [IsGalois.fixedField_top] at mem
  obtain ⟨w,hw⟩ := IntermediateField.mem_bot.mp mem
  exact nb w hw

public theorem of_nonsquare [IsGalois K L] [FiniteDimensional K L]
    (T : RootTriple a b c r) (U : RootTriple d e f s)
    (hT : Irreducible (cubicP a b c)) (hU : Irreducible (cubicP d e f))
    (ns : ∀ w : K, w^2 ≠ disc3 a b c * disc3 d e f) :
    realizes K r s Move.turn Move.stay ∧ realizes K r s Move.stay Move.turn := by
  have nb (w : K) : algebraMap K L w ≠ vand r * vand s := by
    intro ew
    apply ns w
    apply (algebraMap K L).injective
    rw [map_pow, ew, mul_pow, vand_sq T, vand_sq U, map_mul]
  have nz : vand r * vand s ≠ 0 := by
    intro ez
    apply nb 0
    rw [map_zero, ez]
  have ir := distinct_of_vand (r := r) (fun he => nz (by rw [he, zero_mul]))
  have js := distinct_of_vand (r := s) (fun he => nz (by rw [he, mul_zero]))
  have right := reaches U T js ir hU
  have flip : realizes K s r = fun p q => realizes K r s q p := by
    funext p q
    apply propext
    constructor
    · rintro ⟨g,x,y⟩
      exact ⟨g,y,x⟩
    · rintro ⟨g,x,y⟩
      exact ⟨g,y,x⟩
  rw [flip] at right
  exact BHP3CRT.Rotations.independent (closed_pair (K := K) r s)
    (reaches T U ir js hT) right (opposite T U ir js nb)

variable [CharZero K] {z : K}

public theorem disc_pair_nonsquare (σ : K ≃+* K) (h : phi z = 0) (hz : σ z = z^2)
    (span : FourTerm (Rat.castHom K) z) (w : K) :
    w^2 ≠ genericDisc z * genericDisc (z^2) := by
  intro he
  have h0 : z ≠ 0 := by intro e0; simp [phi, e0] at h
  have hn : z^3 * (z^2)^3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 h0) (pow_ne_zero 3 (pow_ne_zero 2 h0))
  apply norm_nonsquare (Rat.castHom K) σ h hz (fun q => map_ratCast σ q) span
    (16*w/(z^3*(z^2)^3))
  rw [div_pow]
  apply (div_eq_iff (pow_ne_zero 2 hn)).mpr
  calc
    _ = 16^2 * (genericDisc z * genericDisc (z^2)) := by rw [mul_pow, he]
    _ = 16 * genericDisc z * (16 * genericDisc (z^2)) := by ring
    _ = _ := (disc_product h).trans (mul_comm _ _)

public theorem paired_rotations (closed : IsIntegrallyClosed ℤ)
    [IsScalarTower ℤ ℚ K] [IsGalois K L] [FiniteDimensional K L]
    (σ : K ≃+* K) (h : phi z = 0) (hz : σ z = z^2)
    (span : FourTerm (Rat.castHom K) z) (T : tripleAt z r) (U : tripleAt (z^2) s) :
    realizes K r s Move.turn Move.stay ∧ realizes K r s Move.stay Move.turn := by
  obtain ⟨hT,hU⟩ := pair_irreducible closed σ h hz span
  unfold tripleAt at T U
  unfold genericPolynomial at hT hU
  exact of_nonsquare T U hT hU (disc_pair_nonsquare σ h hz span)

end BHP3CRT.Cubic
