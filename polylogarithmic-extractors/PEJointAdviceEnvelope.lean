module

public import PEJointAdviceGeneral

public section
noncomputable section

/-! # A single radius for all dimensions and both reads -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h r l p J q : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Balance

theorem gap_cost {s : Finset (Word (width r l))} (g : Gap r l J s)
    (x : Word l) (hx : cost J s (Flat.transpose (original r l) x) ≤ J) : x = 0 := by
  obtain ⟨f,hf,he⟩ := uses hx le_rfl g.1
  exact g.2 f hf x he

theorem radius_eq (a : AdviceRequest) (c : ℕ) : c*w a = radius a c*H a := by
  rw [factor_w,radius,mul_assoc]

theorem suitable (c₀ : ℕ) : ∃ c : ℕ, c₀ ≤ c ∧ 1 ≤ c ∧
    ∀ (i : Cases) (s : Supply),
    (reader i s).shortLaw (radius i.val c) (H i.val) ∧
    ∀ (r : ℕ) (S : Finset (Word (width r (len i.val)))),
      Gap r (len i.val) (entries i.val c) S →
      (reader i s).longLaw (original r (len i.val)) S
        (entries i.val c) (radius i.val c) (H i.val) := by
  obtain ⟨b₀,_,short⟩ := Avoid.avoid
  obtain ⟨c,hc,hp,long⟩ := Avoid.long (max c₀ b₀)
  refine ⟨c,(le_max_left _ _).trans hc,hp,?_⟩
  intro i s
  let a := i.val
  have hm := (height a).trans (middle a)
  constructor
  · intro n Z B C g hg hC ht
    have hq : b₀*w a ≤ radius a c*H a :=
      (Nat.mul_le_mul_right _ ((le_max_right _ _).trans hc)).trans_eq (radius_eq a c)
    have hd : 8*(10*D a) ≤ w a := by rw [← mul_assoc];exact (read_width a).1
    exact_mod_cast density_bound (k := 1)
      (by
        rw [one_mul]
        exact short (Z := Flat.transpose Z) (R := (reader i s).short)
          hg (large a) hm hq hd (short_strong i s) hC ht)
  intro r S hg B hB
  have h₁ : c*len a = c*len₀ a * H a := by rw [factor_l,mul_assoc]
  have h₂ : 8*(10*w a) ≤ len a := by rw [← mul_assoc]; exact fits a
  have h₃ : 4 ∣ w a := by
    rw [w,D]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide) _) _
  exact_mod_cast density_bound (k := 2)
    (long (Z := Flat.transpose (original r (len a))) (R := (reader i s).draw)
      (triangle _ S) (large a) (hm.trans (wide a)) h₁ (radius_eq a c) h₂
      ((large a).trans hm) h₃ (fits a) (long_strong i s) hB (gap_cost hg))

end Balance

end PolylogExtractors.Comparison

end

/-! ## Reading a tuple and the advice for each position -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h r l p J q : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Balance
open Compression
variable (a : AdviceRequest)

@[expose] def port (j : Marks r) : Word (width r l) →ₗ[𝔽] Word l where
  toFun := Replace.block j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[expose] def lead (j : Marks r) :=
  (Six.cut (len a) (v a) 0).comp (port j)

theorem cost_zero (S : Finset (Word (width r (len a)))) (hg : Gap r (len a) J S)
    (z : Word (v a)) (hz : cost J S (Flat.transpose (lead a (none : Marks r)) z) ≤ J) :
    z = 0 := by
  rw [lead,transpose_comp,LinearMap.comp_apply] at hz
  apply cut_onto (fits_v a)
  rw [map_zero]
  exact gap_cost hg _ hz

variable (U : X → Y → Bundle r (len a))
variable (A : X → Marks r → Word a.p → Word a.p) (B : Y → Marks r → Word a.p → Word a.p)

abbrev words (x : X) (y : Y) := Replace.batch (U x y)

abbrev names (x : X) (y : Y) :=
  named (fun z : X × Y => U z.1 z.2) (fun z => A z.1) (fun z => B z.2) (x,y)

abbrev frame {d : ℕ} (K : Word (v a) → Word (a.p+a.p) → Word d) :=
  Start.stage K (words a U) (lead a) A B

theorem on_port (x : X) (y : Y) (j : Marks r) :
    port j (words a U x y) = U x y j :=
  Replace.block_batch (U x y) j

theorem on_tag {d : ℕ} (K : Word (v a) → Word (a.p+a.p) → Word d)
    (x : X) (y : Y) (j : Marks r) :
    Start.tag ((frame a U A B K).log.atPair x y) j = names a U A B x y j := by
  let t := window a.p 0 (window (v a) 0 (port j (words a U x y)))
  change Fin.append t (A x j t + B y j t) = _
  dsimp only [t]
  rw [on_port,trim_trim (size_v _)]
  rfl

end Balance

end PolylogExtractors.Comparison

end

/-! ## The computation on an admissible tuple -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h r l p J q : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Balance
open Compression
variable (a : AdviceRequest) (R : Reads (len a) (w a) (D a))
variable (U : X → Y → Bundle r (len a))
variable (A : X → Marks r → Word a.p → Word a.p) (B : Y → Marks r → Word a.p → Word a.p)

@[expose] def answer (z : Word (len a)) (α : Word (a.p+a.p)) :=
  R.output (emit a) (rounds a.T) z (key a (window (v a) 0 z) α)

theorem allowed (x : X) (y : Y) :
    Start.admissible ((frame a U A B (key a)).log.atPair x y) ↔
      ∀ j, names a U A B x y (some j) ≠ names a U A B x y none := by
  simp only [Start.admissible,on_tag]

theorem reply (x : X) (y : Y) (j : Marks r)
    (hx : Start.admissible ((frame a U A B (key a)).log.atPair x y)) :
    (frame a U A B (key a)).reply R port (emit a) (rounds a.T) x y j =
      answer a R (U x y j) (names a U A B x y j) := by
  let i := (frame a U A B (key a)).log.atPair x y
  change R.output _ _ (port j (words a U x y))
    (key a (window (v a) 0 (port j (words a U x y))) (Start.distinguish i j)) = _
  rw [Start.admitted hx, on_port]
  rw [on_tag]
  rfl

end Balance

end PolylogExtractors.Comparison

end

/-! ## One program evaluates a label at a supplied index -/

section

namespace PolylogExtractors.Six
open Tower Module LinearMap
local notation "𝔽" => ZMod 2

/-- Zero extension into the field, used for advice. -/
@[expose] def tag (j p : ℕ) : Word p →ₗ[𝔽] K j :=
  (bits j).symm.toLinearMap.comp (cut p (deg j) 0)

variable {X : Type} {N : X → ℕ} {F : X → ℕ → ℕ}
  {j r p l : X → ℕ} {i : X → Fin 6} {a x y : (z : X) → K (j z)}

theorem tag_program {b : (z : X) → Word (p z)}
    (h : Program N F (fun z => number (b z))) (u : Small N F (fun z => q (j z))) :
    Program N F (fun z => encoded (tag (j z) (p z) (b z))) :=
  Program.toField (j := j) (h.extract u.degree (.const 0))

end PolylogExtractors.Six

end

/-! ## A polynomial-time program for the one-graph map -/

section

namespace PolylogExtractors.Cubic

open Tower
open Arc (head headBits slate slate_apply tag)

/-- Read the binary coefficients in the smaller field and evaluate them at
the image of its generator. -/
private theorem embed_eq_point (j b : ℕ) (t : K j) :
    Vertex.embed j b t = point (bits j t) (alpha (j+b) ^ q b) := by
  conv => lhs; rw [Tower.expand t, map_sum]
  unfold point
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Bit.cases (bits j t i) with h | h
  · rw [h, zero_smul, zero_smul, map_zero]
  rw [h, one_smul, one_smul, map_pow, Vertex.generator]

section

variable {X : Type} {N : X → ℕ} {F : X → ℕ → ℕ} {j : X → ℕ}

private theorem q_add_small (hj : Small N F (fun x => q (j x))) (b : ℕ) :
    Small N F (fun x => q (j x + b)) :=
  (hj.mul (.const (q b))).agree fun _ => (pow_add 3 _ _).symm

private theorem embed_program (b : ℕ) (hj : Small N F (fun x => q (j x)))
    {t : (x : X) → K (j x)} (ht : Program N F (fun x => encoded (t x))) :
    Program N F (fun x => encoded (Vertex.embed (j x) b (t x))) := by
  have hb := q_add_small hj b
  have root := Program.rootPow hb (.const (q b))
  have h := Program.pointK hb hj.degree root (y := fun x => bits _ (t x)) ht
  exact h.agree fun _ => by rw [embed_eq_point]

variable {v : (x : X) → Word (headBits (j x))}

private theorem digit_program (hj : Small N F (fun x => q (j x)))
    (hv : Program N F (fun x => number (v x)))
    {i : X → Fin 7} (hi : Small N F (fun x => (i x).val)) :
    Program N F (fun x => encoded (Arc.digit (j x) (v x) (i x))) :=
  Program.toField (j := j) (hv.extract hj.degree (hi.mul hj.degree))

private theorem slate_program (hj : Small N F (fun x => q (j x)))
    (hv : Program N F (fun x => number (v x)))
    {a : (x : X) → K (j x)} (ha : Program N F (fun x => encoded (a x))) :
    Program N F (fun x => encoded (slate (a x) (Arc.digit (j x) (v x)))) := by
  have h₂ := q_add_small hj 2
  have seven : Small N F (fun _ => 7) := .const 7
  have coeff := digit_program (hj.ix (fun _ => 7)) (hv.ix _) (i := fun x => x.2) seven.index
  have term := Program.mulK (h₂.ix (fun _ => 7))
    (embed_program 2 (hj.ix _) coeff)
    (Program.rootPow (h₂.ix _) (seven.index.p.add (.const 1)))
  have low := Program.sumK h₂.degree seven
    (u := fun x i => Vertex.embed (j x) 2 (Arc.digit (j x) (v x) i) *
      alpha (j x + 2) ^ (i.val + 1)) term
  have c₅ := digit_program hj hv (i := fun _ => 5) (.const 5)
  have c₂ := digit_program hj hv (i := fun _ => 2) (.const 2)
  have c₈ := Program.addK hj.degree c₅ (Program.mulK hj ha c₂)
  have high := Program.mulK h₂ (embed_program 2 hj c₈) (Program.rootPow h₂ (.const 8))
  exact (Program.addK h₂.degree low high).agree fun _ => by rw [slate_apply]

private theorem cut_apply {n : ℕ} (d : ℕ) (w : Word n) :
    Six.cut n d 0 w = window d 0 w := rfl

private theorem project_program {d : X → ℕ} {t : (x : X) → K (big (j x))}
    (hd : Small N F d) (ht : Program N F (fun x => encoded (t x))) :
    Program N F (fun x => number (project (j x) (d x) (t x))) := by
  have h := Program.extract (a := fun x => bits (big (j x)) (t x)) ht hd (.const 0)
  refine h.agree fun x => ?_
  rw [project, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, cut_apply]

private theorem fixed_program {l d : X → ℕ} {w : (x : X) → Word (l x)}
    {s : (x : X) → K (big (j x))}
    (hh : Small N F (fun x => headBits (j x))) (hb : Small N F (fun x => q (big (j x))))
    (hd : Small N F d) (hw : Program N F (fun x => number (w x)))
    (hs : Program N F (fun x => encoded (s x))) :
    Program N F (fun x => number (fixed (j x) (d x) (s x) (w x))) := by
  have block (i : ℕ) : Program N F (fun x => encoded (data (j x) (l x) i (w x))) :=
    Program.toField (j := fun x => big (j x))
      (hw.extract hb.degree (hh.add ((Small.const i).mul hb.degree)))
  have g : Program N F (fun x => encoded (graph (j x) (l x) (s x) (w x))) :=
    Program.addK hb.degree (block 0) (Program.mulK hb hs (block 1))
  exact project_program (j := j) hd
    (Program.mulK hb (block 2) (Program.powK hb g (.const 3)))

end

/-- Only the extracted widths and offsets need polynomial bounds. The two
input programs already supply the encoded words, including any unused suffix. -/
theorem eval_program {X : Type} {N : X → ℕ} {F : X → ℕ → ℕ} {j p d l : X → ℕ}
    {w : (x : X) → Word (l x)} {z : (x : X) → Word (p x)}
    (hj : Small N F (fun x => q (j x))) (hd : Small N F d)
    (hw : Program N F (fun x => number (w x))) (hz : Program N F (fun x => number (z x))) :
    Program N F (fun x => number (Cubic.eval (j x) (d x) (w x) (z x))) := by
  have hh : Small N F (fun x => headBits (j x)) := (Small.const 7).mul hj.degree
  have hb : Small N F (fun x => q (big (j x))) := q_add_small (q_add_small hj 2) 6
  have ha : Program N F (fun x => encoded (tag (j x) (z x))) := Six.tag_program hz hj
  have hv : Program N F (fun x => number (head (j x) (l x) (w x))) :=
    hw.extract hh (.const 0)
  exact fixed_program (s := fun x => slope (j x) (z x) (head (j x) (l x) (w x))) hh hb hd hw
    (embed_program 6 (q_add_small hj 2) (slate_program hj hv ha))

end PolylogExtractors.Cubic

end

/-! ## Evaluating the weighted comparison algorithm -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h r l p J q : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Balance
variable {N : X → ℕ} {F : X → ℕ → ℕ} {i : X → Cases}

theorem Input.initial (u : Input N F i)
    {z : (x : X) → Word (len (i x).val)} {α : (x : X) → Word ((i x).val.p+(i x).val.p)}
    (hz : Program N F (fun x => number (z x))) (hα : Program N F (fun x => number (α x))) :
    Program N F (fun x => number
      (key (i x).val (window (v (i x).val) 0 (z x)) (α x))) :=
  Cubic.eval_program (j := fun x => index (i x).val)
    (((Small.const 8).mul (u.size.add (.const 1))).qLevel) u.size
    (hz.extract u.prefixSize (.const 0)) hα

theorem machine (s : Supply) :
    Program (fun z : (i : Cases) × Word (len i.val) × Word (i.val.p+i.val.p) =>
        z.1.val.T + z.1.val.p)
      (fun z => registers (z.1.val.args ++ [number z.2.1, number z.2.2]))
      (fun z => number (answer z.1.val (reader z.1 s) z.2.1 z.2.2)) := by
  let X := (i : Cases) × Word (len i.val) × Word (i.val.p+i.val.p)
  let N := fun z : X => z.1.val.T + z.1.val.p
  let F := fun z : X => registers (z.1.val.args ++ [number z.2.1, number z.2.2])
  have h := Input.load (fun z : X => z.1) F (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have x : Program N F (fun i => number i.2.1) :=
    Program.reg 4 (fun _ => rfl) (h.length.b.word fun i => i.2.1)
  have z : Program N F (fun i => number i.2.2) :=
    Program.reg 5 (fun _ => rfl) ((h.half.add h.half).b.word fun i => i.2.2)
  have u := h.initial (z := fun i => i.2.1) (α := fun i => i.2.2) x z
  have hu := h.run s (z := fun i => i.2.1) x u
  exact (h.draw s hu x).extract h.out (.const 0)

end Balance

end PolylogExtractors.Comparison

end

/-! ## Common upper bounds for both lengths and the number of terms -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h r l p J q : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Balance

variable (a : AdviceRequest)

theorem first_budget : bits a ≤ len a := by
  have h₁ := size_d a
  have h₂ : D a ≤ b a * D a := Nat.le_mul_of_pos_left _ (size_b a)
  rw [bits,mul_comm 100 a.T,mul_assoc,len,mul_comm (2^32) a.T,mul_assoc,
    mul_assoc a.T,mul_assoc a.T,mul_assoc (2^32)]
  apply Nat.mul_le_mul_left
  rw [v,w,add_mul,mul_assoc 16]
  omega

theorem count_pos (c : ℕ) : c ≤ entries a c := by
  have h : 0 < len₀ a :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) a.hT) (size_b a)) (by decide)
  exact (Nat.le_mul_of_pos_right c h).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))

@[expose] def price (c : ℕ) := 4*c*2^192*2000

theorem envelope {c : ℕ} (hc : 1 ≤ c) :
    let cost := price c*a.T*(a.T.sqrt+1)
    a.p ≤ len a ∧ len a ≤ cost*a.p ∧ 100*a.T*a.p ≤ bits a ∧ bits a ≤ cost*a.p ∧
    1 ≤ entries a c ∧ entries a c ≤ cost := by
  have e : entries a c * 2000 ≤ price c*a.T*(a.T.sqrt+1) := by
    have eq : entries a c * 2000 = price c*a.T*b a := by
      unfold price entries len₀
      ring
    rw [eq]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.sqrt_le_sqrt (Nat.sub_le a.T 1)) _)
  have u : len a ≤ price c*a.T*(a.T.sqrt+1)*a.p := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ e)
    rw [factor_l,H,mul_assoc (entries a c)]
    exact Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ hc).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)))
  exact ⟨(size_v a).trans (fits_v a),u,base_bits a,(first_budget a).trans u,
    hc.trans (count_pos a _),(Nat.le_mul_of_pos_right _ (by decide : 0 < 2000)).trans e⟩

end Balance

end PolylogExtractors.Comparison

end
