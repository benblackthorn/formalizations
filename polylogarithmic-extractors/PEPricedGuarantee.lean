module

public import PEMultiShiftLineProgram

public section
noncomputable section

/-! # The matched quadratic in the finite choice of field -/

section

open Classical Finset

namespace PolylogExtractors.Matched
open Tower
variable {X : Type} {N r m a l : X → ℕ} {F : X → ℕ → ℕ} {p : X → MultiShift.Plan}

theorem dot (H : MultiShift.Inputs N F p) (hr : Small N F r)
    {x y : (z : X) → Word (r z * (p z).L)}
    (hx : Program N F (fun z => number (x z)))
    (hy : Program N F (fun z => number (y z))) :
    Program N F (fun z => encoded (pair (p z).encode (x z) (y z))) := by
  have hx' := MultiShift.unpack_program (j:=fun z : Steps r => (p z.1).J)
    (r:=fun z => r z.1) (w:=fun z => x z.1) (i:=fun z => z.2)
    (H.Jq.ix r) (hx.ix r) hr.index
  have hy' := MultiShift.unpack_program (j:=fun z : Steps r => (p z.1).J)
    (r:=fun z => r z.1) (w:=fun z => y z.1) (i:=fun z => z.2)
    (H.Jq.ix r) (hy.ix r) hr.index
  apply Program.sumK (j:=fun z => (p z).J) (u:=fun z i =>
    view (p z).encode (r z) (x z) i * view (p z).encode (r z) (y z) i) H.L hr
  exact Program.mulK (j:=fun z : Steps r => (p z.1).J) (H.Jq.ix r) hx' hy'

theorem base_program (H : MultiShift.Inputs N F p) (hr : Small N F r)
    {x : (z : X) → Word (m z)} (hx : Program N F (fun z => number (x z))) :
    Program N F (fun z => encoded (base (p z) (r z) (x z))) :=
  dot H hr (hx.extract (hr.mul H.L) (.const 0))
    (hx.extract (hr.mul H.L) (hr.mul H.L))

end PolylogExtractors.Matched

end

/-! ## Reading the two fields of a suffix word -/

section

open Classical Finset

namespace PolylogExtractors.Matched
open Tower
variable {X : Type} {N r m a l : X → ℕ} {F : X → ℕ → ℕ} {p : X → MultiShift.Plan}

theorem same_layout (a b : ℕ) (x : Word (a+b)) :
    (Fin.appendEquiv a b).symm x = (window a 0 x, window b a x) := by
  apply (Fin.appendEquiv a b).injective
  rw [Equiv.apply_symm_apply]
  exact (uncut (l:=a) (m:=b) rfl x).symm

theorem split_code (u : MultiShift.Plan) (x : Word u.d) :
    parse u x = (window u.b 0 x,window u.addr u.b x) :=
  same_layout u.b u.addr x

end PolylogExtractors.Matched

end

/-! ## Evaluate one suffix, without iterating the suffix space -/

section

open Classical Finset

namespace PolylogExtractors.Matched
open Tower
variable {X : Type} {N r m a l : X → ℕ} {F : X → ℕ → ℕ} {p : X → MultiShift.Plan}

theorem glue_program {x : (z : X) → Word (a z)} {y : (z : X) → Word (l z)}
    (ha : Small N F a) (hx : Program N F (fun z => number (x z)))
    (hy : Program N F (fun z => number (y z))) (e : ∀ z, a z+l z=m z) :
    Program N F (fun z => number (glue (e z) (x z) (y z))) :=
  (hx.concat hy ha).relabel e

theorem push_program (H : MultiShift.Inputs N F p) (hr : Small N F r)
    (hm : Small N F m)
    {x : (z : X) → Word (p z).d} {y : (z : X) → Word (m z)}
    (hx : Program N F (fun z => number (x z))) (hy : Program N F (fun z => number (y z)))
    (e : ∀ z, (p z).addr + m z=l z) :
    Program N F (fun z =>
      number (glue (e z) (push (p z) (r z) (x z,y z)).1.1
        (push (p z) (r z) (x z,y z)).1.2)) := by
  let t (z : X) := base (p z) (r z) (y z)
  have hv := Program.binarySum H.d hx (H.P (T:=t) (base_program H hr hy))
  have hi := hv.extract H.b (.const 0)
  have ha := hv.extract H.addr H.b
  simp only [push,split_code]
  exact glue_program H.addr ha (Program.binarySum hm hy (H.W hm ha hi)) e

end PolylogExtractors.Matched

end

/-! ## The two-source classes obey the moment comparison -/

section

open Classical Finset

namespace PolylogExtractors.JointCells.Sheet
open Matched Fresh
variable {p : CellCase} {m : Mode} {A : Obs p}

variable (h : Permit p .pair)
  (X : Word p.k₁ ↪ Word p.n) (Y : Word p.k₂ ↪ Word p.n)

theorem pair_profiles (ha : Observed A p.ρ) :
    Profiles (pair h X Y) A := by
  intro i
  have eq : cell (pair h X Y) A i = fun (_ : T p .pair) z =>
      classOfPair X Y A i ((loom h).symm z).1 ((loom h).symm z).2 :=
    funext fun t => funext fun z => propext (pair_class h X Y A i t z)
  rw [eq]
  simp only [loom_symm]
  exact Matched.pair_law (q:=blocks p .pair) (p:=plan p .pair) (m:=bulk p .pair)
    (n:=p.n) (r:=left p .pair) (ρ:=p.ρ) (u:=p.u) (P:=classOfPair X Y A i)
    h.input_eq (weave_ok p) h.valid h.short h.fits h.many
    (paid_pair h) (class_cuts X Y ha i) (Permit.see p .pair)

end PolylogExtractors.JointCells.Sheet

end

/-! ## Disclosed translates and their class tests -/

section

open Classical Finset

namespace PolylogExtractors.JointCells.Sheet
open Matched Fresh
variable {p : CellCase} {m : Mode} {A : Obs p}

variable (h : Permit p .sum)
  (X : Word p.k₁ ↪ Word p.n) (Y : Word p.k₂ ↪ Word p.n)

/-- Split the n-bit sum into its header and remaining bits. -/
@[expose] def strip (h : Permit p .sum) : Word p.n ≃ U p .sum :=
  layout (show (plan p .sum).d + bulk p .sum = p.n from h.input_eq)

/-- Encode the sum of the two support values in permutation coordinates. -/
@[expose] def plus : Draw p .sum := fun w => strip h (X w.1 + Y w.2)

theorem plus_good : Good (plus h X Y) := by
  intro a b e
  have hy : a.2 = b.2 := congrArg Prod.fst e
  have hx : X a.1 + Y a.2 = X b.1 + Y b.2 :=
    (strip h).injective (congrArg Prod.snd e)
  rw [hy] at hx
  exact Prod.ext (X.injective (add_right_cancel hx)) hy

theorem plus_class (A : Obs p) (i : Word p.u) (t : T p .sum) (z : U p .sum) :
    cell (plus h X Y) A i t z ↔
      classOfPair X Y A i ((strip h).symm z + Y t) (Y t) := by
  constructor
  · rintro ⟨⟨a,b⟩,e,rfl⟩
    have he : b = t := congrArg Prod.fst e
    subst t
    unfold plus
    rw [Equiv.symm_apply_apply,Matched.cancel]
    exact ⟨a,b,rfl,rfl,congrArg Prod.snd e⟩
  rintro ⟨a,b,hx,hy,hi⟩
  have e := Y.injective hy
  refine ⟨(a,b),Prod.ext e hi,?_⟩
  change strip h (X a+Y b) = z
  rw [hx,hy,Matched.cancel,Equiv.apply_symm_apply]

theorem plus_profiles (ha : Observed A p.ρ) :
    Profiles (plus h X Y) A := by
  intro i
  have eq : cell (plus h X Y) A i = fun (t : T p .sum) z =>
      classOfPair X Y A i ((strip h).symm z + Y t) (Y t) :=
    funext fun t => funext fun z => propext (plus_class h X Y A i t z)
  rw [eq]
  exact Matched.sum_law (q:=blocks p .sum) (p:=plan p .sum) (m:=bulk p .sum)
    (n:=p.n) (l:=p.k₂) (ρ:=p.ρ) (u:=p.u) (P:=classOfPair X Y A i)
    h.input_eq Y h.valid h.short h.fits h.many (whole_sum p).1
    (paid_sum h) (class_cuts X Y ha i) (Permit.see p .sum)

end PolylogExtractors.JointCells.Sheet

end

/-! ## Reduction to a flat pair in the presence of a disclosure -/

section

open Classical Finset

namespace PolylogExtractors.Highest
variable {n k l m u ρ : ℕ}

theorem support {R : Type} [Fintype R] {p q : Word n → ℝ}
    (hp : Source p k) (hq : Source q l) (a : k ≤ n) (b : l ≤ n)
    (K : Word n → Word n → R) (F : Word n → Word n → Word m) :
    ∃ (X : Word k ↪ Word n) (Y : Word l ↪ Word n),
      distance p q (fun _ _ => 1) K F ≤
        distance (fair k) (fair l) (fun _ _ => 1)
          (fun x y => K (X x) (Y y)) (fun x y => F (X x) (Y y)) := by
  obtain ⟨T,hT,he⟩ := TV.optimal p q (fun _ _ => 1) K F
  let V x y := T (K x y) (F x y) - avg (T (K x y))
  obtain ⟨X,Y,hX,hY,h⟩ := Supports.select2 p q hp hq
    (by rw [TV.card];exact Nat.pow_le_pow_right (by decide) a)
    (by rw [TV.card];exact Nat.pow_le_pow_right (by decide) b) V
  refine ⟨⟨X,hX⟩,⟨Y,hY⟩,?_⟩
  rw [← he]
  refine le_trans ?_ (TV.bounded hT)
  simp only [TV.score,mul_one,mul_assoc,← mul_sum,Bit.fair_avg]
  simp only [V,mul_assoc,← mul_sum] at h
  exact h

theorem coarsen {X Y R S : Type} [Fintype X] [Fintype Y] [Fintype R] [Fintype S]
    (p : X → ℝ) (q : Y → ℝ) (K : X → Y → S) (F : X → Y → Word m) (f : S → R) :
    distance p q (fun _ _ => 1) (fun x y => f (K x y)) F ≤
      distance p q (fun _ _ => 1) K F := by
  obtain ⟨T,hT,he⟩ := TV.optimal p q (fun _ _ => 1) (fun x y => f (K x y)) F
  rw [← he]
  exact TV.bounded (T := fun r => T (f r)) (fun r => hT (f r))

end PolylogExtractors.Highest

end

/-! ## The flat-input bound and its extension to sums with the second input disclosed -/

section

open Classical Finset

namespace PolylogExtractors.JointCells.Sheet
open Matched Fresh
variable {p : CellCase} {m : Mode} {A : Obs p}

/-- Apply the matched permutation and discard its suffix in either input layout. -/
@[expose] def formula : (m : Mode) → Permit p m → Output p m
  | .pair, h => fun z => out h (loom h z)
  | .sum, h => fun z => out h (strip h z.1)

theorem Good.price {d : Draw p m} (hd : Good d) (h : Permit p m) (hp : Profiles d A)
    (b : Bool) (hh : b = true → min (volume p m) (128*2^p.r) ≤ p.H) :
    distance (fair p.k₁) (fair p.k₂) (fun _ _ => 1)
      (fun x y => (p.tag m y,A x y)) (fun x y => out h (d (x,y))) ≤
        JointCells.Profile p m + JointCells.fee b p.H (load p) :=
  (hd.distance_le A h).trans ((hd.bounded h hp).curve h.four h.dvd b hh)

open Highest

theorem sum_price (h : Permit p .sum) (b : Bool)
    (hh : b = true → min (volume p .sum) (128*2^p.r) ≤ p.H)
    {μ ν : Word p.n → ℝ} {G : Word p.n → Word p.n → Word p.u}
    (hp : Source μ p.k₁) (hq : Source ν p.k₂) (hg : Observed G p.ρ) :
    distance μ ν (fun _ _ => 1) (fun x y => (y,G x y))
      (fun x y => formula .sum h (read .sum x y)) ≤
        JointCells.Profile p .sum + JointCells.fee b p.H (load p) := by
  obtain ⟨X,Y,e⟩ := support hp hq h.one h.two (fun x y => (y,G x y))
    (fun x y => formula .sum h (read .sum x y))
  have hd := (plus_good h X Y).price h
    (plus_profiles h X Y (Highest.retained hg X Y)) b hh
  refine e.trans (le_trans ?_ hd)
  exact coarsen _ _ (fun x y => (p.tag .sum y,G (X x) (Y y))) _ (fun z => (Y z.1,z.2))

end PolylogExtractors.JointCells.Sheet

end

/-! ## The program for the retained coordinates -/

section

open Classical Finset

namespace PolylogExtractors.JointCells.File
open Tower
variable {X : Type} {N : X → ℕ} {F : X → ℕ → ℕ} {p : X → CellCase} {m : Mode}

open Matched Sheet
variable (f : File N F p)
include f

theorem send (h : ∀ i, Permit (p i) m) {u : (i : X) → U (p i) m}
    (l : Program N F (fun i => number (u i).1))
    (r : Program N F (fun i => number (u i).2)) :
    Program N F (fun i => number (out (h i) (u i))) :=
  push_program (f.inputs h) (f.block_size h) (f.bulk_size h)
    l r (fun i => (h i).output_eq)

theorem weave_word (h : ∀ i, Permit (p i) .pair)
    {x : (i : X) → Word (left (p i) .pair)} {y : (i : X) → Word (p i).n}
    (l : Program N F (fun i => number (x i)))
    (r : Program N F (fun i => number (y i))) :
    Program N F (fun i => number (weave (weave_ok (p i)) (x i) (y i))) := by
  have b := (f.block_size h).mul (f.inputs h).L
  have a := (f.left_size h).sub b
  have c := f.n.sub b
  exact glue_program (b.add b) (glue_program b
    (l.extract b (.const 0)) (r.extract b (.const 0)) (fun _ => rfl))
    (glue_program a (l.extract a b) (r.extract c b) (fun _ => rfl))
    (fun i => (weave_ok (p i)).fit)

end PolylogExtractors.JointCells.File

end

/-! ## Evaluation on the input registers -/

section

open Classical Finset

namespace PolylogExtractors.JointCells.File
open Tower
variable {X : Type} {N : X → ℕ} {F : X → ℕ → ℕ} {p : X → CellCase} {m : Mode}

open Matched Sheet
variable (f : File N F p)
include f

theorem evaluate (h : ∀ i, Permit (p i) m)
    {x y : (i : X) → Word (p i).n}
    (l : Program N F (fun i => number (x i)))
    (r : Program N F (fun i => number (y i))) :
    Program N F (fun i => number (formula m (h i) (x i,y i))) := by
  cases m
  · have hu := l.extract (f.inputs h).d (.const 0)
    have hv := f.weave_word (x := fun i =>
        window (left (p i) .pair) (plan (p i) .pair).d (x i)) (y:=y) h
      (l.extract (f.left_size h) (f.inputs h).d) r
    refine (f.send h (u := fun i => loom (h i) (x i,y i)) ?_ ?_)
    · simp only [loom_apply]
      exact hu
    simp only [loom_apply]
    exact hv
  exact f.send h (u := fun i => strip (h i) (x i))
    (l.extract (f.inputs h).d (.const 0)) (l.extract (f.left_size h) (f.inputs h).d)

end PolylogExtractors.JointCells.File

end

/-! ## Finite profiles at both accuracies for the same deterministic function -/

section

open Classical Finset

namespace PolylogExtractors.JointCells.Sheet
open Matched Fresh
variable {p : CellCase} {m : Mode} {A : Obs p}

open Highest

theorem estimate (h : Permit p m) (b : Bool)
    (hh : b = true → min (volume p m) (128*2^p.r) ≤ p.H) :
    secure p.toContext m (JointCells.Profile p m + JointCells.fee b p.H (load p))
      (formula m h) := by
  intro μ ν G hp hq hg
  cases m
  · obtain ⟨X,Y,e⟩ := support hp hq h.one h.two G (fun x y => formula .pair h (read .pair x y))
    have hd := (pair_good h X Y).price h
      (pair_profiles h X Y (Highest.retained hg X Y)) b hh
    refine e.trans (le_trans ?_ hd)
    exact coarsen _ _ (fun x y => (p.tag .pair y,G (X x) (Y y))) _ Prod.snd
  refine ⟨sum_price h b hh hp hq hg,?_⟩
  intro e
  have hg' : Observed (fun x y => G y x) p.ρ := fun i => (hg i).flip
  have hv := sum_price h b hh (e.symm ▸ hq) (e ▸ hp) hg'
  rw [TV.flip]
  exact le_trans (le_of_eq (congrArg (distance ν μ (fun _ _ => 1)
    (fun y x => (x,G x y))) (funext fun y => funext fun x =>
      congrArg (formula .sum h) (show read .sum x y = read .sum y x
        from Prod.ext (add_comm _ _) rfl)))) hv

end PolylogExtractors.JointCells.Sheet

end
