module

public import PEMultiShiftScaleProgram

public section
noncomputable section

/-! # Programs for the cumulative starting positions and the padded length -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

variable {X : Type} {N : X → ℕ} {F : X → ℕ → ℕ} {p : X → Plan} {j m : X → ℕ}

namespace Inputs

variable (H : Inputs N F p)
include H

theorem aStart (hj : Small N F j) (ht : ∀ x, j x ≤ (p x).t) :
    Small N F (fun x => (p x).aStart (j x)) := by
  have B : Bounded N (fun x => (p x).aStart (j x)) :=
    ((Small.const 8192).mul H.M).b.of_le fun x =>
      ((p x).a_mono (ht x)).trans (H.valid x).addr_le
  have t := (H.ix j).aSize hj.index (fun z => z.2.isLt.trans_le (ht z.1))
  exact ⟨(H.v.p.add H.v.p).add (Program.finSum hj
    (q := fun x i => (p x).aSize i.val) t.p), B⟩

theorem addr : Small N F (fun x => (p x).addr) := H.aStart H.t (fun _ => le_rfl)

theorem d : Small N F (fun x => (p x).d) := H.b.add H.addr

theorem zStart (hj : Small N F j) (ht : ∀ x, j x ≤ (p x).t) :
    Small N F (fun x => (p x).zStart (j x)) := by
  have B : Bounded N (fun x => (p x).zStart (j x)) :=
    ((Small.const 65536).mul H.M).b.of_le fun x =>
      ((p x).z_mono (ht x)).trans (H.valid x).z_le
  have t := (H.ix j).eSize hj.index (fun z => z.2.isLt.trans_le (ht z.1))
  exact ⟨H.d.p.add (Program.finSum hj (q := fun x i => (p x).eSize i.val) t.p), B⟩

theorem Jq : Small N F (fun x => q (p x).J) :=
  (H.zStart H.t fun _ => le_rfl).qLevel

theorem L : Small N F (fun x => (p x).L) := H.Jq.degree

theorem chunks (hm : Small N F m) : Small N F (fun x => (p x).chunks (m x)) :=
  ((hm.add H.L).sub (.const 1)).div H.L

theorem padded (hm : Small N F m) : Small N F (fun x => (p x).padded (m x)) :=
  (H.chunks hm).mul H.L

end Inputs

end PolylogExtractors.MultiShift

end

/-! ## Computing the line parameters from short registers -/

section

open Classical Finset

namespace PolylogExtractors.JointCells.File
open Tower
variable {X : Type} {N : X → ℕ} {F : X → ℕ → ℕ} {p : X → CellCase} {m : Mode}

theorem layers_eq (p : CellCase) (m : Mode) :
    layers p m = max 1 (min (Nat.clog 2 p.H) (suffix p m)) := by
  unfold layers
  rw [(Nat.clog_monotone _).map_max,(Nat.clog_monotone _).map_min,
    volume,Nat.clog_pow _ _ (by decide),Nat.clog_eq_one (by decide) (by decide)]
  rfl

variable (f : File N F p)
include f

theorem suffix_cost (m : Mode) : Small N F (fun i => suffix (p i) m) := by
  cases m
  · exact (((f.n.add f.n).sub (f.x.add f.y)).add f.u).add f.r
  exact ((f.n.sub f.x).add f.u).add f.r

theorem layers_cost (m : Mode) : Small N F (fun i => layers (p i) m) := by
  let b := f.H.clog (by decide : 1 < 2)
  have a := b.sub (b.sub (f.suffix_cost m))
  refine ((Small.const 1).add (a.sub (.const 1))).agree ?_
  intro i
  rw [layers_eq]
  omega

theorem inputs (h : ∀ i, Permit (p i) m) :
    MultiShift.Inputs N F (fun i => plan (p i) m) := by
  have hab := f.H.mul ((Small.const 1).add ((f.suffix_cost m).sub
    (f.H.log (by decide : 1 < 2))))
  exact ⟨f.n,hab,f.n.scale.add (hab.mul (f.layers_cost m)),
    f.suffix_cost m,f.layers_cost m,fun i => (h i).valid⟩

theorem left_size (h : ∀ i, Permit (p i) m) : Small N F (fun i => left (p i) m) :=
  f.n.sub (f.inputs h).d

theorem bulk_size (h : ∀ i, Permit (p i) m) : Small N F (fun i => bulk (p i) m) := by
  cases m
  · exact (f.left_size h).add f.n
  exact f.left_size h

theorem block_size (h : ∀ i, Permit (p i) m) : Small N F (fun i => blocks (p i) m) :=
  (f.left_size h).div ((f.inputs h).L.mul (.const _))

end PolylogExtractors.JointCells.File

end

/-! ## Inversion by a polynomial number of squarings -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

private theorem step {j : ℕ} (a : K j) (r : ℕ) :
    a^(2^r-1) * a^(2^r-1) * a = a^(2^(r+1)-1) := by
  rw [← pow_add, ← pow_succ, pow_succ 2]
  congr 1
  have : 0 < (2:ℕ)^r := by positivity
  omega

private theorem last {j : ℕ} (a : K j) :
    a^(2^(deg j-1)-1) * a^(2^(deg j-1)-1) = a⁻¹ := by
  have h : 2 ≤ deg j := by unfold deg; have := Tower.pos j; omega
  have hr := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ deg j-1)
  by_cases ha : a = 0
  · rw [ha, zero_pow (by omega : (2:ℕ)^(deg j-1)-1 ≠ 0), zero_mul, inv_zero]
  apply eq_inv_of_mul_eq_one_left
  rw [step, Nat.sub_add_cancel (by omega : 1 ≤ deg j)]
  simpa only [Tower.card] using FiniteField.pow_card_sub_one_eq_one a ha

variable {X : Type} {n j r : X → ℕ} {v : X → ℕ → ℕ} {a : (x : X) → K (j x)}

private theorem loop_power (h : Small n v (fun x => q (j x))) (hr : Small n v r)
    (ha : Program n v (fun x => encoded (a x))) :
    Program n v (fun x => encoded (a x ^ (2^(r x)-1))) := by
  let st := fun x i => encoded (a x ^ (2^i-1))
  have hs : Program.Space n r st := .width h.degree.b fun _ _ _ => repr_bound _
  refine Program.loop st hr.p hr.b ((Program.compact h).agree fun _ => by simp [st]) hs ?_
  let u (z : Steps r) := a z.1 ^ (2^z.2.val - 1)
  have p : Program (fun z : Steps r => n z.1) (Program.localFile v r st)
      (fun z => encoded (u z)) := Program.state hs
  have H := Program.mulK (j := fun z : Steps r => j z.1) (h.up r st) p p
  exact (Program.mulK (j := fun z : Steps r => j z.1) (h.up r st) H (ha.up r st)).agree
    fun z => congrArg encoded (step _ _)

/-- Field inversion includes the input zero, with no branch on that case.
The loop length is the field degree minus one. -/
theorem inverse_program (h : Small n v (fun x => q (j x)))
    (ha : Program n v (fun x => encoded (a x))) :
    Program n v (fun x => encoded (a x)⁻¹) := by
  have H := loop_power h (h.degree.sub (.const 1)) ha
  exact (Program.mulK h H H).agree fun x => congrArg encoded (last _)

end PolylogExtractors.MultiShift

end

/-! ## Uniform procedures for a shift and a quotient seed -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

variable {X : Type} {n j m : X → ℕ} {v : X → ℕ → ℕ}

theorem basis_number {d : ℕ} (i : Fin d) :
    number (Pi.single i 1 : Word d) = 2^i.val := by
  rw [number, sum_eq_single_of_mem i (mem_univ _)]
  · simp
    rfl
  intro k _ hk
  simp [Pi.single_eq_of_ne hk]

theorem shift_program (h : Small n v (fun x => q (j x))) (hm : Small n v m)
    {r : (x : X) → Word (deg (j x)+deg (j x))}
    (hr : Program n v (fun x => number (r x))) :
    Program n v (fun x => number (shift (j x) (m x) (r x))) := by
  have e : Program (fun z : Steps m => n z.1) (Program.indexed v m)
      (fun z => number (Pi.single z.2 1 : Word (m z.1))) :=
    hm.index.shift.agree fun _ => (basis_number _).symm
  have hc := Program.code (X := Steps m) (n := fun z => n z.1) (v := Program.indexed v m)
    (j := fun z => j z.1) (r := fun z => m z.1)
    (s := fun z => r z.1) (y := fun z => (Pi.single z.2 1 : Word (m z.1)))
    (h.ix m) (hm.ix m) (hr.ix m) e
  exact Program.bits hm (a := fun x => shift (j x) (m x) (r x)) hc

theorem quotient_program (h : Small n v (fun x => q (j x))) (hm : Small n v m)
    {r : (x : X) → Word (deg (j x)+deg (j x))}
    (hr : Program n v (fun x => number (r x))) :
    Program n v (fun x => number (quotient (j x) (m x) (r x))) := by
  let z := fun x => (bits (j x)).symm (window (deg (j x)) 0 (r x))
  let y := fun x => (bits (j x)).symm (window (deg (j x)) (deg (j x)) (r x))
  have hz : Program n v (fun x => encoded (z x)) :=
    Program.toField (j := j) (hr.extract h.degree (.const 0))
  have hy : Program n v (fun x => encoded (y x)) :=
    Program.toField (j := j) (hr.extract h.degree h.degree)
  have hq : Program n v (fun x => encoded (y x / z x)) :=
    (Program.mulK h hy (inverse_program h hz)).agree fun _ => by rw [div_eq_mul_inv]
  exact Program.extract (a := fun x => bits (j x) (y x / z x)) hq hm (.const 0)

end PolylogExtractors.MultiShift

end

/-! ## Register programs for the field coordinates and the prefix map -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

variable {X : Type} {N : X → ℕ} {F : X → ℕ → ℕ} {p : X → Plan} {j m : X → ℕ}

namespace Inputs

variable (H : Inputs N F p)
include H

variable {T : (x : X) → K (p x).J}

theorem prefix_step (hj : Small N F j) (ht : ∀ x, j x < (p x).t)
    (hT : Program N F (fun x => encoded (T x))) :
    Program N F (fun x => number (shift ((p x).sIndex (j x)) (p x).d
      ((p x).prefixKey (j x) ((p x).encode (T x))))) := by
  have z := Program.extract (a := fun x => (p x).encode (T x)) hT
    (H.eSize hj ht) (H.zStart hj fun x => (ht x).le)
  have hs := H.sq hj ht
  have hq := quotient_program (j := fun x => (p x).eIndex (j x))
    (r := fun x => window ((p x).eSize (j x)) ((p x).zStart (j x)) ((p x).encode (T x)))
    (H.eqWidth hj ht) (hs.degree.add hs.degree) z
  exact shift_program (j := fun x => (p x).sIndex (j x)) hs H.d hq

theorem P (hT : Program N F (fun x => encoded (T x))) :
    Program N F (fun x => number ((p x).P (T x))) := by
  let t := fun x => (p x).t
  have h := (H.ix t).prefix_step H.t.index (fun z => z.2.isLt)
    (T := fun z => T z.1) (hT.ix t)
  let u (x : X) (j : Fin (t x)) := shift ((p x).sIndex j.val) (p x).d
    ((p x).prefixKey j.val ((p x).encode (T x)))
  have hu := Program.sumWords H.d H.t (u := u) h
  have w := Program.extract (a := fun x => (p x).encode (T x)) hT H.d (.const 0)
  exact Program.binarySum H.d w hu

end Inputs

end PolylogExtractors.MultiShift

end

/-! ## Multiplying every padded block by the same field scalar -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

variable {X : Type} {N j r : X → ℕ} {F : X → ℕ → ℕ}

theorem unpack_program (h : Small N F (fun x => q (j x)))
    {w : (x : X) → Word (r x * deg (j x))} (hw : Program N F (fun x => number (w x)))
    {i : (x : X) → Fin (r x)} (hi : Small N F (fun x => (i x).val)) :
    Program N F (fun x => encoded ((bits (j x)).symm (Strip.unpack (w x) (i x)))) := by
  simp only [Strip.block]
  exact Program.toField (j := j) (hw.extract h.degree (h.degree.mul hi))

theorem blocks_program (h : Small N F (fun x => q (j x))) (hr : Small N F r)
    {w : (x : X) → Word (r x * deg (j x))} (hw : Program N F (fun x => number (w x)))
    {u : (x : X) → K (j x)} (hu : Program N F (fun x => encoded (u x))) :
    Program N F (fun x => number (Strip.pack (fun i : Fin (r x) =>
      bits (j x) (u x * (bits (j x)).symm (Strip.unpack (w x) i))))) := by
  have hbit := unpack_program (j := fun z : Steps r => j z.1)
    (r := fun z => r z.1) (w := fun z => w z.1) (i := fun z => z.2)
    (h.ix r) (hw.ix r) hr.index
  have hp := Program.mulK (j := fun z : Steps r => j z.1)
    (a := fun z => u z.1) (h.ix r) (hu.ix r) hbit
  exact Program.pack hr h.degree (x := fun x i =>
    bits (j x) (u x * (bits (j x)).symm (Strip.unpack (w x) i))) hp

end PolylogExtractors.MultiShift

end

/-! ## Uniform calculation of the two interpolation seeds and their shift -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

variable {X : Type} {N : X → ℕ} {F : X → ℕ → ℕ} {p : X → Plan} {j m : X → ℕ}

namespace Inputs

variable (H : Inputs N F p)
include H

variable {a : (x : X) → Word (p x).addr} {i : (x : X) → Word (p x).b}

theorem direction (hm : Small N F m) (ha : Program N F (fun x => number (a x))) :
    Program N F (fun x => number ((p x).direction (m x) (a x))) :=
  shift_program (j := fun x => (p x).vIndex) H.vq (H.padded hm)
    (ha.extract (H.v.add H.v) (.const 0))

theorem keys (hj : Small N F j) (ht : ∀ x, j x < (p x).t)
    {z : (x : X) → Word ((p x).aSize (j x))}
    (hi : Program N F (fun x => number (i x))) (hz : Program N F (fun x => number (z x))) :
    Program N F (fun x => number ((p x).keys (j x) (i x) (z x))) := by
  let S := fun x => (p x).sIndex (j x)
  have h := H.sq hj ht
  have r := h.degree.add h.degree
  exact Program.interpolate (j := S) (key := fun x => window (deg (S x)) 0 (i x))
    (z := z) h r ((H.arity_of hj ht).sub (.const 1)) r
    (hi.extract h.degree (.const 0)) hz

theorem alpha_step (hj : Small N F j) (ht : ∀ x, j x < (p x).t)
    (ha : Program N F (fun x => number (a x))) (hi : Program N F (fun x => number (i x))) :
    Program N F (fun x => number (shift ((p x).sIndex (j x)) (p x).L
      ((p x).keys (j x) (i x) (window ((p x).aSize (j x)) ((p x).aStart (j x)) (a x))))) := by
  have z := ha.extract (H.aSize hj ht) (H.aStart hj fun x => (ht x).le)
  have hs := H.keys hj ht (i := i) hi z
  exact shift_program (j := fun x => (p x).sIndex (j x)) (H.sq hj ht) H.L hs

end Inputs

end PolylogExtractors.MultiShift

end

/-! ## Summing scalar shifts at the suffix key -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

variable {X : Type} {N : X → ℕ} {F : X → ℕ → ℕ} {p : X → Plan} {j m : X → ℕ}

namespace Inputs

variable (H : Inputs N F p)
include H

theorem alpha {a : (x : X) → Word (p x).addr} {i : (x : X) → Word (p x).b}
    (ha : Program N F (fun x => number (a x))) (hi : Program N F (fun x => number (i x))) :
    Program N F (fun x => encoded ((p x).alpha (a x) (i x))) := by
  let t := fun x => (p x).t
  have h := (H.ix t).alpha_step H.t.index (fun z => z.2.isLt)
    (a := fun z => a z.1) (i := fun z => i z.1) (ha.ix t) (hi.ix t)
  let u (x : X) (j : Fin (t x)) := shift ((p x).sIndex j.val) (p x).L
    ((p x).keys j.val (i x) (window ((p x).aSize j.val) ((p x).aStart j.val) (a x)))
  have hu := Program.sumWords H.L H.t (u := u) h
  exact Program.toField (j := fun x => (p x).J) (w := fun x => ∑ j, u x j) hu

end Inputs

end PolylogExtractors.MultiShift

end

/-! ## Uniform register evaluation of the one-line shift -/

section

namespace PolylogExtractors.MultiShift
open Tower Finset

variable {X : Type} {N : X → ℕ} {F : X → ℕ → ℕ} {p : X → Plan} {j m : X → ℕ}

namespace Inputs

variable (H : Inputs N F p)
include H

theorem scaled (hm : Small N F m)
    {u : (x : X) → K (p x).J} (hu : Program N F (fun x => encoded (u x)))
    {w : (x : X) → Word ((p x).padded (m x))} (hw : Program N F (fun x => number (w x))) :
    Program N F (fun x => number ((p x).scaled (m x) (u x) (w x))) :=
  blocks_program (j := fun x => (p x).J) (w := w) (u := u) H.Jq (H.chunks hm) hw hu

theorem proj (hm : Small N F m)
    {u : (x : X) → K (p x).J} (hu : Program N F (fun x => encoded (u x)))
    {w : (x : X) → Word ((p x).padded (m x))} (hw : Program N F (fun x => number (w x))) :
    Program N F (fun x => number ((p x).proj (m x) (u x) (w x))) :=
  (H.scaled hm hu hw).extract hm (.const 0)

theorem W (hm : Small N F m)
    {a : (x : X) → Word (p x).addr} {i : (x : X) → Word (p x).b}
    (ha : Program N F (fun x => number (a x))) (hi : Program N F (fun x => number (i x))) :
    Program N F (fun x => number ((p x).W (m x) (a x) (i x))) :=
  H.proj hm (H.alpha ha hi) (H.direction hm ha)

end Inputs

end PolylogExtractors.MultiShift

end
