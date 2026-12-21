module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
public import PECount

public section
noncomputable section

/-! # Exponentiation, rounding scales and dyadic blocks -/

section

open Classical

namespace PolylogExtractors

variable {X Y Z : Type} {n f g h r : X → ℕ} {m : Y → ℕ}
  {v : X → ℕ → ℕ} {w : Y → ℕ → ℕ} {π : Y → X}

open Finset

theorem Program.exp (a : Program n v f) (b : Small n v g) :
    Program n v (fun x => f x ^ g x) := by
  let st := fun x i => f x ^ i
  have s : Program.Space n g st := by
    obtain ⟨c,hc⟩ := a.fits
    have e := ((Bounded.self n).add (.const 2)).pow c
    refine .width ((e.mul b.b).add (.const 1)) fun x i hi => ?_
    calc
      _ ≤ (2^((n x+2)^c))^i := Nat.pow_le_pow_left (hc x).le i
      _ < _ := by
        rw [← pow_mul]
        exact Nat.pow_lt_pow_right (by decide) (Nat.lt_add_one_of_le
          (Nat.mul_le_mul_left _ hi))
  refine .loop st b.p b.b ?_ s ?_
  · exact (Program.const 1).agree fun _ => (pow_zero _).symm
  · exact ((Program.state s).mul (a.up _ st)).agree fun z => (pow_succ _ _).symm

private theorem howMany {j m : ℕ} (h : j ≤ m) (P : ℕ → Prop) [DecidablePred P]
    (e : ∀ i, P i ↔ i < j) :
    (∑ i ∈ range m, if P i then (1:ℕ) else 0) = j := by
  have eq : (range m).filter P = range j := by
    ext i
    simp only [mem_filter, mem_range, e]
    omega
  rw [← sum_filter, eq, sum_const, card_range, smul_eq_mul, mul_one]

namespace Small

theorem clog_le {b : ℕ} (hb : 1 < b) (t : ℕ) : Nat.clog b t ≤ t :=
  (Nat.clog_le_iff_le_pow hb).2 (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left hb t))

theorem clog (a : Small n v f) {b : ℕ} (hb : 1 < b) :
    Small n v (fun x => Nat.clog b (f x)) := by
  refine ⟨?_,a.b.of_le fun _ => clog_le hb _⟩
  let q (x : X) (i : ℕ) := if b^i < f x then 1 else 0
  have p := Program.rangeSum (q := q) a
    (((Program.const b).exp a.index).chooseLT (a.p.ix _) (.const 1) (.const 0))
  exact p.agree fun x => howMany (clog_le hb _) _ fun i => (Nat.lt_clog_iff_pow_lt hb).symm

theorem log (a : Small n v f) {b : ℕ} (hb : 1 < b) :
    Small n v (fun x => Nat.log b (f x)) := by
  refine ⟨?_,a.b.of_le fun _ => Nat.log_le_self _ _⟩
  let q (x : X) (i : ℕ) := if b^(i+1) ≤ f x then 1 else 0
  have p := Program.rangeSum (q := q) a
    (((Program.const b).exp (a.index.add (.const 1))).chooseLE (a.p.ix _) (.const 1) (.const 0))
  refine p.agree fun x => howMany (Nat.log_le_self b (f x)) _ fun i => ?_
  by_cases hz : f x = 0
  · have ht : 0 < b^(i+1) := by positivity
    simp only [hz, Nat.log_zero_right]
    omega
  exact ⟨fun h => Nat.le_log_of_pow_le hb h,fun h => Nat.pow_le_of_le_log hz h⟩

theorem ceiling {b : ℕ} (hb : 1 < b) (t : ℕ) : b ^ Nat.clog b t ≤ (t+1)*b := by
  by_cases h : 1 < t
  · have hp := Nat.pow_pred_clog_lt_self b h
    have e : 0 < Nat.clog b t := (Nat.lt_clog_iff_pow_lt hb).mpr (by simpa using h)
    calc
      _ = b ^ (Nat.clog b t).pred * b := by
        rw [← pow_succ, show (Nat.clog b t).pred + 1 = Nat.clog b t from
          Nat.succ_pred_eq_of_pos e]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.clog_of_right_le_one (by omega : t ≤ 1), pow_zero]
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

theorem roundUp (a : Small n v f) {b : ℕ} (hb : 1 < b) :
    Small n v (fun x => b ^ Nat.clog b (f x)) :=
  ⟨(Program.const b).exp (a.clog hb),
    ((a.b.add (.const 1)).mul (.const b)).of_le fun _ => ceiling hb _⟩

theorem scale (a : Small n v f) : Small n v (fun x => PolylogExtractors.scale (f x)) :=
  (Small.const 20).add (((Small.const 2).mul a).clog (by decide))

end Small

end PolylogExtractors

end

/-! ## Fixed-width arrays and binary words -/

section

open Classical

namespace PolylogExtractors

variable {X Y Z : Type} {n f g h r : X → ℕ} {m : Y → ℕ}
  {v : X → ℕ → ℕ} {w : Y → ℕ → ℕ} {π : Y → X}

namespace Place

open Finset

/-- The initial segment of an array, in base b. -/
@[expose] def pack (b : ℕ) (p : ℕ → ℕ) (t : ℕ) : ℕ :=
  ∑ i ∈ range t, b^i * p i

variable {b A i j t : ℕ} {p : ℕ → ℕ}

theorem next (b : ℕ) (p : ℕ → ℕ) (t : ℕ) :
    pack b p (t+1) = pack b p t + b^t * p t := sum_range_succ _ _

theorem bound (h : ∀ i < t, p i < b) : pack b p t < b^t := by
  induction t with
  | zero => simp [pack]
  | succ t ih =>
    rw [next, pow_succ]
    calc
      _ < b^t + b^t*p t := Nat.add_lt_add_right (ih (fun i hi => h i (by omega))) _
      _ = b^t * (p t+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (h _ (by omega))

theorem read (h : ∀ j < t, p j < b) (hi : i < t) :
    get b (pack b p t) i = p i := by
  have hb : 0 < b := Nat.zero_lt_of_lt (h _ hi)
  induction t with
  | zero => omega
  | succ t ih =>
    rw [next]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hit
    · rw [get, Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt (bound (fun j hj => h _ (by omega))), zero_add,
        Nat.mod_eq_of_lt (h _ hi)]
    · have ee : b^t * p t = b^i * (b * (b^(t-(i+1)) * p t)) := by
        calc
          _ = b^(i+1+(t-(i+1))) * p t := by rw [Nat.add_sub_of_le hit]
          _ = _ := by rw [pow_add, pow_succ]; ring
      rw [ee,get,Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
      exact ih (fun j hj => h _ (by omega)) hit

/-- Zero extension supplies harmless values outside the array. -/
@[expose] def extend {m : ℕ} (p : Fin m → ℕ) (i : ℕ) :=
  if hi : i < m then p ⟨i,hi⟩ else 0

theorem number_pack {m : ℕ} (x : Word m) :
    number x = pack 2 (extend fun i => (x i).val) m := by
  rw [number, sum_fin_eq_sum_range, pack]
  refine sum_congr rfl fun i hi => ?_
  simp [extend,mem_range.mp hi,mul_comm]

theorem number_bound {m : ℕ} (x : Word m) : number x < 2^m := by
  rw [number_pack]
  apply bound
  intro i hi
  rw [extend,dite_eq_left hi]
  exact ZMod.val_lt _

theorem number_read {m : ℕ} (x : Word m) (i : Fin m) :
    get 2 (number x) i.val = (x i).val := by
  rw [number_pack, read _ i.isLt, extend, dite_eq_left i.isLt]
  intro j hj
  rw [extend,dite_eq_left hj]
  exact ZMod.val_lt _

theorem word_val (m a : ℕ) (i : Fin m) : (word m a i).val = get 2 a i.val := by
  rw [word,ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2))

theorem word_number {m : ℕ} (x : Word m) : word m (number x) = x := by
  funext i
  rw [word, number_read, ZMod.natCast_zmod_val]

theorem number_word (m a : ℕ) : number (word m a) = a % (2^m) := by
  rw [number_pack]
  have q : ∀ j ≤ m, pack 2 (extend fun i => (word m a i).val) j = a % 2^j := by
    intro j
    induction j with
    | zero => simp [pack,Nat.mod_one]
    | succ j ih =>
      intro hj
      rw [next, ih (by omega), extend, dite_eq_left (show j < m by omega),
        word_val, Nat.mod_pow_succ]
      rfl
  exact q m le_rfl

theorem inj {m : ℕ} : Function.Injective (number (n := m)) :=
  Function.LeftInverse.injective word_number

end Place

theorem Bounded.word {l : X → ℕ} (b : Bounded n l) (a : (x : X) → Word (l x)) :
    Fits n (fun x => number (a x)) := Fits.of_lt b fun _ => Place.number_bound _

theorem Program.digit (a : Program n v f) (b : Program n v g) (i : Small n v h) :
    Program n v (fun x => Place.get (g x) (f x) (h x)) :=
  (a.div (b.exp i)).mod b

theorem Program.bit {l : X → ℕ} {a : (x : X) → Word (l x)}
    (p : Program n v (fun x => number (a x)))
    {i : (x : X) → Fin (l x)} (t : Small n v (fun x => (i x).val)) :
    Program n v (fun x => (a x (i x)).val) :=
  (p.digit (.const 2) t).agree fun _ => Place.number_read _ _

theorem Program.bits (b : Small n v r) {a : (x : X) → Word (r x)}
    (p : Program (fun z : Steps r => n z.1) (indexed v r) fun z => (a z.1 z.2).val) :
    Program n v (fun x => number (a x)) :=
  finSum b (q := fun x i => (a x i).val * 2^i.val) (p.mul b.index.shift)

end PolylogExtractors

end

/-! ## A fixed sequence of irreducible binary trinomials -/

section

open Classical

namespace PolylogExtractors

namespace Tower

open Finset Polynomial

/-- The odd part of the degree at level j. -/
@[expose] def q (j : ℕ) := 3^j

/-- The binary degree at level j. -/
@[expose] def deg (j : ℕ) := 2 * q j

theorem pos (j : ℕ) : 0 < q j := by unfold q; positivity

theorem degree_pos (j : ℕ) : 0 < deg j := Nat.mul_pos (by decide) (pos _)

private theorem residue (j : ℕ) :
    ∃ a : ℕ, 4^(3^j) = 1 + 3^(j+1) * (3*a + 1) := by
  induction j with
  | zero => exact ⟨0,by norm_num⟩
  | succ j ih =>
    obtain ⟨a,e⟩ := ih
    let w := 3*a+1
    refine ⟨a + 3^j * w^2 + (3^j)^2 * w^3,?_⟩
    rw [pow_succ 3 j, pow_mul, e]
    simp only [pow_succ 3, w]
    ring

private theorem cube (j : ℕ) : 2^(3^j) ≡ 2 [MOD 3] := by
  induction j with
  | zero => rfl
  | succ j h =>
    rw [pow_succ,pow_mul]
    exact (h.pow 3).trans (by decide : 2^3 ≡ 2 [MOD 3])

private theorem exact_power (j : ℕ) : ¬1 ≡ 4^(3^j) [MOD 3^(j+2)] := by
  obtain ⟨a,e⟩ := residue j
  rw [e,Nat.modEq_iff_dvd' (by omega), Nat.add_sub_cancel_left,pow_succ 3 (j+1),
    Nat.mul_dvd_mul_iff_left (by positivity)]
  omega

private theorem order (j : ℕ) :
    orderOf (2 : ZMod (3^(j+1))) = deg j := by
  have test (h : ℕ) :
      (2 : ZMod (3^(j+1)))^h = 1 ↔ 1 ≡ 2^h [MOD 3^(j+1)] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    norm_cast
    exact eq_comm
  apply orderOf_eq_of_pow_and_pow_div_prime
  · rw [test,deg,q,pow_mul, show (2:ℕ)^2 = 4 by rfl]
    obtain ⟨a,e⟩ := residue j
    rw [e,Nat.modEq_iff_dvd' (by omega),Nat.add_sub_cancel_left]
    exact dvd_mul_right _ _
  intro d hd hdv he
  rw [test] at he
  unfold deg q at hdv he
  rcases hd.dvd_mul.mp hdv with h|h
  · have e := (Nat.prime_two.eq_one_or_self_of_dvd d h).resolve_left hd.ne_one
    subst d
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at he
    have r := (he.of_dvd (dvd_pow_self 3 (by omega : j+1 ≠ 0))).trans (cube j)
    exact (by decide : ¬1 ≡ 2 [MOD 3]) r
  · have e := (Nat.prime_three.eq_one_or_self_of_dvd d (hd.dvd_of_dvd_pow h)).resolve_left
      hd.ne_one
    subst d
    cases j with
    | zero => norm_num at h
    | succ k =>
      rw [pow_succ 3 k, ← mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 3), pow_mul] at he
      exact exact_power k he

/-- The modulus at level j. -/
@[expose] def poly (j : ℕ) := cyclotomic (3^(j+1)) (ZMod 2)

theorem size (j : ℕ) : (poly j).natDegree = deg j := by
  rw [poly,natDegree_cyclotomic,Nat.totient_prime_pow Nat.prime_three (by omega)]
  simp [deg,q,mul_comm]

theorem monic (j : ℕ) : (poly j).Monic :=
  cyclotomic.monic _ _

theorem irreducible (j : ℕ) : Irreducible (poly j) := by
  have h := (show Nat.Coprime 2 3 by decide).pow_right (j+1)
  apply ZMod.irreducible_of_dvd_cyclotomic_of_natDegree
    (Nat.prime_two.coprime_iff_not_dvd.mp h) (dvd_refl _)
  rw [← orderOf_units,ZMod.coe_unitOfCoprime, Nat.cast_ofNat, order]
  exact size j

theorem expansion (j : ℕ) : poly j = X^deg j + X^q j + 1 := by
  rw [poly,cyclotomic_prime_pow_eq_geom_sum Nat.prime_three]
  simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one,zero_add,deg,q]
  rw [mul_comm 2 (3^j),pow_mul]
  ring

end Tower
end PolylogExtractors

end

/-! ## Powers of a root as binary coordinates -/

section

open Classical

namespace PolylogExtractors

namespace Tower

open Finset Polynomial

/-- Field of binary degree 2·3^j. -/
abbrev K (j : ℕ) := AdjoinRoot (poly j)

/-- Irreducibility of the polynomial defining the field. -/
instance fact (j : ℕ) : Fact (Irreducible (poly j)) := ⟨irreducible _⟩

/-- The generator of order 3^(j+1). -/
abbrev alpha (j : ℕ) : K j := AdjoinRoot.root (poly j)

/-- Power basis indexed directly by the positions in a word. -/
@[expose] def basis (j : ℕ) : Module.Basis (Fin (deg j)) (ZMod 2) (K j) :=
  (AdjoinRoot.powerBasis' (monic j)).basis.reindex
    (finCongr (by rw [AdjoinRoot.powerBasis'_dim,size]))

theorem at_index {j : ℕ} (i : Fin (deg j)) : basis j i = alpha j ^ i.val := by
  rw [basis,Module.Basis.reindex_apply,PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen]
  rfl

/-- Encode a field element as a binary word in increasing order of degree. -/
@[expose] def bits (j : ℕ) : K j ≃ₗ[ZMod 2] Word (deg j) := (basis j).equivFun

/-- Enumeration of the field via its binary coordinates. -/
instance finite (j : ℕ) : Fintype (K j) :=
  Fintype.ofEquiv (Word (deg j)) (bits j).symm.toEquiv

theorem card (j : ℕ) : Fintype.card (K j) = 2^deg j := by
  rw [Fintype.card_congr (bits j).toEquiv]
  simp [Word,ZMod.card]

variable {j : ℕ}

theorem expand (x : K j) : x = ∑ i : Fin (deg j), bits j x i • (alpha j ^ i.val) := by
  simp_rw [← at_index]
  exact ((basis j).sum_equivFun _).symm

theorem coordinate (h : ℕ) (hh : h < deg j) (i : Fin (deg j)) :
    bits j (alpha j ^ h) i = if h = i.val then 1 else 0 := by
  have e := at_index (j := j) ⟨h,hh⟩
  rw [← show basis j ⟨h,hh⟩ = alpha j ^ h from e,bits,Module.Basis.equivFun_apply,
    Module.Basis.repr_self,Finsupp.single_apply]
  simp [Fin.ext_iff,eq_comm]

theorem torsion (j : ℕ) : alpha j ^ (3*q j) = 1 := by
  have h : poly j ∣ (X^(3*q j) - 1 : (ZMod 2)[X]) := by
    rw [q, mul_comm 3, ← pow_succ,← cyclotomic_prime_pow_mul_X_pow_sub_one]
    exact dvd_mul_right _ _
  have t := AdjoinRoot.mk_eq_zero.mpr h
  rw [map_sub,map_one,map_pow,AdjoinRoot.mk_X,sub_eq_zero] at t
  exact t

theorem top (j : ℕ) : alpha j ^ deg j = 1 + alpha j ^ q j := by
  have e := (congrArg (AdjoinRoot.mk (poly j)) (expansion j)).symm.trans
    (AdjoinRoot.mk_self (f := poly j))
  rw [map_add,map_add,map_one,map_pow,map_pow,AdjoinRoot.mk_X,add_assoc,add_comm _ 1] at e
  exact add_right_cancel (e.trans (ZModModule.add_self _).symm)

theorem reduce (j d : ℕ) : alpha j ^ d = alpha j ^ (d % (3*q j)) := by
  conv => lhs; rhs; rw [← Nat.mod_add_div d (3*q j)]
  rw [pow_add,pow_mul,torsion,one_pow,mul_one]

/-- The next admissible field size is attainable at a constant factor. -/
@[expose] def level (t : ℕ) := Nat.clog 3 t

theorem large (t : ℕ) : 2*t ≤ deg (level t) :=
  Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)

theorem small (t : ℕ) : deg (level t) ≤ 6*(t+1) := by
  have h : q (level t) ≤ (t+1)*3 := Small.ceiling (by decide) t
  unfold deg
  omega

end Tower
end PolylogExtractors

end
