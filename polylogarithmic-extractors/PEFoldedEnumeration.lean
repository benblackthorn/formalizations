module

public import PETagSetBound

public section
noncomputable section

/-! # Counting polynomial tags with prescribed values -/

section

namespace PolylogExtractors.Amplify

open Classical Finset

variable {K : Type}

/-- The full Vandermonde matrix determines all the coefficients. -/
private theorem tagEval_ext [Field K] {s : Finset K} (hs : s.card = 64) {p q : Fin 64 → K}
    (h : ∀ x ∈ s, tagEval p x = tagEval q x) : p = q := by
  let e := (Finset.equivFinOfCardEq hs).symm
  have hinj : Function.Injective (fun i => (e i).val) :=
    Subtype.val_injective.comp e.injective
  apply sub_eq_zero.mp
  apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hinj
  intro j
  simp only [Pi.sub_apply, sub_mul, sum_sub_distrib]
  exact sub_eq_zero.mpr (h _ (e j).property)

/-- Extend the auxiliary set to 48 points outside the sixteen predicted inputs. -/
private theorem padTagInputs [Fintype K] (hK : 64 ≤ Fintype.card K)
    {a : Fin 16 → K} {aux : Finset K} (ha : Function.Injective a)
    (haux : aux.card ≤ 48) (hd : ∀ i, a i ∉ aux) :
    ∃ b : Finset K, aux ⊆ b ∧ b.card = 48 ∧ (univ.image a ∪ b).card = 64 := by
  have h16 : (univ.image a).card = 16 := by
    rw [card_image_of_injective _ ha, card_univ, Fintype.card_fin]
  have room : 48 ≤ (univ \ univ.image a).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, h16]
    exact Nat.sub_le_sub_right hK 16
  have sub : aux ⊆ univ \ univ.image a := by
    intro x hx
    refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact hd i hx
  obtain ⟨b, hsub, hb, h48⟩ := exists_subsuperset_card_eq sub haux room
  have disj : Disjoint (univ.image a) b :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hb hy)).2 hx
  exact ⟨b, hsub, h48, by rw [card_union_of_disjoint disj, h16, h48]⟩

/-- The auxiliary values fix the predictions. One bit per prediction records
whether the original evaluation was zero before replacement by one. -/
theorem tagSmall [Field K] [Fintype K] (hK : 64 ≤ Fintype.card K) : TagSmall K := by
  intro a aux T ha haux hd hT
  obtain ⟨b, hsub, h48, h64⟩ := padTagInputs hK ha haux hd
  let code (p : Fin 64 → K) : (Fin 16 → Bool) × (b → K) :=
    (fun i => decide (tagEval p (a i) = 0), fun x => tagEval p x.val)
  have size : (univ : Finset ((Fin 16 → Bool) × (b → K))).card * Fintype.card K ^ 16 =
      2 ^ 16 * Fintype.card K ^ 64 := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Fintype.card_coe, h48, mul_assoc, ← pow_add]
  refine le_trans (Nat.mul_le_mul_right _ ?_) size.le
  refine card_le_card_of_injOn code (fun _ _ => mem_univ _) ?_
  intro p hp q hq he
  have same : ∀ x ∈ b, tagEval p x = tagEval q x :=
    fun x hx => congrFun (congrArg Prod.snd he) ⟨x, hx⟩
  have ht := hT p q fun x hx => same x (hsub hx)
  apply tagEval_ext h64
  intro x hx
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    have hz : tagEval p (a i) = 0 ↔ tagEval q (a i) = 0 :=
      decide_eq_decide.mp (congrFun (congrArg Prod.fst he) i)
    by_cases h : tagEval p (a i) = 0
    · exact h.trans (hz.mp h).symm
    have eq := ((mem_filter.mp hp).2 i).trans
      ((congrFun ht i).trans ((mem_filter.mp hq).2 i).symm)
    rwa [ite_eq_right h, ite_eq_right (mt hz.mpr h)] at eq
  · exact same x hx

end PolylogExtractors.Amplify

end

/-! ## First missing index with a zero fallback -/

section

open Classical

namespace PolylogExtractors.Folded.Missing

open Finset

variable {m : ℕ} (P : Fin m → Prop) (t : ℕ)

/-- Indices below `t` where `P` fails. -/
@[expose] def gaps := univ.filter fun i => i.val < t ∧ ¬ P i

/-- One-based first failure, or zero if `P` holds throughout the prefix. -/
@[expose] def first :=
  if h : (gaps P t).Nonempty then ((gaps P t).min' h).val + 1 else 0

theorem mem (i : Fin m) : i ∈ gaps P t ↔ i.val < t ∧ ¬ P i := by simp [gaps]

theorem zero : first P t = 0 ↔ ∀ i, i.val < t → P i := by
  unfold first
  split
  · next h =>
    obtain ⟨i,hi⟩ := h
    have u := (mem P t i).mp hi
    exact iff_of_false (Nat.succ_ne_zero _) (fun a => u.2 (a i u.1))
  · next h =>
    refine iff_of_true rfl fun i hi => ?_
    exact byContradiction fun hu => h ⟨i,(mem P t i).mpr ⟨hi,hu⟩⟩

theorem choose (i : Fin m) :
    first P t = i.val + 1 ↔ i.val < t ∧ ¬ P i ∧ ∀ j, j < i → P j := by
  constructor
  · unfold first
    split
    · next h =>
      intro eq
      have e : (gaps P t).min' h = i := Fin.ext (Nat.succ.inj eq)
      subst i
      obtain ⟨ht,hn⟩ := (mem _ _ _).mp (min'_mem _ h)
      refine ⟨ht,hn,fun j hj => ?_⟩
      exact byContradiction fun hu => (not_le.mpr hj) (min'_le _ j
        ((mem _ _ _).mpr ⟨lt_trans (show j.val < _ from hj) ht,hu⟩))
    · exact fun h => (Nat.succ_ne_zero _ h.symm).elim
  · rintro ⟨ht,hn,h⟩
    have hi := (mem P t i).mpr ⟨ht,hn⟩
    have ne : (gaps P t).Nonempty := ⟨i,hi⟩
    have eq : (gaps P t).min' ne = i := by
      apply le_antisymm (min'_le _ _ hi)
      exact le_of_not_gt fun lt => ((mem P t _).mp (min'_mem _ ne)).2 (h _ lt)
    rw [first,dite_eq_left ne,eq]

theorem bound : first P t ≤ t := by
  unfold first
  split
  · next h => exact ((mem _ _ _).mp (min'_mem _ h)).1
  exact Nat.zero_le _

theorem next (ht : t < m) :
    first P (t+1) = if first P t = 0 then (if P ⟨t,ht⟩ then 0 else t+1) else first P t := by
  split
  · next h =>
    have all := (zero P t).mp h
    split
    · next hp =>
      apply (zero _ _).mpr
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|eq
      · exact all i lt
      rw [show i = ⟨t,ht⟩ from Fin.ext eq]
      exact hp
    · next hp => exact (choose P _ ⟨t,ht⟩).mpr ⟨Nat.lt_succ_self _,hp,all⟩
  · next h =>
    have ne : (gaps P t).Nonempty := by
      by_contra he
      exact h (by rw [first,dite_eq_right he])
    let i := (gaps P t).min' ne
    have e : first P t = i.val+1 := by rw [first,dite_eq_left ne]
    obtain ⟨lt,u⟩ := (choose P t i).mp e
    exact ((choose P _ i).mpr ⟨lt.trans (Nat.lt_succ_self _),u⟩).trans e.symm

theorem program {X : Type} {N M : X → ℕ} {f : X → ℕ → ℕ}
    {A : (x : X) → Fin (M x) → Prop} (h : Small N f M)
    (p : Program (fun z : Steps M => N z.1) (Program.indexed f M)
      (fun z => Program.truth (A z.1 z.2))) :
    Program N f (fun x => first (A x) (M x)) := by
  let st (x : X) (u : ℕ) := first (A x) u
  have space : Program.Space N M st := .poly h.b fun x t ht => (bound (A x) t).trans ht
  refine Program.loop st h.p h.b ((Program.const 0).agree fun x =>
    Nat.eq_zero_of_le_zero (bound (A x) 0) |>.symm) space ?_
  have state := Program.state (v := f) space
  refine (state.chooseEQ (.const 0)
    ((p.inLoop st).chooseEQ (.const 0) ((h.step st).p.add (.const 1)) (.const 0)) state).agree ?_
  intro z
  unfold st
  rw [next _ _ z.2.isLt]
  by_cases hp : A z.1 z.2 <;> simp [Program.truth,hp]

end PolylogExtractors.Folded.Missing

end

/-! ## Enumerating polynomial candidates in binary coefficient order -/

section

namespace PolylogExtractors.Amplify

open Classical Tower

namespace WordTag

variable {j e : ℕ}

/-- Read a field element in the fixed power basis. -/
@[expose] def decode (j n : ℕ) : K j :=
  (bits j).symm (Place.word (deg j) n)

theorem encoded_decode (j n : ℕ) : encoded (decode j n) = n % 2 ^ deg j := by
  rw [encoded, decode, LinearEquiv.apply_symm_apply, Place.number_word]

theorem decode_encoded (x : K j) : decode j (encoded x) = x := by
  rw [decode, encoded, Place.word_number, LinearEquiv.symm_apply_apply]

/-- The site occupies the high bits, the address the low bits. -/
@[expose] def point (j e : ℕ) (i : Fin (2 ^ (e / 2))) (s : Word e) : K j :=
  decode j (i.val * 2 ^ e + number s)

theorem encoded_point (hs : 3 * e = 2 * deg j) (i : Fin (2 ^ (e / 2))) (s : Word e) :
    encoded (point j e i s) = i.val * 2 ^ e + number s := by
  rw [point, encoded_decode]
  apply Nat.mod_eq_of_lt
  calc
    _ < i.val * 2 ^ e + 2 ^ e := Nat.add_lt_add_left (Place.number_bound s) _
    _ = (i.val + 1) * 2 ^ e := (Nat.succ_mul _ _).symm
    _ ≤ 2 ^ (e / 2) * 2 ^ e := Nat.mul_le_mul_right _ i.isLt
    _ = 2 ^ deg j := by rw [← pow_add, show e / 2 + e = deg j by omega]

theorem point_injective (hs : 3 * e = 2 * deg j) :
    Function.Injective (Function.uncurry (point j e)) := by
  rintro ⟨i, s⟩ ⟨k, t⟩ h
  have eq := congrArg encoded h
  change encoded (point j e i s) = encoded (point j e k t) at eq
  rw [encoded_point hs, encoded_point hs] at eq
  have low := congrArg (· % 2 ^ e) eq
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt (Place.number_bound s), Nat.mod_eq_of_lt (Place.number_bound t)] at low
  have high := Nat.mul_right_cancel (by positivity : 0 < (2 : ℕ) ^ e)
    (Nat.add_right_cancel (eq.trans (congrArg (k.val * 2 ^ e + ·) low.symm)))
  exact Prod.ext (Fin.ext high) (Place.inj low)

/-- The constant coefficient is the least significant field digit. -/
@[expose] def coeff (j n : ℕ) (r : Fin 64) : K j :=
  decode j (Place.get (2 ^ deg j) n r.val)

theorem coeff_onto (p : Fin 64 → K j) :
    ∃ n : Fin ((2 ^ deg j) ^ 64), coeff j n.val = p := by
  let d := Place.extend fun r => encoded (p r)
  have hd : ∀ r < 64, d r < 2 ^ deg j := by
    intro r hr
    rw [show d r = encoded (p ⟨r, hr⟩) by simp [d, Place.extend, hr]]
    exact repr_bound _
  refine ⟨⟨Place.pack _ d 64, Place.bound hd⟩, ?_⟩
  funext r
  change decode j (Place.get _ (Place.pack _ d 64) r.val) = p r
  rw [Place.read hd r.isLt]
  simp only [d, Place.extend, dite_eq_left r.isLt, decode_encoded]

/-- Evaluate tag polynomial `n` on site and address pairs, replacing zeros by one. -/
@[expose] def candidate (j e n : ℕ) :=
  tagValue (point j e) (coeff j n)

end WordTag

end PolylogExtractors.Amplify

end

/-! ## An admissible field, its basis and multiplication at each width -/

section

namespace PolylogExtractors.Tagged

open Tower Amplify

/-- Admissible even address widths of at least 10^16 bits. -/
abbrev Size := TagSizes (10^16)

/-- Tower level whose field degree is three halves of the address width. -/
@[expose] def index (e : Size) := e.property.2.2.choose

theorem degree (e : Size) : 3*e.val/2 = deg (index e) := e.property.2.2.choose_spec

theorem shape (e : Size) : 3*e.val = 2*deg (index e) := by
  have d := degree e
  obtain ⟨k, hk⟩ := e.property.2.1
  omega

/-- Power basis coordinates transported to the equal word length `f`. -/
@[expose] def changeWidth {j f : ℕ} (h : f = deg j) : K j ≃ₗ[ZMod 2] Word f :=
  h.symm ▸ bits j

/-- Use the power basis in the width specified by the selector statement. -/
@[expose] def coordinates (e : Size) : K (index e) ≃ₗ[ZMod 2] Word (3*e.val/2) :=
  changeWidth (degree e)

private theorem number_change {j f : ℕ} (h : f = deg j) (x : K j) :
    number (changeWidth h x) = encoded x := by
  subst f
  rfl

theorem number_coordinates (e : Size) (x : K (index e)) :
    number (coordinates e x) = encoded x := number_change (degree e) x

theorem encoded_inverse (e : Size) (x : Word (3*e.val/2)) :
    encoded ((coordinates e).symm x) = number x := by
  rw [← number_coordinates, LinearEquiv.apply_symm_apply]

/-- Tower field multiplication on words of length `3 * e.val / 2`. -/
@[expose] def mul (e : Size) := times (coordinates e)

end PolylogExtractors.Tagged

end

/-! ## Uniform evaluation of tag polynomials and their ratios -/

section

namespace PolylogExtractors.Amplify.WordTag

open Classical Tower

variable {X : Type} {N : X → ℕ} {F : X → ℕ → ℕ} {j e n : X → ℕ}

/-- Parameters available throughout the scan of the separation tests. -/
structure Params (N : X → ℕ) (F : X → ℕ → ℕ) (j e : X → ℕ) : Prop where
  width : Small N F e
  field : Small N F (fun x => q (j x))
  size : Small N F (fun x => 2 ^ deg (j x))
  scale : ∀ x, 3 * e x = 2 * deg (j x)

theorem Params.ix (h : Params N F j e) (r : X → ℕ) :
    Params (fun z : Steps r => N z.1) (Program.indexed F r)
      (fun z => j z.1) (fun z => e z.1) :=
  ⟨h.width.ix r, h.field.ix r, h.size.ix r, fun z => h.scale z.1⟩

theorem Params.words (h : Params N F j e) : Small N F (fun x => 2 ^ e x) := by
  refine ⟨h.width.shift, h.size.b.of_le fun x => Nat.pow_le_pow_right (by decide) ?_⟩
  have := h.scale x
  omega

theorem Params.sites (h : Params N F j e) : Small N F (fun x => 2 ^ (e x / 2)) :=
  ⟨(h.width.div (.const 2)).shift, h.words.b.of_le fun _ =>
    Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)⟩

theorem encoded_inj {l : ℕ} : Function.Injective (encoded (j := l)) :=
  Function.LeftInverse.injective decode_encoded

theorem decode_program (hq : Small N F (fun x => 2 ^ deg (j x))) (hn : Program N F n) :
    Program N F (fun x => encoded (decode (j x) (n x))) :=
  (hn.mod hq.p).agree fun _ => (encoded_decode _ _).symm

private theorem eval_program (h : Params N F j e) (hn : Program N F n)
    {u : (x : X) → K (j x)} (hu : Program N F (fun x => encoded (u x))) :
    Program N F (fun x => encoded (tagEval (coeff (j x) (n x)) (u x))) := by
  let r := fun _ : X => 64
  have hr : Small N F r := .const 64
  refine Program.sumK h.field.degree hr
    (u := fun x i => coeff (j x) (n x) i * u x ^ i.val) ?_
  have digit := (hn.ix r).digit (h.size.p.ix r) hr.index
  have c := decode_program (j := fun z => j z.1) (h.size.ix r) digit
  have p := Program.powK (a := fun z : Steps r => u z.1) (h.field.ix r) (hu.ix r) hr.index
  exact Program.mulK (h.field.ix r) c p

variable {i : (x : X) → Fin (2 ^ (e x / 2))} {s d : (x : X) → Word (e x)}

theorem candidate_program (h : Params N F j e) (hn : Program N F n)
    (hi : Small N F (fun x => (i x).val)) (hs : Program N F (fun x => number (s x))) :
    Program N F (fun x => encoded (candidate (j x) (e x) (n x) (i x) (s x))) := by
  have w : Program N F (fun x => encoded (point (j x) (e x) (i x) (s x))) :=
    ((hi.p.mul h.width.shift).add hs).agree fun x => (encoded_point (h.scale x) _ _).symm
  have p := eval_program h hn w
  have zero : Program N F (fun x => encoded (0 : K (j x))) :=
    (Program.const 0).agree fun _ => by simp [encoded, number]
  refine (p.chooseEQ zero (Program.compact h.field) p).agree fun x => ?_
  simp only [candidate, tagValue, encoded_inj.eq_iff]
  split <;> rfl

private theorem inv_power {l : ℕ} (a : K l) (ha : a ≠ 0) :
    a ^ (2 ^ deg l - 2) = a⁻¹ := by
  have size := Fintype.one_lt_card (α := K l)
  rw [Tower.card] at size
  have eq := FiniteField.pow_card_sub_one_eq_one a ha
  rw [Tower.card, show 2 ^ deg l - 1 = 2 ^ deg l - 2 + 1 by omega, pow_succ] at eq
  exact eq_inv_of_mul_eq_one_left eq

theorem ratio_program (h : Params N F j e) (hn : Program N F n)
    (hi : Small N F (fun x => (i x).val)) (hd : Program N F (fun x => number (d x)))
    (hs : Program N F (fun x => number (s x))) :
    Program N F (fun x => encoded (ratio (candidate (j x) (e x) (n x)) (i x) (d x) (s x))) := by
  have a := candidate_program (i := i) h hn hi hs
  have b := candidate_program (i := i) h hn hi (Program.binarySum h.width hs hd)
  have c := Program.powK h.field b (h.size.sub (.const 2))
  refine (Program.mulK h.field a c).agree fun x => ?_
  rw [ratio, candidate, div_eq_mul_inv, inv_power _ (TagSet.nonzero _ _ _ _)]

end PolylogExtractors.Amplify.WordTag

end

/-! ## Numerical order of all address words, including zero -/

section

open Classical

namespace PolylogExtractors.Folded.Missing

variable {e : ℕ}

/-- The roots range over all e-bit words, including zero. -/
@[expose] def root (y : Fin (2^e)) : Word e := Place.word e y.val

theorem root_number (y : Fin (2^e)) : number (root (e := e) y) = y.val := by
  rw [root,Place.number_word,Nat.mod_eq_of_lt y.isLt]

theorem root_onto : Function.Surjective (root (e := e)) :=
  fun y => ⟨⟨number y,Place.number_bound _⟩,Place.word_number y⟩

end PolylogExtractors.Folded.Missing

end
