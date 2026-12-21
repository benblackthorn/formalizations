module

public import PEDenseHashLabels

public section
noncomputable section

/-! # The comparison with a fixed shift of the dense input -/

section

namespace PolylogExtractors.Dense.Hashing
open Finset Classical Binary RatTest Spectrum

variable {n h m k d j R G w B t u : ℕ} {a : Word h → Word n} {b : Word m → Word n}
  {η : Word m → ℝ} {mode : Mode} {f : Changes h j} {g : Changes m j}
  {A : Word m → Word h → Word u} {c : Word m → Word t}
  {L : Word m → ℝ} {V : Word h → ℝ}

@[expose] def address (B : ℕ) (F : Word m → Word h → Word d) (A : Word m → Word h → Word u)
    (f : Changes h j) (g : Changes m j) (s : Word d) (o : Word u) (l : Fin (j+1))
    (L : Word m → ℝ) (V : Word h → ℝ) (x : Word h) (y : Word m) : ℝ :=
  if A y x = o ∧ (∀ i, A (g i y) (f i x) = o) ∧ (∀ i, (g i y,f i x) ≠ (y,x)) then
    L y * V x * delta (prob B s) s l (fun i => F (g i y) (f i x)) (F y x) else 0

theorem Tests.address (q : Tests n h k d R G w) (ha : Function.Injective a)
    (hb : Function.Injective b) (hη : Source η k) (hj : j ≤ 1)
    (hf : mode = .sum → ∀ i x, f i x = x)
    {F : Word m → Word h → Word d} (he : ∀ y x, F y x = draw B (raw R d mode (a x) (b y)))
    (hd : 1 ≤ d) (hB : 10*B ≤ d) (s : Word d) (o : Word u) (l : Fin (j+1))
    (hL : Weight L) (hV : Weight V)
    (hp : ∀ i, Level (labels A o f g i) {y | η y ≠ 0} w)
    {δ : Fin j → Word n} (hδ : ∀ y, η y ≠ 0 → ∀ i, b (g i y) = b y + δ i) :
    |∑ x, ∑ y, flat univ x * η y * address B F A f g s o l L V x y| ≤ 1/(2:ℝ)^(40*d) := by
  have H := (q.bias ha hb hη hj hf δ).factors (by positivity) hp (by
    intro x y hy
    have e : η y = 0 := by_contra fun a => hy a
    simp [e])
  have U := compare_draw H (by positivity) s l hd hB V L hV hL
  rw [Fintype.card_option,Fintype.card_fin] at U
  have h₀ : (j+1)*(d+d) + (j+1)*w + 40*d ≤ fee d w := by
    have e := Nat.mul_le_mul_right (d+d) (show j+1 ≤ 2 by omega)
    have z := Nat.mul_le_mul_right w (show j+1 ≤ 2 by omega)
    unfold fee
    omega
  refine le_trans (le_of_eq ?_) (U.trans (Seed.loss h₀))
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hy : η y = 0
  · simp [hy]
  simp only [Hashing.address,label_iff,diagonal ha hb f x (hδ y hy),he,hδ y hy,Function.comp_def]
  split_ifs <;> first | ring1 | tauto

end PolylogExtractors.Dense.Hashing

end

/-! ## Paying only for the shift and the two observation classes -/

section

namespace PolylogExtractors.Dense.Hashing
open Finset Classical Binary RatTest Spectrum

variable {n h m k d j R G w B t u : ℕ} {a : Word h → Word n} {b : Word m → Word n}
  {η : Word m → ℝ} {mode : Mode} {f : Changes h j} {g : Changes m j}
  {A : Word m → Word h → Word u} {c : Word m → Word t}
  {L : Word m → ℝ} {V : Word h → ℝ}

theorem Tests.partition (q : Tests n h k d R G w) (ha : Function.Injective a)
    (hb : Function.Injective b) (hj : j ≤ 1) (hf : mode = .sum → ∀ i x, f i x = x)
    {F : Word m → Word h → Word d} (he : ∀ y x, F y x = draw B (raw R d mode (a x) (b y)))
    (hd : 1 ≤ d) (hB : 10*B ≤ d) (s : Word d) (o : Word u) (l : Fin (j+1))
    (hL : Weight L) (hV : Weight V) (ho : OnParts c (fun x y => A y x) w)
    {D : Finset (Word n)} {r : ℕ} (hr : D.card ≤ 2^r)
    (hδ : ∀ y i, b (g i y)+b y ∈ D) (hp : 2*t+r+k+40*d ≤ m) :
    |avg fun x => avg (Hashing.address B F A f g s o l L V x)| ≤ 3*(1/(2:ℝ)^(40*d)) := by
  let I := Word t × (Fin j → Word t) × (Fin j → D)
  let δ (y : Word m) (i) : D := ⟨b (g i y)+b y,hδ y i⟩
  let cls (y) : I := (c y,(fun i => c (g i y)),δ y)
  have hi : Fintype.card I * 2^(k+40*d) ≤ 2^m := by
    simp only [I,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,ZMod.card]
    refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left hr j)))) ?_
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have a₁ := Nat.mul_le_mul_left t hj
    have a₂ := Nat.mul_le_mul_left r hj
    omega
  have hw : ∀ x, Weight (Hashing.address B F A f g s o l L V x) := by
    intro x y
    unfold Hashing.address
    split
    · rw [abs_mul,abs_mul]
      have hh := (mul_le_of_le_one_left (abs_nonneg _) (hL y)).trans (hV x)
      exact (mul_le_of_le_one_left (abs_nonneg _) hh).trans (delta_unit B s l hd _ _)
    simp
  have hnn : (0:ℝ) ≤ 1/2^(40*d) := by positivity
  refine le_trans (disclose cls _ hi hw hnn ?_) (by linarith)
  rintro ⟨i,z,v⟩ η hη hcls
  apply q.address ha hb hη hj hf he hd hB s o l hL hV
    (levels ho o f g (s:=i) (z:=z) (fun y hy => congrArg Prod.fst (hcls y hy))
      (fun y hy a => congrFun (congrArg (fun c : I => c.2.1) (hcls y hy)) a)) (δ:=fun j => v j)
  intro y hy a
  have eq : δ y a = v a := congrFun (congrArg (fun c : I => c.2.2) (hcls y hy)) a
  rw [←eq,show (δ y a).val = b (g a y)+b y from rfl,add_comm (b (g a y)),←add_assoc]
  simp [show b y + b y = 0 from funext fun _ => CharTwo.add_self_eq_zero _]

end PolylogExtractors.Dense.Hashing

end

/-! ## Splitting the two address tests in a tilted comparison -/

section

namespace PolylogExtractors.Dense.Hashing
open Finset Classical JointCells JointCells.Frame Ordered

variable {p : CellCase} {m : Mode} (q : Frame p m) {j : ℕ}

/-- One distinguished input, with addresses for every other member of the list. -/
@[expose] def ballot (B : ℕ) (A : Obs p) (w : p.Row m → ℝ) (s : q.Key) (o : Word p.u)
    (k : Fin (j+1)) (t : q.ListAt j) (v : Fin q.U) (z : Point p) : ℝ :=
  if A z.1 z.2 = o ∧
      (∀ i, A (q.entry s z t i).1 (q.entry s z t i).2 = o) ∧
      ∀ i, q.entry s z t i ≠ z then
    q.loadX s t v (q.right s z.2) z.1 * q.loadY s t v w o (q.left s z.1) z.2 *
      delta (prob B s) s k (q.β ∘ q.entry s z t) (q.β z)
  else 0

@[expose] def totalAt (B : ℕ) (A : Obs p) (w : p.Row m → ℝ) (s : q.Key) (o : Word p.u)
    (k : Fin (j+1)) (t : q.ListAt j) (z : Point p) : ℝ :=
  if Function.Injective t ∧
      (∀ i, (slots q.U (q.fstAt s z)).live (t i).1) ∧
      (∀ i, (slots q.U (q.sndAt s z)).live (t i).2) ∧
      A z.1 z.2 = o ∧
      (∀ i, A (q.entry s z t i).1 (q.entry s z t i).2 = o) ∧
      ∀ i, q.entry s z t i ≠ z then
    w (p.tag m z.2,o) * delta (prob B s) s k (q.β ∘ q.entry s z t) (q.β z)
  else 0

theorem sum_ballot (B : ℕ) (A : Obs p) (w : p.Row m → ℝ) (s : q.Key) (o : Word p.u)
    (k : Fin (j+1)) (t : q.ListAt j) (z : Point p) :
    (∑ v, ballot q B A w s o k t v z) =
      if q.keep (q.owner s o z) then totalAt q B A w s o k t z else 0 := by
  have member := q.present s o z
  rw [q.base_owner,mem_product] at member
  have e : q.keep (q.owner s o z) ↔ (q.fstAt s z).card*(q.sndAt s z).card ≤ q.U := by
    rw [keep,q.base_owner,card_product]
  simp only [e,split_size _ _ q.U (card_pos.mpr ⟨_,member.1⟩) (card_pos.mpr ⟨_,member.2⟩)]
  refine sum_congr rfl fun v _ => ?_
  simp only [ballot,loadX,loadY,totalAt,fstAt,sndAt]
  exact JointCells.Frame.assign _ _ _ _ _ _ _ _ _ _

end PolylogExtractors.Dense.Hashing

end

/-! ## The change of one equation at its distinguished pair -/

section

namespace PolylogExtractors.Dense.Hashing
open Finset Classical JointCells JointCells.Frame Ordered

variable {p : CellCase} {m : Mode} (q : Frame p m) (B : ℕ) {j : ℕ}

@[expose] def changeAt (A : Obs p) (w : q.Key → p.Row m → ℝ) (k : Fin (j+1))
    (u : p.Trial m) (z : Point p) : ℝ :=
  if q.keep u then total (q.deck A u) fun v : Fin j → Point p =>
    if z ∈ q.deck A u ∧ ∀ i, v i ≠ z then
      w (q.index u.2) u.1 * delta (prob B (q.index u.2)) (q.index u.2) k (q.β ∘ v) (q.β z) else 0
  else 0

theorem change_off (A : Obs p) (w : q.Key → p.Row m → ℝ) (k : Fin (j+1))
    (u : p.Trial m) (z : Point p) (h : z ∉ q.base u) :
    changeAt q B A w k u z = 0 := by
  simp [changeAt,total,mem_deck,h]

theorem change_at (A : Obs p) (w : q.Key → p.Row m → ℝ) (s : q.Key) (o : Word p.u)
    (k : Fin (j+1)) (z : Point p) :
    changeAt q B A w k (q.owner s o z) z = ∑ t, ∑ v, ballot q B A (w s) s o k t v z := by
  simp only [sum_ballot]
  by_cases h : q.keep (q.owner s o z)
  · simp only [changeAt,h,↓reduceIte,index_owner]
    let a := slots q.U (q.fstAt s z)
    let b := slots q.U (q.sndAt s z)
    have cap : (q.fstAt s z).card ≤ q.U ∧ (q.sndAt s z).card ≤ q.U := by
      have hz := q.present s o z
      rw [q.base_owner,mem_product] at hz
      rw [keep,q.base_owner,card_product] at h
      exact safe _ _ ⟨_,hz.1⟩ ⟨_,hz.2⟩ h
    rw [(a.prod b).lists _ (fun u => A u.1 u.2 = o) (by
      intro x
      rw [mem_deck,base_owner,mem_product]
      simp only [fstAt,sndAt] at cap
      simp only [fstAt,sndAt,cap.1,cap.2,and_true,owner])]
    refine sum_congr rfl fun t _ => ?_
    have hz : z ∈ q.deck A (q.owner s o z) ↔ A z.1 z.2 = o := by
      rw [mem_deck,and_iff_right (q.present s o z)]
      rfl
    simp only [hz]
    simp only [Slots.prod,Function.comp_apply,forall_and,totalAt,entry,
      a,b,getX,getY,fstAt,sndAt,owner]
    apply JointCells.Frame.merge _ rfl
    tauto
  simp [changeAt,h]

end PolylogExtractors.Dense.Hashing

end

/-! ## Summing the changes at a fixed name, row and address -/

section

namespace PolylogExtractors.Dense.Hashing
open Finset Classical JointCells JointCells.Frame Ordered

variable {p : CellCase} {m : Mode} (q : Frame p m) (B : ℕ) {j : ℕ}

@[expose] def phaseAt (A : Obs p) (w : q.Key → p.Row m → ℝ)
    (n t : ℕ) (z : p.Trial m) : ℝ :=
  if q.keep z then w (q.index z.2) z.1 * mix (prob B (q.index z.2))
    (q.deck A z) (q.index z.2) q.β n t else 0

theorem phase_step (A : Obs p) (w : q.Key → p.Row m → ℝ)
    (k : Fin (j+1)) (z : p.Trial m) :
    phaseAt q B A w (j+1) (k.val+1) z - phaseAt q B A w (j+1) k.val z =
      ∑ v, changeAt q B A w k z v := by
  by_cases h : q.keep z
  · simp only [phaseAt,changeAt,h,↓reduceIte,← mul_sub,increment_tilt,mul_sum,total]
    refine sum_congr rfl fun v _ => sum_congr rfl fun t _ => ?_
    by_cases a : valid (q.deck A z) t <;> simp [a]
  simp [phaseAt,changeAt,h]

theorem phase_group (A : Obs p) (w : q.Key → p.Row m → ℝ) (k : Fin (j+1))
    (h : p.u+p.r ≤ p.small) :
    avg (phaseAt q B A w (j+1) (k.val+1)) - avg (phaseAt q B A w (j+1) k.val) =
      load p * ∑ s, ∑ i, ∑ t, ∑ v, avg (ballot q B A (w s) s i k t v) := by
  rw [← Avg.sub]
  simp_rw [← Avg.sum]
  apply scale_trials h
  simp_rw [phase_step]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [q.group z _ (fun u => change_off q B A w k u z)]
  simp only [change_at]

end PolylogExtractors.Dense.Hashing

end

/-! ## Trial hypotheses with a uniform numerical name -/

section

namespace PolylogExtractors.Dense.Hashing
open Finset Classical JointCells JointCells.Frame Ordered

abbrev base (p : CellCase) := JointCells.height p

variable {p : CellCase} {m : Mode} {q : Frame p m} {j : ℕ}

structure Basis (q : Frame p m) : Prop where
  four : p.H = 4
  small : p.u+p.r ≤ p.small
  wide : 2*p.precision ≤ q.key.d
  strength : 10*p.H*q.key.d ≤ q.key.a
  uniform : ∀ f : q.Key → ℝ, avg (fun z => f (q.index z)) = avg f
  fresh : q.Fresh

theorem Basis.big (h : Basis q) : p.precision ≤ q.key.d :=
  (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans h.wide

theorem Basis.len (h : Basis q) : p.precision = 512 * base p := by
  rw [CellCase.precision,h.four,base,JointCells.height]

theorem Basis.reset (h : Basis q) : 10*base p ≤ q.key.d :=
  ((Nat.mul_le_mul_right _ (by decide : 10 ≤ 512)).trans_eq h.len.symm).trans h.big

theorem Basis.pos (h : Basis q) : 1 ≤ q.key.d := by
  have := h.reset
  unfold base JointCells.height scale at this
  omega

end PolylogExtractors.Dense.Hashing

end

/-! ## From each address list to a weighted comparison -/

section

namespace PolylogExtractors.Dense.Hashing
open Finset Classical JointCells JointCells.Frame Ordered

variable {p : CellCase} {m : Mode} {q : Frame p m} {j : ℕ} {A : Obs p}
  {ok : q.Key → Prop} {w : q.Key → p.Row m → ℝ}

structure Control (q : Frame p m) (ok : q.Key → Prop) (A : Obs p) : Prop
    extends Basis q where
  bad : (avg fun s => if ok s then (0:ℝ) else 1) ≤ 2*δ p
  lists : ∀ s, ok s → ∀ (j : ℕ), j ≤ 1 → ∀ v : p.Row m → ℝ, Weight v →
    ∀ i l (t : q.ListAt j) b, |avg (ballot q (base p) A v s i l t b)| ≤ 3*(1/(2:ℝ)^q.key.a)

theorem Control.increment (h : Control q ok A) (hw : ∀ s, Weight (w s))
    (cut : ∀ s, ¬ok s → ∀ x, w s x = 0) (k : Fin (j+1)) (v : j+1 ≤ 2) :
    |avg (phaseAt q (base p) A w (j+1) (k.val+1)) -
      avg (phaseAt q (base p) A w (j+1) k.val)| ≤ ε p ^ 2 := by
  rw [phase_group _ _ _ _ _ h.small]
  refine address_sum (q:=q) (j:=j) h.four.ge h.toBasis.big h.strength (by rw [h.four];omega)
    (fun s i t b => avg (ballot q (base p) A (w s) s i k t b)) ?_
  intro s i t b
  by_cases hs : ok s
  · exact h.lists s hs _ (by omega) _ (hw s) i k t b
  have hz (x) : ballot q (base p) A (w s) s i k t b x = 0 := by
    simp [ballot,loadY,cut s hs]
  simp only [show ballot q (base p) A (w s) s i k t b = _ from funext hz,Avg.czero,abs_zero]
  positivity

end PolylogExtractors.Dense.Hashing

end
