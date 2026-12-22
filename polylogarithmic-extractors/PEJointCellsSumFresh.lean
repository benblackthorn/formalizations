module

public import PEJointCellsTickets

public section
noncomputable section

/-! # Recovering the truncation from the two separate tests -/

section

open Classical Finset
namespace PolylogExtractors.JointCells.Frame
open Ordered

theorem assign (a i b c d h e f : Prop)
    [Decidable a] [Decidable i] [Decidable b] [Decidable c]
    [Decidable d] [Decidable h] [Decidable e] [Decidable f] (w z : ℝ) :
    (if a ∧ b ∧ c then (if d ∧ i ∧ h then 1 else 0) * (if e ∧ f then w else 0) * z else 0) =
    (if d ∧ e then (if i ∧ h ∧ f ∧ a ∧ b ∧ c then w*z else 0) else 0) := by
  by_cases hc : a ∧ b ∧ c
  · rw [ite_eq_left hc]
    by_cases hd : d ∧ i ∧ h
    · rw [ite_eq_left hd,one_mul]
      by_cases he : e ∧ f
      · simp only [he,hd.1,hd.2.1,hd.2.2,hc,true_and,↓reduceIte]
      rw [ite_eq_right he,zero_mul]
      split_ifs <;> first | rfl | tauto
    rw [ite_eq_right hd,zero_mul,zero_mul]
    split_ifs <;> first | rfl | tauto
  rw [ite_eq_right hc]
  simp [hc]

variable {p : CellCase} {m : Mode} (q : Frame p m) {j : ℕ}

/-- First factor of the rectangular fiber through z at key s. -/
abbrev fstAt (s : q.Key) (z : Point p) := q.fst s (q.right s z.2) z.1
/-- Second factor of the rectangular fiber through z at key s. -/
abbrev sndAt (s : q.Key) (z : Point p) := q.snd s (q.left s z.1) z.2

/-- Weighted seed discrepancy for distinct active tickets whose entries avoid `z` and share
observation `o` with it. Return zero otherwise. -/
@[expose] def tally (A : Obs p) (w : p.Row m → ℝ) (s : q.Key) (o : Word p.u)
    (k : Fin (j+1)) (t : q.ListAt j) (z : Point p) : ℝ :=
  if Function.Injective t ∧
      (∀ i, (slots q.U (q.fstAt s z)).live (t i).1) ∧
      (∀ i, (slots q.U (q.sndAt s z)).live (t i).2) ∧
      A z.1 z.2 = o ∧
      (∀ i, A (q.entry s z t i).1 (q.entry s z t i).2 = o) ∧
      ∀ i, q.entry s z t i ≠ z then
    w (p.tag m z.2,o) * diff s k (q.β ∘ q.entry s z t) (q.β z)
  else 0

theorem sum_ticket (A : Obs p) (w : p.Row m → ℝ) (s : q.Key) (o : Word p.u)
    (k : Fin (j+1)) (t : q.ListAt j) (z : Point p) :
    (∑ v, q.ticket A w s o k t v z) =
      if q.keep (q.owner s o z) then q.tally A w s o k t z else 0 := by
  have member := q.present s o z
  rw [q.base_owner,mem_product] at member
  have e : q.keep (q.owner s o z) ↔ (q.fstAt s z).card*(q.sndAt s z).card ≤ q.U := by
    rw [keep,q.base_owner,card_product]
  simp only [e,split_size _ _ q.U (card_pos.mpr ⟨_,member.1⟩) (card_pos.mpr ⟨_,member.2⟩)]
  refine sum_congr rfl fun v _ => ?_
  unfold ticket probe loadX loadY
  by_cases l : ∀ i, (slots q.U (q.fstAt s z)).live (t i).1
  · by_cases r : ∀ i, (slots q.U (q.sndAt s z)).live (t i).2
    · simp only [tally,fstAt,sndAt,← q.tickets_different s z t l r]
      exact assign _ _ _ _ _ _ _ _ _ _
    simp only [sndAt] at r
    simp [tally,sndAt,r]
  simp only [fstAt] at l
  simp [tally,fstAt,l]

end PolylogExtractors.JointCells.Frame

end

/-! ## The increment within one trial, indexed by its distinguished pair -/

section

open Classical Finset
namespace PolylogExtractors.JointCells.Frame
open Ordered

variable {p : CellCase} {m : Mode} (q : Frame p m) {j : ℕ}

/-- Contribution from distinguished point z to the kth replacement in a retained trial. -/
@[expose] def step (A : Obs p) (w : p.Row m → ℝ) (k : Fin (j+1))
    (u : p.Trial m) (z : Point p) : ℝ :=
  if q.keep u then total (q.deck A u) fun v : Fin j → Point p =>
    if z ∈ q.deck A u ∧ ∀ i, v i ≠ z then
      w u.1 * diff (q.index u.2) k (q.β ∘ v) (q.β z) else 0
  else 0

theorem step_off (A : Obs p) (w : p.Row m → ℝ) (k : Fin (j+1))
    (u : p.Trial m) (z : Point p) (h : z ∉ q.base u) :
    q.step A w k u z = 0 := by
  simp [step,total,mem_deck,h]

theorem merge {u v w : Prop} [Decidable u] [Decidable v] [Decidable w]
    {x y : ℝ} (c : u ∧ v ↔ w) (e : x = y) :
    (if u then (if v then x else 0) else 0) = if w then y else 0 := by
  by_cases h : u <;> by_cases k : v <;> simp [← c,h,k,e]

theorem step_at (A : Obs p) (w : p.Row m → ℝ) (s : q.Key) (o : Word p.u)
    (k : Fin (j+1)) (z : Point p) :
    q.step A w k (q.owner s o z) z = ∑ t, ∑ v, q.ticket A w s o k t v z := by
  simp only [sum_ticket]
  by_cases h : q.keep (q.owner s o z)
  · simp only [step,h,↓reduceIte,index_owner]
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
    simp only [Slots.prod,Function.comp_apply,forall_and,tally,entry,
      a,b,getX,getY,fstAt,sndAt,owner]
    apply merge _ rfl
    tauto
  simp [step,h]

/-- Weighted factorial moment of order `n`, with actual seed matches before `t` and uniform means
thereafter. Discarded trials contribute zero. -/
@[expose] def stage (A : Obs p) (w : p.Row m → ℝ)
    (n t : ℕ) (z : p.Trial m) : ℝ :=
  if q.keep z then w z.1 * mixed (q.deck A z) (q.index z.2) q.β n t else 0

theorem stage_step (A : Obs p) (w : p.Row m → ℝ)
    (k : Fin (j+1)) (z : p.Trial m) :
    q.stage A w (j+1) (k.val+1) z - q.stage A w (j+1) k.val z =
      ∑ v, q.step A w k z v := by
  by_cases h : q.keep z
  · simp only [stage,step,h,↓reduceIte,← mul_sub,increment,mul_sum,total]
    refine sum_congr rfl fun v _ => sum_congr rfl fun t _ => ?_
    by_cases a : valid (q.deck A z) t <;> simp [a]
  simp [stage,step,h]

end PolylogExtractors.JointCells.Frame

end

/-! ## Collecting equal numerical seeds and observation indices -/

section

open Classical Finset
namespace PolylogExtractors.JointCells.Frame
open Ordered

variable {p : CellCase} {m : Mode} (q : Frame p m) {j : ℕ}

theorem group (z : Point p) (f : p.Trial m → ℝ)
    (zero : ∀ u, z ∉ q.base u → f u = 0) :
    (∑ u, f u) = ∑ s : q.Key, ∑ i : Word p.u, f (q.owner s i z) := by
  have e : (∑ u ∈ univ.filter fun u => z ∈ q.base u, f u) = ∑ u, f u :=
    sum_subset (filter_subset _ _) (fun u _ h => zero _ (fun a => h (mem_filter.mpr
      ⟨mem_univ _,a⟩)))
  rw [← e,← Fintype.sum_prod_type']
  symm
  refine sum_bij (fun v _ => q.owner v.1 v.2 z)
    (fun v _ => mem_filter.mpr ⟨mem_univ _,q.present _ _ _⟩) ?_ ?_ (fun _ _ => rfl)
  · intro v _ w _ e
    have h := congrArg (fun u : p.Trial m => q.index u.2) e
    simp only [index_owner] at h
    exact Prod.ext h (congrArg (fun u => u.1.2) e)
  intro u hu
  exact ⟨(q.index u.2,u.1.2),mem_univ _,q.owner_unique (mem_filter.mp hu).2⟩

theorem stage_group (A : Obs p) (w : p.Row m → ℝ) (k : Fin (j+1))
    (h : p.u+p.r ≤ p.small) :
    avg (q.stage A w (j+1) (k.val+1)) - avg (q.stage A w (j+1) k.val) =
      load p * ∑ s, ∑ i, ∑ t, ∑ v, avg (q.ticket A w s i k t v) := by
  rw [← Avg.sub]
  simp_rw [← Avg.sum]
  apply scale_trials h
  simp_rw [stage_step]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [q.group z _ (fun u => q.step_off A w k u z)]
  simp only [step_at]

end PolylogExtractors.JointCells.Frame

end

/-! ## Conditioning the hybrid test on the two local labels -/

section

open Classical Finset
namespace PolylogExtractors.JointCells

variable {n m g k a : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

theorem rectangle (s : Finset X) (t : Finset Y) (F : X → Y → ℝ)
    (hf : ∀ x y, |F x y| ≤ 1)
    (hc : Source (flat s) k → Source (flat t) k →
      |∑ x, ∑ y, flat s x * flat t y * F x y| ≤ 2*(1/(2:ℝ)^a)) :
    |∑ x ∈ s, ∑ y ∈ t, F x y| ≤
      2*(1/(2:ℝ)^a)*s.card*t.card + 2^k*(s.card+t.card:ℝ) := by
  by_cases e : 2^k ≤ s.card ∧ 2^k ≤ t.card
  · have i : (0:ℝ) < s.card := (pow_pos (by norm_num : (0:ℝ)<2) k).trans_le
      (by exact_mod_cast e.1)
    have j : (0:ℝ) < t.card := (pow_pos (by norm_num : (0:ℝ)<2) k).trans_le
      (by exact_mod_cast e.2)
    have q := hc (from_flat e.1) (from_flat e.2)
    simp only [mul_assoc,← mul_sum,flat_sum,← sum_div,abs_div,abs_of_pos i,abs_of_pos j] at q
    rw [div_le_iff₀ i, div_le_iff₀ j] at q
    exact q.trans (le_add_of_nonneg_right (by positivity))
  have small : (s.card:ℝ)*t.card ≤ 2^k*(s.card+t.card:ℝ) := by
    rcases not_and_or.mp e with i|j
    · exact mul_le_mul (by exact_mod_cast le_of_not_ge i)
        (le_add_of_nonneg_left (by positivity)) (by positivity) (by positivity)
    rw [mul_comm]
    exact mul_le_mul (by exact_mod_cast le_of_not_ge j)
      (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)
  refine le_trans ?_ (small.trans (le_add_of_nonneg_left (by positivity)))
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun y _ => hf x y)) ?_
  simp

/-- Input words whose auxiliary label equals b. -/
@[expose] def piece (f : Word n → Word g) (b : Word g) :=
  univ.filter fun x => f x = b

theorem total_piece (f : Word n → Word g) :
    (∑ b, ((piece f b).card:ℝ)) = (2:ℝ)^n := by
  simpa only [piece,sum_const,nsmul_eq_mul,mul_one,card_univ,TV.card_real]
    using sum_fiberwise univ f (fun _ => (1:ℝ))

theorem labels (f : Word n → Word g) (h : Word m → Word g)
    (W : Word n → Word m → ℝ) (hw : ∀ x y, |W x y| ≤ 1)
    (room : g+k+a+1 ≤ min n m)
    (hc : ∀ i j, Source (flat (piece f i)) k → Source (flat (piece h j)) k →
      |∑ x, ∑ y, flat (piece f i) x * flat (piece h j) y * W x y| ≤
        2*(1/(2:ℝ)^a)) :
    |avg fun x => avg fun y => W x y| ≤ 3*(1/(2:ℝ)^a) := by
  have split : (∑ x, ∑ y, W x y) = ∑ i, ∑ j, ∑ x ∈ piece f i, ∑ y ∈ piece h j, W x y := by
    rw [← sum_fiberwise univ f]
    refine sum_congr rfl fun i _ => ?_
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun x _ => (sum_fiberwise univ h (W x)).symm
  simp only [avg,TV.card_real,← sum_div,abs_div,
    abs_of_pos (by positivity : (0:ℝ) < 2^m),abs_of_pos (by positivity : (0:ℝ) < 2^n)]
  rw [div_le_iff₀ (by positivity), div_le_iff₀ (by positivity),split]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun j _ => rectangle _ _ W hw (hc i j))) ?_
  simp only [sum_add_distrib,← mul_sum,total_piece,sum_const,nsmul_eq_mul,card_univ,
    TV.card_real,mul_add,← sum_mul]
  have l : (2:ℝ)^g*2^k*2^a*2 ≤ 2^n := by
    simpa only [pow_add,pow_one] using
      pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (le_min_iff.mp room).1
  have r : (2:ℝ)^g*2^k*2^a*2 ≤ 2^m := by
    simpa only [pow_add,pow_one] using
      pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (le_min_iff.mp room).2
  field_simp
  linarith only [mul_le_mul_of_nonneg_right l (by positivity : (0:ℝ) ≤ 2^m),
    mul_le_mul_of_nonneg_right r (by positivity : (0:ℝ) ≤ 2^n)]

end PolylogExtractors.JointCells

end

/-! ## The two label fixings cost only their small exceptional mass -/

section

open Classical Finset
namespace PolylogExtractors.JointCells
open Ordered

private theorem two_bounds {a b : ℝ} (l : a ≤ 1) (p : 0 ≤ b) (h : b ≤ 1) : a*b ≤ 1 :=
  (mul_le_mul l h p zero_le_one).trans_eq (one_mul _)

theorem diff_le {d j : ℕ} (s : Word d) (k : Fin (j+1))
    (z : Fin j → Word d) (b : Word d) : |diff s k z b| ≤ 1 := by
  have u := Compression.unit (b = s)
  have a := rest_bdd s k z
  have v : 1/(2:ℝ)^d ≤ 1 :=
    (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have r : 0 ≤ 1/(2:ℝ)^d := by positivity
  rw [diff, abs_mul,abs_of_nonneg a.1]
  exact two_bounds a.2 (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)

namespace Frame

variable {p : CellCase} {m : Mode} {q : Frame p m} {j : ℕ}

theorem Ready.observation {A : Obs p} (h : q.Ready) (o : Observed A p.ρ) :
    Observed A q.key.ρ := h.rank ▸ o

theorem Ready.ticket (h : q.Ready) (c : j ≤ p.H)
    (s : q.Key) (k : Fin (j+1)) (i : Word p.u)
    {A : Obs p} (o : Observed A p.ρ)
    (f : Word q.g → Changes p.k₁ j) (g : Word q.g → Changes p.k₂ j)
    (L : Word q.g → Word p.k₁ → ℝ) (R : Word q.g → Word p.k₂ → ℝ)
    (l : ∀ b, Weight (L b)) (r : ∀ b, Weight (R b)) :
    |avg fun w : Point p =>
      probe (p := q.key) q.G q.X q.Y s k (f (q.right s w.2)) (g (q.left s w.1))
        A i (L (q.right s w.2)) (R (q.left s w.1)) w.1 w.2| ≤
      3*(1/(2:ℝ)^q.key.a) := by
  rw [Avg.product]
  apply labels (q.left s) (q.right s) _ _ h.room
  · intro a b u v
    have z := probe_le h.good s k u v (c.trans h.order) q.X.injective q.Y.injective
      (f b) (g a) (l b) (r a) i (h.observation o) h.levels
    refine le_trans (le_of_eq ?_) z
    congr 1
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases e : q.left s x = a
    · by_cases d : q.right s y = b
      · rw [e,d]
      simp [flat,piece,d]
    simp [flat,piece,e]
  intro x y
  rw [probe]
  split
  · rw [abs_mul,abs_mul]
    exact two_bounds (two_bounds (l _ _) (abs_nonneg _) (r _ _))
      (abs_nonneg _) (diff_le _ _ _ _)
  simp

end Frame
end PolylogExtractors.JointCells

end

/-! ## Paying for every address, seed, and index at once -/

section

open Classical
namespace PolylogExtractors.JointCells.Frame

variable {p : CellCase} {m : Mode} {q : Frame p m} {j : ℕ}

private theorem address_bits (kH : 4 ≤ p.H) : p.u+p.r+1 ≤ p.precision := by
  unfold CellCase.precision scale
  rw [Nat.mul_assoc]
  have b := Nat.le_mul_of_pos_left (scale p.n+p.u+p.r) (by omega : 0 < p.H)
  unfold scale at b
  omega

private theorem address_price (kH : 4 ≤ p.H) (big : p.precision ≤ q.key.d)
    (strength : 10*p.H*q.key.d ≤ q.key.a) (bound : j+1 ≤ p.H) :
    load p * (Fintype.card q.Key * (Fintype.card (Word p.u) *
      (Fintype.card (Fin j → Fin q.U × Fin q.U) * ((q.U:ℝ) * (3*(1/(2:ℝ)^q.key.a)))))) ≤
      ε p ^ 2 := by
  let d := q.key.d
  let B := d + (p.u+p.r) + 1
  have budget : p.r+(d+(p.u+((B+B)*j+(B+2))))+p.precision*2 ≤ q.key.a := by
    have y := address_bits (p:=p) kH
    have u : B+B ≤ 4*d := by unfold B d; omega
    have y₁ := Nat.mul_le_mul u (show j ≤ p.H by omega)
    have y₂ := Nat.mul_le_mul_right d kH
    rw [Nat.mul_assoc] at strength
    rw [Nat.mul_assoc, Nat.mul_comm d] at y₁
    unfold B d at *
    omega
  have eq : (q.U:ℝ) = 2^B := by simp [U,B,d]
  rw [TV.card_real,TV.card_real]
  simp only [Fintype.card_fun, Fintype.card_prod,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_mul,eq,load]
  calc
    _ ≤ (2:ℝ)^p.r * (2^d * (2^p.u * ((2^B * 2^B)^j * (2^B * (2^2*(1/(2:ℝ)^q.key.a)))))) := by
      unfold d
      gcongr
      norm_num
    _ ≤ _ := by
      have fine : (2:ℝ)^(p.r+(d+(p.u+((B+B)*j+(B+2))))) *
          (1/(2:ℝ)^q.key.a) ≤ ε p ^ 2 := by
        rw [ε,div_pow,one_pow,← pow_mul,mul_one_div,
          div_le_div_iff₀ (by positivity) (by positivity),← pow_add,one_mul]
        exact pow_le_pow_right₀ (by norm_num) budget
      simpa only [pow_add,pow_mul,mul_assoc] using fine

theorem address_sum (kH : 4 ≤ p.H) (big : p.precision ≤ q.key.d)
    (strength : 10*p.H*q.key.d ≤ q.key.a) (bound : j+1 ≤ p.H)
    (g : q.Key → Word p.u → q.ListAt j → Fin q.U → ℝ)
    (h : ∀ s i t b, |g s i t b| ≤ 3*(1/(2:ℝ)^q.key.a)) :
    |load p * ∑ s, ∑ i, ∑ t, ∑ b, g s i t b| ≤ ε p ^ 2 := by
  rw [abs_mul,abs_of_pos (by unfold load; positivity : 0 < load p)]
  refine le_trans ?_ (address_price (q:=q) kH big strength bound)
  refine mul_le_mul_of_nonneg_left ?_ (by unfold load; positivity)
  refine sum_abs_const fun s => sum_abs_const fun i => sum_abs_const fun t => ?_
  apply le_trans _ (le_of_eq (congrArg (fun n : ℕ => (n:ℝ) *
    (3*(1/(2:ℝ)^q.key.a))) (Fintype.card_fin q.U)))
  exact sum_abs_const (h s i t)

end PolylogExtractors.JointCells.Frame

end

/-! # Replacement of all seed equations in a falling factorial moment -/

section

open Classical Finset
namespace PolylogExtractors.JointCells.Frame
open Ordered

variable {p : CellCase} {m : Mode} {q : Frame p m} {j : ℕ}
  {A : Obs p} {w : p.Row m → ℝ}

theorem Ready.increment (h : q.Ready) (o : Observed A p.ρ) (hw : Weight w)
    (k : Fin (j+1)) (v : j+1 ≤ p.H) :
    |avg (q.stage A w (j+1) (k.val+1)) - avg (q.stage A w (j+1) k.val)| ≤ ε p ^ 2 := by
  rw [stage_group _ _ _ _ h.small]
  refine address_sum (q:=q) h.kH h.big h.strength v
    (fun s i t b => avg (q.ticket A w s i k t b)) ?_
  intro s i t b
  exact h.ticket (Nat.le_of_succ_le v) s k i o _ _ _ _ (q.loadX_ok s t b)
    (q.loadY_ok s t b hw i)

/-- Order-j factorial moment obtained by independent uniform seed matches on the deck. -/
@[expose] def reduced (q : Frame p m) (A : Obs p) (j : ℕ) (z : p.Trial m) : ℝ :=
  ((q.deck A z).card.descFactorial j:ℝ) / ((2:ℝ)^q.key.d)^j

/-- Telescope the trial averages, for both ordinary and shifted seed weights. -/
theorem hybrid_bound {X : Type} [Fintype X] {g : X → ℝ} {e : ℝ} (f : ℕ → X → ℝ)
    (ends : ∀ z, g z = f j z - f 0 z)
    (step : ∀ t, t < j → |avg (f (t+1)) - avg (f t)| ≤ e) :
    |avg g| ≤ (j:ℝ) * e := by
  rw [funext ends,Avg.sub,← sum_range_sub (fun t => avg (f t)) j]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact (sum_le_sum fun t ht => step t (mem_range.mp ht)).trans_eq
    (by rw [sum_const,card_range,nsmul_eq_mul])

end PolylogExtractors.JointCells.Frame

end

/-! ## Dyadic margins for conversion to ordinary powers -/

section

open Classical
namespace PolylogExtractors.JointCells

variable {p : CellCase} {j : ℕ}

/-- Error multiplier covering the conversion from falling factorials to ordinary powers through
order H. -/
abbrev momentAllowance (p : CellCase) : ℝ :=
  ((2:ℝ)^p.H)^2 * (2*M p)^p.H * (40*M p^2)

theorem M_ge (p : CellCase) : 1 ≤ M p := one_le_pow₀ (by norm_num)
theorem M_pos (p : CellCase) : 0 < M p := zero_lt_one.trans_le (M_ge p)
theorem large (p : CellCase) : 1 ≤ 2*M p :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (M_ge p)
theorem amount (p : CellCase) : 1 ≤ 40*M p^2 :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (M_ge p))
theorem hpow (p : CellCase) : 1 ≤ ((2:ℝ)^p.H)^2 :=
  one_le_pow₀ (one_le_pow₀ (by norm_num))

theorem precision_cap (h : 4 ≤ p.H) : 4*momentAllowance p ≤ 2^p.precision := by
  have hp : 2+p.H*2 + (1+(p.u+p.r))*p.H + (6+(p.u+p.r)*2) ≤ p.precision := by
    have q := Nat.mul_le_mul_left (p.u+p.r) h
    unfold CellCase.precision scale
    rw [Nat.mul_assoc,Nat.add_assoc (20+_),Nat.mul_add p.H,
      Nat.mul_add p.H 20,Nat.mul_comm p.H (p.u+p.r),Nat.add_mul 1]
    omega
  have g := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hp
  refine le_trans ?_ g
  rw [pow_add,pow_add _ (2+_),pow_add _ 2,pow_add _ 6,pow_mul _ (1+_),pow_add _ 1,
    pow_one,pow_mul _ p.H,pow_mul _ (p.u+p.r)]
  unfold momentAllowance M
  have e : (4:ℝ) = 2^2 := by norm_num
  rw [e]
  simp only [mul_assoc]
  gcongr
  norm_num

theorem fine (h : 4 ≤ p.H) {x : ℝ} (b : x ≤ momentAllowance p) :
    x * ε p ^ 2 ≤ ε p / 4 := by
  have e := precision_cap h
  unfold ε
  rw [div_pow,one_pow,mul_one_div,← div_mul_eq_div_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (show 4*x ≤ 2^p.precision by linarith)
    (by positivity : (0:ℝ) ≤ 2^p.precision)]

theorem delta_fine (p : CellCase) : δ p ≤ ε p ^ 2 := by
  rw [δ,ε,div_pow,one_pow,← pow_mul]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega))

end PolylogExtractors.JointCells

end

/-! ## Bounding the losses in power comparisons -/

section

open Classical
namespace PolylogExtractors.JointCells

variable {p : CellCase} {j : ℕ}

theorem degree_le (h : j ≤ p.H) : (j:ℝ) ≤ 2^p.H :=
  by exact_mod_cast h.trans (Nat.lt_two_pow_self (n := p.H)).le

theorem power_le (h : j ≤ p.H) :
    (j:ℝ)^2 * (2*M p)^j ≤ momentAllowance p := by
  have mp := M_pos p
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (amount p))
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (degree_le h) _)
    (pow_le_pow_right₀ (large p) h) (by positivity) (by positivity)

theorem order_le (h : j ≤ p.H) : (j:ℝ) ≤ momentAllowance p := by
  have u : 1 ≤ (2:ℝ)^p.H := one_le_pow₀ (by norm_num)
  have m := M_pos p
  refine (degree_le h).trans ?_
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (amount p))
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (large p)))
  exact le_self_pow₀ u (by decide)

theorem level_le (p : CellCase) : 40*M p^2 ≤ momentAllowance p :=
  le_mul_of_one_le_left (by positivity)
    (one_le_mul_of_one_le_of_one_le (hpow p) (one_le_pow₀ (large p)))

theorem lip_le (h : j ≤ p.H) :
    (j:ℝ)*(2*M p)^j * (40*load p) ≤ momentAllowance p := by
  have m := M_pos p
  have u : 1 ≤ (2:ℝ)^p.H := one_le_pow₀ (by norm_num)
  have hl : load p ≤ M p := pow_le_pow_right₀ (by norm_num) (by omega)
  exact mul_le_mul (mul_le_mul ((degree_le h).trans (le_self_pow₀ u (by decide)))
    (pow_le_pow_right₀ (large p) h) (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_left (hl.trans (le_self_pow₀ (M_ge p) (by decide))) (by norm_num))
    (by unfold load; positivity) (by positivity)

end PolylogExtractors.JointCells

end

/-! ## Rescaling falling factorials and comparing their means -/

section

open Classical

namespace PolylogExtractors

namespace Experiment

open Finset ListCase

variable {n d m j k s : ℕ}

/-- Falling factorial as a real polynomial on the natural numbers. -/
theorem desc_step (n j : ℕ) :
    ((n.descFactorial (j+1)):ℝ) = ((n:ℝ)-j)*(n.descFactorial j:ℝ) := by
  rw [Nat.descFactorial_succ,Nat.cast_mul]
  rcases le_or_gt j n with h|h
  · rw [Nat.cast_sub h]
  simp [Nat.descFactorial_eq_zero_iff_lt.mpr h]

theorem falling_control {p H : ℝ} (n j : ℕ) (b : 0 ≤ p) (o : 1 ≤ H)
    (t : p*n ≤ H) :
    |p^j * (n.descFactorial j:ℝ) - (p*n)^j| ≤ (j:ℝ)^2*p*H^j := by
  have hp : 0 ≤ H := zero_le_one.trans o
  induction j with
  | zero => simp
  | succ j ih =>
    have a : p^j * (n.descFactorial j:ℝ) ≤ H^j := by
      apply le_trans (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Nat.descFactorial_le_pow _ _)) (by positivity))
      rw [Nat.cast_pow,← mul_pow]
      exact pow_le_pow_left₀ (by positivity) t _
    rw [desc_step,pow_succ,pow_succ (p*n),pow_succ H,Nat.cast_add,Nat.cast_one]
    have z : p^j * p * (((n:ℝ)-j) * n.descFactorial j) - (p*n)^j*(p*n) =
        (p^j*(n.descFactorial j:ℝ) - (p*n)^j)*(p*n) - p*j*(p^j*(n.descFactorial j:ℝ)) :=
      by ring
    rw [z]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (show 0 ≤ p*n by positivity),
      abs_of_nonneg (by positivity : 0 ≤ p*j*(p^j*(n.descFactorial j:ℝ)))]
    apply (add_le_add (mul_le_mul ih t (by positivity) (by positivity))
      (mul_le_mul_of_nonneg_left a (by positivity))).trans
    have u := mul_le_mul_of_nonneg_left o (show 0 ≤ p*j*H^j by positivity)
    nlinarith only [u,show 0 ≤ p*H^j*H by positivity,show 0 ≤ p*j*H^j*H by positivity]

end Experiment
end PolylogExtractors

end

/-! ## Converting the two ends of the seed replacement -/

section

open Classical
namespace PolylogExtractors.JointCells

variable {p : CellCase} {m : Mode} {q : Frame p m}

theorem fall_difference {j : ℕ} (n : ℕ) {D M : ℝ} (d : 0 < D) (h : 1 ≤ M)
    (t : (n:ℝ) / D ≤ M) :
    |(n.descFactorial j:ℝ) / D^j - ((n:ℝ) / D)^j| ≤ (j:ℝ)^2 * M^j * (1/D) := by
  have e : 1 / D * (n:ℝ) ≤ M := by rwa [one_div,inv_mul_eq_div]
  have a := Experiment.falling_control n j (by positivity) h e
  rw [mul_right_comm]
  simpa only [div_pow,one_pow,one_div,inv_pow,inv_mul_eq_div] using a

theorem power_difference {x y U : ℝ} (u : 1 ≤ U) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (a : x ≤ U) (b : y ≤ U) (j : ℕ) :
    |x^j-y^j| ≤ j*U^j*|x-y| := by
  refine (abs_pow_sub_pow_le x y j).trans ?_
  rw [abs_of_nonneg hx,abs_of_nonneg hy,mul_assoc,mul_comm |x-y|]
  have e : 0 ≤ max x y := hx.trans (le_max_left _ _)
  have z := (pow_le_pow_left₀ e (max_le a b) (j-1)).trans
    (pow_le_pow_right₀ u (Nat.sub_le j 1))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z (by positivity)) (abs_nonneg _)

end PolylogExtractors.JointCells

end

/-! ## Average loss in the passage to powers of the target -/

section

open Classical
namespace PolylogExtractors.JointCells
namespace Frame

variable {p : CellCase} {m : Mode} {q : Frame p m} {A : Obs p}
  {j : ℕ} {w : p.Trial m → ℝ}

theorem weighted_term {α : Type} [Fintype α] {P : α → Prop} {x y z a : α → ℝ}
    (b : Weight a) (h : ∀ t, P t → |x t - y t| ≤ z t) (u : ∀ t, 0 ≤ z t) :
    |avg fun t => if P t then a t * (x t - y t) else 0| ≤ avg z := by
  refine (Avg.abs_le _).trans (Avg.mono fun t => ?_)
  split
  · next e =>
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (b t)).trans (h t e)
  rw [abs_zero]
  exact u t

theorem trial_powers (kH : 4 ≤ p.H) (small : p.u+p.r ≤ p.small)
    (f : q.Fresh) (b : Weight w) (v : j ≤ p.H) :
    |avg fun z => if q.keep z then
      w z * (q.expected A z ^ j - CellTable.target p m A z ^ j) else 0| ≤ ε p / 4 := by
  have hm := M_pos p
  have a (z : p.Trial m) (e : q.keep z) :
      |q.expected A z ^ j - CellTable.target p m A z ^ j| ≤
        (j:ℝ) * (2*M p)^j * |q.expected A z - CellTable.target p m A z| := by
    rw [target_eq]
    obtain ⟨l,u⟩ := mean_bounds A z.1
    exact power_difference (large p) (by unfold expected D; positivity) l
      (density_cap A e) (u.trans (by linarith only [hm])) j
  refine le_trans (weighted_term b a (fun _ => by positivity)) ?_
  rw [Avg.cmul]
  refine le_trans (mul_le_mul_of_nonneg_left (f.flat small A) (by positivity)) ?_
  rw [← mul_assoc]
  refine le_trans ?_ (fine kH (lip_le v))
  exact mul_le_mul_of_nonneg_left (delta_fine p) (by unfold load; positivity)

theorem trial_falling (kH : 4 ≤ p.H) (b : Weight w) (v : j ≤ p.H)
    (wide : 2*p.precision ≤ q.key.d) :
    |avg fun z => if q.keep z then
      w z * (q.reduced A j z - q.expected A z ^ j) else 0| ≤ ε p / 4 := by
  have hm := M_pos p
  have d : 0 < q.D := by unfold D; positivity
  have a (z : p.Trial m) (e : q.keep z) :
      |q.reduced A j z - q.expected A z ^ j| ≤
        (j:ℝ)^2 * (2*M p)^j * (1/q.D) :=
    fall_difference _ d (large p) (density_cap A e)
  refine le_trans (weighted_term b a (fun _ => by positivity)) ?_
  rw [Avg.const]
  refine le_trans ?_ (fine kH (power_le v))
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [D,ε,div_pow,one_pow,← pow_mul]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

end Frame
end PolylogExtractors.JointCells

end

/-! ## Actual total variation is the normalized deficit -/

section

open Classical Finset
namespace PolylogExtractors.JointCells.Frame

variable {p : CellCase} {m : Mode} (q : Frame p m)
  (A : Obs p)

/-- Observed hit count minus the target mean for the trial. -/
@[expose] def gap (z : p.Trial m) : ℝ := (q.hits A z:ℝ) - CellTable.target p m A z

theorem gap_score (h : p.u+p.r ≤ p.small) (T : p.Row m → Answer p m → ℝ) :
    TV.score (fair p.k₁) (fair p.k₂) (fun _ _ => 1)
      (fun x y => (p.tag m y,A x y)) (fun x y => q.run (x,y)) T =
      avg (fun z => q.gap A z * T z.1 z.2) / load p := by
  simp only [gap,sub_mul,Avg.sub,q.hits_test h,target_test h,← mul_sub,
    mul_div_cancel_left₀ _ (by unfold load; positivity : load p ≠ 0)]
  rw [← Avg.sub,Avg.product]
  simp only [TV.score,mul_one,mul_assoc,← mul_sum,Bit.fair_avg,row]

theorem deficit_eq (h : p.u+p.r ≤ p.small) :
    deficit A (q.hits A) = avg (fun z => pos (q.gap A z)) / load p := by
  have e := q.hits_test h A (fun _ _ => (1:ℝ))
  simp only [mul_one,Avg.const] at e
  have z : avg (q.gap A) = 0 := by unfold gap; rw [Avg.sub,e,total_mean,sub_self]
  have f : (fun u => CellTable.target p m A u - q.hits A u) = fun u => -q.gap A u := by
    funext u
    rw [gap,neg_sub]
  have r : avg (fun u => -q.gap A u) = 0 := by
    simpa only [avg,sum_neg_distrib,neg_div,neg_eq_zero] using z
  simp_rw [deficit,← show ∀ u, -q.gap A u = CellTable.target p m A u - q.hits A u from
    fun u => (congrFun f u).symm]
  rw [positive_avg _ r,positive_avg _ z]
  simp only [abs_neg]

theorem exact_distance (h : p.u+p.r ≤ p.small) :
    distance (fair p.k₁) (fair p.k₂) (fun _ _ => 1)
      (fun x y => (p.tag m y,A x y)) (fun x y => q.run (x,y)) = deficit A (q.hits A) := by
  rw [q.deficit_eq A h]
  apply le_antisymm
  · obtain ⟨T,b,e⟩ := TV.optimal (fair p.k₁) (fair p.k₂) (fun _ _ => 1)
      (fun x y => (p.tag m y,A x y)) (fun x y => q.run (x,y))
    rw [← e,q.gap_score A h]
    refine div_le_div_of_nonneg_right (Avg.mono fun z => ?_) (by unfold load; positivity)
    rcases le_total 0 (q.gap A z) with a|a
    · exact (mul_le_of_le_one_right a (b _ _).2).trans (le_max_left _ _)
    exact (mul_nonpos_of_nonpos_of_nonneg a (b _ _).1).trans (le_max_right _ _)
  let T := fun r z => flag (q.gap A (r,z))
  have b : ∀ r z, 0 ≤ T r z ∧ T r z ≤ 1 := fun _ _ => flag_mem _
  have t := TV.bounded (p := fair p.k₁) (q := fair p.k₂) (w := fun _ _ => 1)
    (keep := fun x y => (p.tag m y,A x y)) (out := fun x y => q.run (x,y)) b
  rw [q.gap_score A h] at t
  simpa only [T,mul_flag] using t

end PolylogExtractors.JointCells.Frame

end

/-! # Retaining every trial up to twice the reference product size -/

section

open Classical Finset
namespace PolylogExtractors.JointCells.Frame

variable {p : CellCase} {m : Mode} {q : Frame p m}

theorem Fresh.tail (f : q.Fresh) (h : p.u+p.r ≤ p.small) :
    avg (fun z => if q.keep z then (0:ℝ) else 1) ≤ 40 * M p * δ p := by
  let B : Word p.u → Obs p := fun i _ _ => i
  let W := fun i z => |q.expected (B i) z - CellTable.target p m (B i) z|
  have cap (z : p.Trial m) : (if q.keep z then (0:ℝ) else 1) ≤ ∑ i, W i z := by
    refine le_trans ?_ (single_le_sum (f := fun i => W i z)
      (fun _ _ => abs_nonneg _) (mem_univ z.1.2))
    split
    · exact abs_nonneg _
    next hz =>
      have e : q.U < (q.base z).card := lt_of_not_ge hz
      have r : 2*M p ≤ (q.base z).card / q.D := by
        rw [le_div_iff₀ (by unfold D; positivity)]
        exact le_trans (le_of_eq (by rw [dyadic]; ring : 2*M p*q.D = q.U))
          (Nat.cast_le.mpr e.le)
      have hm : 1 ≤ M p := one_le_pow₀ (by norm_num)
      have u := (mean_bounds (B z.1.2) z.1).2
      have d : q.deck (B z.1.2) z = q.base z := by simp [deck,B]
      unfold W
      rw [target_eq,expected,d]
      refine le_trans ?_ (le_abs_self _)
      linarith only [hm,r,u]
  refine (Avg.mono cap).trans ?_
  rw [Avg.sum]
  refine le_trans (sum_le_sum fun i _ => f.flat h (B i)) ?_
  rw [sum_const,card_univ,nsmul_eq_mul,TV.card_real,M,load,pow_add]
  exact le_of_eq (by ring)

theorem discard (A : Obs p) (f : q.Fresh) (h : p.u+p.r ≤ p.small) :
    avg (fun z => if q.keep z then 0 else
      pos (CellTable.target p m A z - q.hits A z)) / load p ≤
        40*M p*δ p*M p := by
  have hm : 0 ≤ M p := by unfold M; positivity
  have hl : 1 ≤ load p := one_le_pow₀ (by norm_num)
  apply (div_le_iff₀ (zero_lt_one.trans_le hl)).mpr
  refine le_trans ?_ (le_mul_of_one_le_right (by unfold δ; positivity) hl)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (f.tail h) hm)
  rw [← Avg.mulc]
  refine Avg.mono fun z => ?_
  split
  · simp
  rw [one_mul,pos,target_eq]
  exact max_le ((sub_le_self _ (Nat.cast_nonneg _)).trans (mean_bounds _ _).2) hm

end PolylogExtractors.JointCells.Frame

end

/-! ## The flat-input cell law for a deterministic program -/

section

open Classical
namespace PolylogExtractors.JointCells.Frame

variable {p : CellCase} {m : Mode} {q : Frame p m} {A : Obs p}

theorem all_terms {X : Type} [Fintype X] {e : ℝ} (P : X → Prop)
    (w a b c d : X → ℝ) (he : 0 ≤ e)
    (ab : |avg fun z => if P z then w z * (a z - b z) else 0| ≤ e/4)
    (bc : |avg fun z => if P z then w z * (b z - c z) else 0| ≤ e/4)
    (cd : |avg fun z => if P z then w z * (c z - d z) else 0| ≤ e/4) :
    |avg fun z => if P z then w z * (a z - d z) else 0| ≤ e := by
  have eq (z) : (if P z then w z * (a z - d z) else 0) =
      (if P z then w z * (a z - b z) else 0) +
      (if P z then w z * (b z - c z) else 0) +
      (if P z then w z * (c z - d z) else 0) := by
    split <;> ring
  simp_rw [eq,Avg.add]
  rw [abs_le] at ab bc cd ⊢
  constructor <;> linarith

theorem law_of_increments (kH : 4 ≤ p.H) (small : p.u+p.r ≤ p.small)
    (wide : 2*p.precision ≤ q.key.d) (f : q.Fresh)
    (step : ∀ {j : ℕ} {w : p.Row m → ℝ}, Weight w → ∀ k : Fin (j+1), j+1 ≤ p.H →
      |avg (q.stage A w (j+1) (k.val+1)) - avg (q.stage A w (j+1) k.val)| ≤ ε p ^ 2) :
    Law p m A (q.hits A) q.keep := by
  have mp := M_pos p
  have e : 0 ≤ ε p := by unfold ε; positivity
  have b : 40*M p*δ p*M p ≤ ε p := by
    rw [mul_right_comm (40*M p), mul_assoc 40, ← pow_two]
    refine le_trans (mul_le_mul_of_nonneg_left (delta_fine p) (by positivity)) ?_
    exact (fine kH (level_le p)).trans (by linarith)
  refine ⟨(f.tail small).trans ?_,(discard A f small).trans b,?_⟩
  · exact (le_mul_of_one_le_right (by unfold δ; positivity) (M_ge p)).trans b
  intro j v w u
  apply all_terms q.keep (fun z => w z.1) (fun z => ((q.hits A z).descFactorial j:ℝ))
    (q.reduced A j) (fun z => q.expected A z ^ j)
    (fun z => CellTable.target p m A z ^ j) e
  · refine le_trans ?_ (fine kH (order_le v))
    refine hybrid_bound (j:=j) (q.stage A w j) ?_ ?_
    · intro z
      by_cases c : q.keep z <;> simp [stage,Ordered.finish,Ordered.start,c,hits,reduced,mul_sub]
    intro t a
    cases j with
    | zero => omega
    | succ i => exact step (j:=i) u ⟨t,a⟩ v
  · exact trial_falling (q:=q) (A:=A) (w:=fun z => w z.1) kH (fun z => u z.1) v wide
  exact trial_powers (A:=A) (w:=fun z => w z.1) kH small f (fun z => u z.1) v

theorem Ready.law (h : q.Ready) (wide : 2*p.precision ≤ q.key.d) (f : q.Fresh)
    (o : Observed A p.ρ) : Law p m A (q.hits A) q.keep := by
  refine law_of_increments (A:=A) h.kH h.small wide f ?_
  intro j w hw k v
  exact h.increment o hw k v

theorem Ready.represents (h : q.Ready) (wide : 2*p.precision ≤ q.key.d)
    (f : q.Fresh) (o : Observed A p.ρ) :
    Represents p m A (distance (fair p.k₁) (fair p.k₂) (fun _ _ => 1)
      (fun x y => (p.tag m y,A x y)) (fun x y => q.run (x,y))) :=
  ⟨_,_,h.law wide f o, q.exact_distance A h.small⟩

end PolylogExtractors.JointCells.Frame

end

/-! ## Exposing both short labels with the observation retained -/

section

open Classical
namespace PolylogExtractors.JointCells
variable {s e g n m d f u r : ℕ}

theorem unit_avg {X : Type} [Fintype X] [Nonempty X]
    {T : X → ℝ} (b : ∀ z, 0 ≤ T z ∧ T z ≤ 1) : 0 ≤ avg T ∧ avg T ≤ 1 :=
  ⟨Avg.nonneg fun z => (b z).1, Avg.le fun z => (b z).2⟩

theorem exchange {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    (F : X → Y → Z → W → ℝ) :
    (avg fun a => avg fun b => avg fun x => avg (F a b x)) =
      avg (fun x => avg fun y => avg fun a => avg fun b => F a b x y) := by
  have h := Avg.interchange (fun i : X × Y => fun j : Z × W => F i.1 i.2 j.1 j.2)
  simpa only [Avg.product] using h

theorem inside {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    (F : X → Y → Z → W → ℝ) :
    (avg fun a => avg fun b => avg fun x => avg (F a b x)) =
      avg (fun a => avg fun b => avg fun y => avg fun x => F a b x y) :=
  Avg.cong fun _ => Avg.cong fun _ => Avg.interchange _

namespace Side

variable {X : Side n s e g d} {Y : Side m s e g f}

theorem both (l : X.Good u r) (h : Y.Good u r) (A : Word n → Word m → Word u)
    (T : Word s → Word g → Word g → Word u → ℝ)
    (t : ∀ a c b i, 0 ≤ T a c b i ∧ T a c b i ≤ 1) :
    (avg fun a => avg fun x => avg fun y => T a (X.label a x) (Y.label a y) (A x y)) ≤
      (avg fun a => avg fun x => avg fun y => avg fun b => avg fun c => T a c b (A x y)) +
        4*(1/(2:ℝ)^r) := by
  have one := l.first A (fun a c y i => T a c (Y.label a y) i)
    (fun a c y i => t _ _ _ _)
  have two := h.first (fun y x => A x y) (fun a b _ i => avg fun c => T a c b i)
    (fun a b _ i => unit_avg fun c => t _ _ _ _)
  have swap (F : Word s → Word m → Word n → ℝ) :
      (avg fun a => avg fun y => avg (F a y)) =
        avg fun a => avg fun x => avg fun y => F a y x := Avg.cong fun _ => Avg.interchange _
  rw [swap,swap (fun a y x => avg fun b => avg fun c => T a c b (A x y))] at two
  linarith only [one,two]

end Side
end PolylogExtractors.JointCells

end

/-! ## Replacing both tails of a numerical pair -/

section

open Classical
namespace PolylogExtractors.JointCells.Side

variable {s e g n m d f u r : ℕ}
  {X : Side n s e g d} {Y : Side m s e g f}

theorem pair_tails (l : X.Good u r) (h : Y.Good u r) (A : Word n → Word m → Word u)
    (T : Word s → Word e → Word g → Word g → Word d → Word f → Word u → ℝ)
    (t : ∀ a b c v z w i, 0 ≤ T a b c v z w i ∧ T a b c v z w i ≤ 1) :
    (avg fun a => avg fun b => avg fun x => avg fun y =>
      T a b (X.label a x) (Y.label a y)
        (X.tail b (Y.label a y) x) (Y.tail b (X.label a x) y) (A x y)) ≤
      (avg fun a => avg fun b => avg fun x => avg fun y =>
        avg fun w => avg fun z => T a b (X.label a x) (Y.label a y) z w (A x y)) +
        12*(1/(2:ℝ)^r) := by
  obtain ⟨k,kh,q⟩ := h.1
  obtain ⟨k',k'h,q'⟩ := l.1
  have one := l.2 q (by omega) (fun _ => Equiv.refl _) A
    (fun a c y i b z => T a b c (Y.label a y) z (Y.tail b c y) i)
    (fun _ _ _ _ _ _ => t _ _ _ _ _ _ _)
  have two := h.2 q' (by omega) (fun _ => Equiv.refl _) (fun y x => A x y)
    (fun a v x i b w => avg fun z => T a b (X.label a x) v z w i)
    (fun _ _ _ _ _ _ => unit_avg fun _ => t _ _ _ _ _ _ _)
  rw [inside,inside (fun a b y x => avg fun w => avg fun z =>
    T a b (X.label a x) (Y.label a y) z w (A x y))] at two
  refine one.trans ?_
  simp only [Equiv.refl_apply] at two
  linarith only [two]

theorem pair (l : X.Good u r) (h : Y.Good u r) (A : Word n → Word m → Word u)
    (T : Word s → Word e → Word g → Word g → Word d → Word f → Word u → ℝ)
    (t : ∀ a b c v z w i, 0 ≤ T a b c v z w i ∧ T a b c v z w i ≤ 1) :
    (avg fun a => avg fun b => avg fun x => avg fun y =>
      T a b (X.label a x) (Y.label a y)
        (X.tail b (Y.label a y) x) (Y.tail b (X.label a x) y) (A x y)) ≤
      (avg fun x => avg fun y => avg fun a => avg fun b => avg fun v => avg fun c =>
        avg fun w => avg fun z => T a b c v z w (A x y)) + 20*(1/(2:ℝ)^r) := by
  have z := led fun b => both l h A (fun a c v i => avg fun w => avg fun z => T a b c v z w i)
    (fun _ _ _ _ => unit_avg fun _ => unit_avg fun _ => t _ _ _ _ _ _ _)
  rw [Avg.interchange,Avg.interchange (fun b a => avg fun x => avg fun y =>
      avg fun v => avg fun c => avg fun w => avg fun z => T a b c v z w (A x y))] at z
  rw [exchange (fun a b x y =>
      avg fun v => avg fun c => avg fun w => avg fun z => T a b c v z w (A x y))] at z
  exact (pair_tails l h A T t).trans (by linarith only [z,show 0 ≤ 1/(2:ℝ)^r by positivity])

end PolylogExtractors.JointCells.Side

end

/-! ## Pair construction on every product of flat supports -/

section

open Classical
namespace PolylogExtractors.JointCells.PairBox

variable {p : CellCase} (q : PairBox p)
  (X : Word p.k₁ ↪ Word p.n) (Y : Word p.k₂ ↪ Word p.n)

theorem pair_fresh : (q.frame X Y).Fresh := by
  intro A T bound
  let U := fun σ : Word q.s => fun τ : Word q.e => fun c v z w i =>
    T (0,i) (packPair q.len (Fin.append σ τ,v,c,w,z))
  have compare := Side.pair (q.first X) (q.second Y) A U
    (fun _ _ _ _ _ _ _ => bound _ _)
  have tag (y) : p.tag .pair y = 0 := by
    funext i
    exact Fin.elim0 i
  have eval (σ : Word q.s) (τ : Word q.e) (x y) :
      (q.frame X Y).out (Fin.append σ τ) (x,y) =
        packPair q.len (Fin.append σ τ,q.L σ (Y y),q.L σ (X x),
          q.S τ (q.L σ (X x)) (Y y),q.R τ (q.L σ (Y y)) (X x)) := by
    change q.atKey (Fin.append σ τ) (X x) (Y y) = _
    have e : Stagger.pieces q.s q.e (Fin.append σ τ) = (σ,τ) :=
      (Stagger.pieces q.s q.e).apply_symm_apply (σ,τ)
    simp only [atKey,e]
  change (avg fun s : Word (q.s+q.e) => avg fun x => avg fun y =>
      T (p.tag .pair y,A x y) ((q.frame X Y).out s (x,y))) ≤ _
  rw [key_avg]
  simp only [pack_pair_avg q.len,tag,eval]
  exact compare

theorem works : Works p .pair q.run := by
  intro X Y A h
  constructor
  · have e := (q.ready X Y).represents q.pay.precision (q.pair_fresh X Y) h
    simp only [q.output] at e
    exact e
  rintro ⟨⟩

end PolylogExtractors.JointCells.PairBox

end

/-! ## Product fibers for a numerical sum with the other support index fixed -/

section

open Classical Finset
namespace PolylogExtractors.JointCells.SumRead

variable {p : CellCase} (q : SumRead p)
  (X : Word p.k₁ ↪ Word p.n) (Y : Word p.k₂ ↪ Word p.n)

theorem same (z : Word (q.s+q.e)) (x y x' : Word p.n) :
    let σ := (Stagger.pieces q.s q.e z).1
    let τ := (Stagger.pieces q.s q.e z).2
    let k := q.L σ x + q.L σ y
    q.atKey z (x'+y) = q.atKey z (x+y) ↔
      q.L σ x' = q.L σ x ∧ q.R τ k x' = q.R τ k x := by
  intro σ τ k
  simp only [atKey,(packSum q.len).injective.eq_iff,Prod.ext_iff,true_and,q.addL,q.addR,
    add_left_inj]
  unfold k σ τ
  by_cases h : q.L (Stagger.pieces q.s q.e z).1 x' = q.L (Stagger.pieces q.s q.e z).1 x <;>
    simp [h]

/-- Frame for sums with a disclosed second index and additive seed-dependent reads. -/
@[expose] def frame : Frame p .sum where
  key := request p p.n (q.s+q.e)
  X := X
  Y := Y
  G := q.G
  out z w := q.atKey z (X w.1 + Y w.2)
  index v := ((packSum q.len).symm v).1
  index_out z w := by simp only [atKey,Equiv.symm_apply_apply]
  g := q.g
  left z x := q.L (Stagger.pieces q.s q.e z).1 (X x)
  right z y := q.L (Stagger.pieces q.s q.e z).1 (Y y)
  fst z c x :=
    let σ := (Stagger.pieces q.s q.e z).1
    let τ := (Stagger.pieces q.s q.e z).2
    let k := q.L σ (X x) + c
    univ.filter fun u => q.L σ (X u) = q.L σ (X x) ∧ q.R τ k (X u) = q.R τ k (X x)
  snd _ _ y := {y}
  fibers := by
    intro s x y x' y'
    simp only [mem_filter,mem_univ,true_and,mem_singleton,CellCase.tag]
    constructor
    · rintro ⟨h,e⟩
      change y' = y at h
      subst y'
      exact ⟨(q.same s (X x) (Y y) (X x')).mp e, rfl⟩
    rintro ⟨h,e⟩
    subst y'
    exact ⟨rfl,(q.same s (X x) (Y y) (X x')).mpr h⟩
  separate := by
    intro x y x' y' e h
    change y' = y at e
    subst y'
    change X x' + Y y = X x + Y y at h
    rw [add_left_inj] at h
    exact Prod.ext (X.injective h) rfl

end PolylogExtractors.JointCells.SumRead

namespace PolylogExtractors.JointCells.SumBox

variable {p : CellCase} (q : SumBox p)
  (X : Word p.k₁ ↪ Word p.n) (Y : Word p.k₂ ↪ Word p.n)

theorem ready : (q.frame X Y).Ready :=
  ⟨q.pay.joint,q.pay.levels.trans (Nat.le_add_left _ _),rfl,le_rfl,q.pay.reserve,
    q.pay.cap,q.pay.four,(Nat.le_mul_of_pos_left _
      (by decide : 0 < 2)).trans q.pay.precision,le_rfl⟩

end PolylogExtractors.JointCells.SumBox

end

/-! ## A numerical sum with the second support index disclosed -/

section

open Classical
namespace PolylogExtractors.JointCells.Side

variable {s e g n m d u r : ℕ}
  {X : Side n s e g d} {Y : Word s → Word m → Word g}

theorem sum (l : X.Good u r) {k : ℕ} (h : uniformError Y k r) (hk : k ≤ m)
    (A : Word n → Word m → Word u)
    (T : Word s → Word e → Word g → Word d → Word m → Word u → ℝ)
    (t : ∀ a b c z y i, 0 ≤ T a b c z y i ∧ T a b c z y i ≤ 1) :
    (avg fun a => avg fun b => avg fun x => avg fun y =>
      T a b (X.label a x) (X.tail b (X.label a x + Y a y) x) y (A x y)) ≤
      (avg fun x => avg fun y => avg fun a => avg fun b => avg fun c =>
        avg fun z => T a b c z y (A x y)) + 20*(1/(2:ℝ)^r) := by
  have one := l.2 h hk (fun x => Equiv.addLeft x) A (fun a c y i b z => T a b c z y i)
    (fun _ _ _ _ _ _ => t _ _ _ _ _ _)
  have two := led fun b => l.first A (fun a c y i => avg fun z => T a b c z y i)
    (fun _ _ _ _ => unit_avg fun _ => t _ _ _ _ _ _)
  rw [Avg.interchange,Avg.interchange (fun b a => avg fun x => avg fun y =>
      avg fun c => avg fun z => T a b c z y (A x y))] at two
  rw [exchange (fun a b x y => avg fun c => avg fun z => T a b c z y (A x y))] at two
  exact one.trans (by linarith only [two,show 0 ≤ 1/(2:ℝ)^r by positivity])

end PolylogExtractors.JointCells.Side

end

/-! ## Translating a sum output after disclosure of the other summand -/

section

open Classical
namespace PolylogExtractors.JointCells.SumRead

variable {p : CellCase} (q : SumRead p)
  (X : Word p.k₁ ↪ Word p.n) (Y : Word p.k₂ ↪ Word p.n)

/-- Add the disclosed summand's label and tail contributions while preserving the seed. -/
@[expose] def translated (σ : Word q.s) (τ : Word q.e) (c : Word q.g) (z : Word q.a)
    (y : Word p.n) : Answer p .sum :=
  let k := c + q.L σ y
  packSum q.len (Fin.append σ τ,k,z + q.R τ k y)

theorem translation (σ : Word q.s) (τ : Word q.e) (x y : Word p.n) :
    q.atKey (Fin.append σ τ) (x+y) = q.translated σ τ (q.L σ x)
      (q.R τ (q.L σ x + q.L σ y) x) y := by
  have e : Stagger.pieces q.s q.e (Fin.append σ τ) = (σ,τ) :=
    (Stagger.pieces q.s q.e).apply_symm_apply (σ,τ)
  simp only [atKey,e,translated,q.addL,q.addR]

theorem uniform_translation (F : Answer p .sum → ℝ) (y : Word p.n) :
    avg F = avg fun σ => avg fun τ => avg fun c => avg fun z => F (q.translated σ τ c z y) := by
  rw [pack_sum_avg q.len F]
  refine Avg.cong fun σ => Avg.cong fun τ => ?_
  rw [← Avg.reindex (Equiv.addRight (q.L σ y))]
  exact Avg.cong fun c => (Avg.reindex (Equiv.addRight (q.R τ (c + q.L σ y) y))
    (fun z => F (packSum q.len (Fin.append σ τ,c + q.L σ y,z)))).symm

theorem sum_fresh : (q.frame X Y).Fresh := by
  intro A T bound
  let U := fun σ τ c z y i => T (p.tag .sum y,i) (q.translated σ τ c z (Y y))
  have hk : p.small/4 ≤ p.k₂ := by unfold Context.small;omega
  have compare := Side.sum (q.first X) (q.second Y) hk A U (fun _ _ _ _ _ _ => bound _ _)
  change (avg fun s : Word (q.s+q.e) => avg fun x => avg fun y =>
      T (p.tag .sum y,A x y) (q.atKey s (X x + Y y))) ≤ _
  rw [key_avg]
  have eq (x y) := q.uniform_translation (T (p.tag .sum y,A x y)) (Y y)
  simp only [eq,translation]
  exact compare

end PolylogExtractors.JointCells.SumRead

end
