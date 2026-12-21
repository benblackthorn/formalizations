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

abbrev fstAt (s : q.Key) (z : Point p) := q.fst s (q.right s z.2) z.1
abbrev sndAt (s : q.Key) (z : Point p) := q.snd s (q.left s z.1) z.2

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
