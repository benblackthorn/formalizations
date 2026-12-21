module

public import PEDenseUsable

public section
noncomputable section

/-! # Lower and upper words in a quadratic extension -/

section

namespace PolylogExtractors.Dense.Binary
open Polynomial Tower Finset Classical

namespace Usable

variable {X : Type} {n : X → ℕ} {v : X → ℕ → ℕ} {T : X → View}
  {a b : (x : X) → (T x).E}
  (h : Usable n v T)
include h

theorem merge (ha : Eval n v T (fun x => (a x).re)) (hb : Eval n v T (fun x => (a x).im)) :
    Eval n v (fun x => (T x).extend) a :=
  Program.concat (x:=fun x => (T x).coord (a x).re) (y:=fun x => (T x).coord (a x).im) ha hb h.len

theorem low (ha : Eval n v (fun x => (T x).extend) a) : Eval n v T (fun x => (a x).re) := by
  refine (Program.extract (a:=fun x => (T x).extend.coord (a x)) ha h.len (.const 0)).agree ?_
  intro x
  exact congrArg number (MultiShift.left_half ((T x).coord (a x).re) ((T x).coord (a x).im))

theorem high (ha : Eval n v (fun x => (T x).extend) a) : Eval n v T (fun x => (a x).im) := by
  refine (Program.extract (a:=fun x => (T x).extend.coord (a x)) ha h.len h.len).agree ?_
  intro x
  exact congrArg number (MultiShift.right_half ((T x).coord (a x).re) ((T x).coord (a x).im))

theorem shifted : Eval n v (fun x => (T x).extend) (fun x => (T x).extend.c) :=
  h.merge (a:=fun x => (T x).extend.c) zero h.shift

theorem root_extended {r : X → ℕ} (hr : Program n v r) :
    Eval n v (fun x => (T x).extend) (fun x => (T x).extend.θ ^ r x) := by
  refine h.merge (a:=fun x => (T x).extend.θ ^ r x) ?_ ?_
  · refine congr (h.root hr) fun x => ?_
    change _ = ((algebraMap (T x).F (T x).E (T x).θ)^r x).re
    rw [← map_pow];rfl
  · refine congr zero fun x => ?_
    change _ = ((algebraMap (T x).F (T x).E (T x).θ)^r x).im
    rw [← map_pow];rfl

end Usable

end PolylogExtractors.Dense.Binary

end

/-! ## Uniform evaluation through any fixed tower height -/

section

namespace PolylogExtractors.Dense.Binary
open Tower

namespace Usable

variable {X : Type} {n : X → ℕ} {v : X → ℕ → ℕ} {T : X → View}
  {a b : (x : X) → (T x).E}
  (h : Usable n v T)
include h

theorem mul_extended (ha : Eval n v (fun x => (T x).extend) a)
    (hb : Eval n v (fun x => (T x).extend) b) :
    Eval n v (fun x => (T x).extend) (fun x => a x*b x) := by
  have u := h.low ha
  have w := h.high ha
  have r := h.low hb
  have s := h.high hb
  refine h.merge (a:=fun x => a x*b x) ?_ ?_
  · exact h.add (h.mul u r) (h.mul (h.mul h.shift w) s)
  exact congr (h.add (h.add (h.mul u s) (h.mul w r)) (h.mul w s))
    fun x => ((T x).mul_im (a x) (b x)).symm

theorem inv_extended (ha : Eval n v (fun x => (T x).extend) a) :
    Eval n v (fun x => (T x).extend) (fun x => (a x)⁻¹) := by
  have u := h.low ha
  have w := h.high ha
  have d : Eval n v T (fun x => ((T x).denom (a x))⁻¹) :=
    h.inv (h.add (h.add (h.mul u u) (h.mul u w)) (h.mul (h.mul h.shift w) w))
  refine h.merge (a:=fun x => (a x)⁻¹) ?_ ?_
  · exact congr (h.mul d (h.add u w)) fun x => ((T x).inv_re (a x)).symm
  exact congr (h.mul d w) fun x => ((T x).inv_im (a x)).symm

theorem extend : Usable n v (fun x => (T x).extend) :=
  ⟨h.len.add h.len,h.shifted,h.root_extended,h.mul_extended,h.inv_extended⟩

omit h in
theorem lift {j : X → ℕ} (s : Small n v (fun x => q (j x))) (r : ℕ) :
    Usable n v (fun x => tower (j x) r) := by
  induction r with
  | zero => exact initial s
  | succ _ ih => exact ih.extend

end Usable

end PolylogExtractors.Dense.Binary

end

/-! ## Selecting the least admissible degree at bounded height -/

section

namespace PolylogExtractors.Dense.Binary
open Tower

@[expose] def scaleUp (n r : ℕ) := (n + (2^(r+1)-1))/2^(r+1)

theorem scaleUp_le {n r k : ℕ} : scaleUp n r ≤ k ↔ n ≤ 2^(r+1)*k := by
  unfold scaleUp
  have h : 0 < 2^(r+1) := by positivity
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul h, Nat.succ_mul,mul_comm k]
  omega

@[expose] def candidate (n r : ℕ) := tower (level (scaleUp n r)) r

theorem candidate_le {n r j : ℕ} :
    (candidate n r).len ≤ 2^(r+1)*3^j ↔ n ≤ 2^(r+1)*3^j := by
  rw [candidate,tower_len,deg,q,← mul_assoc,← pow_succ, mul_le_mul_iff_right₀ (by positivity),
    Nat.pow_le_pow_iff_right (by decide),level,Nat.clog_le_iff_le_pow (by decide),scaleUp_le]

theorem candidate_large (n r : ℕ) : n ≤ (candidate n r).len := by
  have e : (candidate n r).len = 2^(r+1)*3^level (scaleUp n r) := by
    rw [candidate,tower_len,deg,q,← mul_assoc,pow_succ]
  rw [e,← candidate_le]
  exact e.le

@[expose] def shorter (a b : View) : View := if a.len ≤ b.len then a else b

theorem shorter_len (a b : View) : (shorter a b).len = min a.len b.len := by
  unfold shorter
  split <;> simp_all
  omega

@[expose] def menu (n : ℕ) : ℕ → View
  | 0 => candidate n 0
  | r+1 => shorter (menu n r) (candidate n (r+1))

theorem menu_large (n r : ℕ) : n ≤ (menu n r).len := by
  induction r with
  | zero => exact candidate_large _ _
  | succ r ih => rw [menu,shorter_len]; exact le_min ih (candidate_large _ _)

theorem menu_le {n r a j : ℕ} (ha : a ≤ r) (hn : n ≤ 2^(a+1)*3^j) :
    (menu n r).len ≤ 2^(a+1)*3^j := by
  induction r with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact candidate_le.mpr hn
  | succ r ih =>
    rw [menu,shorter_len]
    by_cases h : a ≤ r
    · exact min_le_of_left_le (ih h)
    obtain rfl : a = r+1 := by omega
    exact min_le_of_right_le (candidate_le.mpr hn)

private theorem tower_basis (j r : ℕ) : Coordinates.towerBasis j r (tower j r) := by
  induction r with
  | zero =>
    rw [tower, Coordinates.towerBasis]
    exact ⟨rfl, rfl, rfl, Tower.top j, fun x => Tower.expand (j := j) x⟩
  | succ r ih =>
    let u := tower j r
    rw [tower, Coordinates.towerBasis]
    refine ⟨u, ih, rfl, rfl, fun x y => (⟨x,y⟩ : u.E), rfl, rfl, fun _ _ => rfl, ?_⟩
    intro x y a b
    exact congrArg (fun z : u.F => (⟨x*a + u.c*y*b,z⟩ : u.E)) (u.mul_im ⟨x,y⟩ ⟨a,b⟩)

private theorem menu_basis (n R : ℕ) :
    ∃ r j : ℕ, r ≤ R ∧ Coordinates.towerBasis j r (menu n R) := by
  induction R with
  | zero => exact ⟨0, level (scaleUp n 0), le_rfl, tower_basis _ _⟩
  | succ R ih =>
    rw [menu, shorter]
    split
    · obtain ⟨r,j,hr,h⟩ := ih
      exact ⟨r,j,hr.trans (Nat.le_succ _),h⟩
    · exact ⟨R+1, level (scaleUp n (R+1)), le_rfl, tower_basis _ _⟩

/-- The field chosen for the reciprocal seed has the stated coordinates at every length. -/
theorem menu_least_tower (R : ℕ) : Coordinates.leastTower (fun n => menu n R) :=
  ⟨fun n => menu_large n R, R, fun n => ⟨menu_basis n R, fun _ _ hr hn => menu_le hr hn⟩⟩

theorem menu_width (n r : ℕ) : n ≤ 2^r*(menu n r).width := by
  have hc (j : ℕ) : n ≤ 2^j*(candidate n j).width := by
    have h := candidate_large n j
    rwa [candidate,tower_len,← tower_width _ j] at h
  induction r with
  | zero => exact hc _
  | succ r ih =>
    rw [menu,shorter]
    split
    · exact ih.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
    · exact hc _

end PolylogExtractors.Dense.Binary

end

/-! ## Using one program for the least degree -/

section

namespace PolylogExtractors.Dense.Binary
open Tower

namespace View

theorem read_code (T : View) (x : T.F) : T.read (T.code x) = x := by
  rw [read,code,Place.word_number,LinearEquiv.symm_apply_apply]

end View

namespace Usable

variable {X : Type} {n : X → ℕ} {v : X → ℕ → ℕ} {S T : X → View}
  {r : X → ℕ}

theorem read (H : Usable n v T) (hp : Program n v r) :
    Eval n v T (fun x => (T x).read (r x)) := by
  refine (hp.mod H.len.shift).agree fun x => ?_
  simp only [View.code, View.read, LinearEquiv.apply_symm_apply, Place.number_word]

theorem branch (h : Usable n v S) (e : Usable n v T) (f : X → View → ℕ)
    (h₁ : Program n v (fun x => f x (S x))) (h₂ : Program n v (fun x => f x (T x))) :
    Program n v (fun x => f x (shorter (S x) (T x))) := by
  refine (h.len.p.chooseLE e.len.p h₁ h₂).agree fun x => ?_
  unfold shorter
  split <;> rfl

theorem mergeMenu (h : Usable n v S) (e : Usable n v T) :
    Usable n v (fun x => shorter (S x) (T x)) := by
  refine ⟨(h.len.minVal e.len).agree (fun _ => (shorter_len _ _).symm),
    h.branch e (fun _ U => U.code U.c) h.shift e.shift, ?_, ?_, ?_⟩
  · intro d hd
    exact h.branch e (fun x U => U.code (U.θ ^ d x)) (h.root hd) (e.root hd)
  · intro a b ha hb
    let U := fun x => shorter (S x) (T x)
    exact (h.branch e (fun x V => V.code
      (V.read ((U x).code (a x)) * V.read ((U x).code (b x))))
      (h.mul (h.read ha) (h.read hb)) (e.mul (e.read ha) (e.read hb))).agree
        fun x => by simp only [U, View.read_code]
  · intro a ha
    let U := fun x => shorter (S x) (T x)
    exact (h.branch e (fun x V => V.code (V.read ((U x).code (a x)))⁻¹)
      (h.inv (h.read ha)) (e.inv (e.read ha))).agree
        fun x => by simp only [U, View.read_code]

theorem option (s : Small n v r) (b : ℕ) :
    Usable n v (fun x => candidate (r x) b) :=
  lift (((s.add (.const (2^(b+1)-1))).div (.const (2^(b+1)))).qLevel) b

theorem select (s : Small n v r) (b : ℕ) :
    Usable n v (fun x => menu (r x) b) := by
  induction b with
  | zero => exact option s 0
  | succ b ih => exact ih.mergeMenu (option s (b+1))

end Usable

end PolylogExtractors.Dense.Binary

end

/-! ## Two close powers of different primes -/

section

namespace PolylogExtractors.Dense.Binary

private def third (i : ℕ) := 3^Nat.log 3 (2^i)
private def bin (G i : ℕ) := G*2^i/third i

private theorem near {G i j : ℕ} (he : bin G i = bin G j) :
    G*2^i*third j ≤ (G+1)*2^j*third i := by
  have hi : 0 < third i := by unfold third; positivity
  have h₁ : G*2^i < (bin G i+1)*third i :=
    (Nat.div_lt_iff_lt_mul hi).mp (Nat.lt_succ_self _)
  have h₂ : bin G j * third j ≤ G*2^j := Nat.div_mul_le_self _ _
  have h₃ : third j ≤ 2^j := Nat.pow_log_le_self _ (by positivity)
  rw [he] at h₁
  nlinarith [Nat.mul_le_mul_right (third j) h₁.le,Nat.mul_le_mul_right (third i) h₂,
    Nat.mul_le_mul_right (third i) h₃]

private theorem same (G : ℕ) (hG : 1 ≤ G) : ∃ i j : ℕ, i<j ∧ bin G i = bin G j := by
  have hn (i : ℕ) : bin G i < 3*G := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (2^i)
    rw [pow_succ] at h
    rw [bin,Nat.div_lt_iff_lt_mul (by unfold third;positivity)]
    exact (Nat.mul_lt_mul_of_pos_left h hG).trans_eq (by unfold third;ring)
  let f : Fin (3*G+1) → Fin (3*G) := fun i => ⟨_,hn i⟩
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have eq : bin G i = bin G j := congrArg Fin.val he
  exact hij.lt_or_gt.elim (fun h => ⟨i,j,h,eq⟩) fun h => ⟨j,i,h,eq.symm⟩

theorem close_powers (G : ℕ) (hG : 1 ≤ G) : ∃ a b : ℕ, 2^a ≠ 3^b ∧
    G*2^a ≤ (G+1)*3^b ∧ G*3^b ≤ (G+1)*2^a := by
  obtain ⟨i,j,hij,he⟩ := same G hG
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hij.le
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le
    (Nat.log_mono_right (b:=3) (Nat.pow_le_pow_right (by decide : 0<2) hij.le))
  have e₁ := near he
  have e₂ := near he.symm
  have h : third j = third i * 3^b := by rw [third,hb,pow_add];rfl
  rw [h,ha,pow_add] at e₁ e₂
  refine ⟨a,b,?_,?_,?_⟩
  · intro e
    have hu : Even (2^a) := (even_two.pow_of_ne_zero (by omega : a ≠ 0))
    have hv : Odd ((3:ℕ)^b) := Odd.pow (by decide : Odd 3)
    exact (Nat.not_even_iff_odd.mpr hv) (e ▸ hu)
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^i*third i by unfold third;positivity)
    linarith
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^i*third i by unfold third;positivity)
    linarith

end PolylogExtractors.Dense.Binary

end

/-! ## An elementary covering by short geometric progressions -/

section

namespace PolylogExtractors.Dense.Binary
open Classical

variable {A B G n t : ℕ}

private theorem stretch (hp : 0 < A) (h : A < B) : 3*A^(2*A) ≤ B^(2*A) := by
  have grow (j : ℕ) : (A+j)*A^j ≤ A*B^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have e : (A+(j+1))*A ≤ (A+j)*B := by
        nlinarith [Nat.mul_le_mul_left (A+j) h]
      rw [pow_succ,pow_succ]
      calc
        _ = ((A+(j+1))*A)*A^j := by ring
        _ ≤ ((A+j)*B)*A^j := Nat.mul_le_mul_right _ e
        _ = ((A+j)*A^j)*B := by ring
        _ ≤ A*B^j*B := Nat.mul_le_mul_right _ ih
        _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left (by linarith [grow (2*A)] : A*(3*A^(2*A)) ≤ A*B^(2*A)) hp

private theorem bracket {r : ℕ} (hr : 0 < r) (hn : r ≤ n) :
    ∃ j : ℕ, r*3^j ≤ n ∧ n ≤ r*3^(j+1) := by
  let j := Nat.log 3 (n/r)
  have e : n/r ≠ 0 := (Nat.div_pos hn hr).ne'
  exact ⟨j,(mul_comm _ _).le.trans ((Nat.le_div_iff_mul_le hr).mp (Nat.pow_log_le_self 3 e)),
    (Nat.div_lt_iff_lt_mul hr |>.mp
      (Nat.lt_pow_succ_log_self (by decide : 1 < 3) _)).le.trans_eq (mul_comm ..)⟩

theorem progression (hp : 0 < A) (h : A < B) (hg : G*B ≤ (G+1)*A)
    (hn : 2*A^(2*A) ≤ n) : ∃ j i : ℕ, i ≤ 2*A ∧
    n ≤ 2*3^j*A^(2*A-i)*B^i ∧ G*(2*3^j*A^(2*A-i)*B^i) ≤ (G+1)*n := by
  obtain ⟨j,hj,hb⟩ := bracket (by positivity) hn
  let f (i : ℕ) := 2*3^j*A^(2*A-i)*B^i
  have start : f 0 ≤ n := by unfold f; simp only [tsub_zero,pow_zero,mul_one];linarith
  have stop : n ≤ f (2*A) := by
    rw [pow_succ] at hb
    unfold f
    rw [tsub_self,pow_zero,mul_one]
    linarith [Nat.mul_le_mul_left (2*3^j) (stretch hp h)]
  have ex : ∃ i, n ≤ f i := ⟨_,stop⟩
  let i := Nat.find ex
  have hi : i ≤ 2*A := Nat.find_min' ex stop
  refine ⟨j,i,hi,Nat.find_spec ex,?_⟩
  change G * f i ≤ _
  by_cases e : i = 0
  · rw [e]
    exact Nat.mul_le_mul (by omega) start
  have prev : f (i-1) ≤ n := le_of_not_ge (Nat.find_min ex (by change i-1 < i;omega))
  have step : G*f i ≤ (G+1)*f (i-1) := by
    unfold f
    rw [show 2*A-(i-1) = 2*A-i+1 by omega,pow_succ,
      show B^i = B^(i-1)*B by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    linarith [Nat.mul_le_mul_left (2*3^j*A^(2*A-i)*B^(i-1)) hg]
  exact step.trans (Nat.mul_le_mul_left _ prev)

end PolylogExtractors.Dense.Binary

end

/-! ## Near-square input dimensions and bounded field heights -/

section

namespace PolylogExtractors.Dense.Binary
open Tower

/-- A fixed number of quadratic levels suffices above a constant dimension.
The uniform programs do not require a witness for density on the circle. -/
theorem lengths (G : ℕ) (hG : 1 ≤ G) : ∃ r n₀ : ℕ, ∀ n, n₀ ≤ n →
    G * (menu n r).len ≤ (G+1)*n := by
  obtain ⟨a,b,he,h₁,h₂⟩ := close_powers G hG
  rcases he.lt_or_gt with h|h
  · let t := 2*2^a
    refine ⟨a*t,2*(2^a)^t,?_⟩
    intro n hn
    obtain ⟨j,i,_,hi,hi'⟩ := progression (by positivity) h h₂ hn
    have e : 2*3^j*(2^a)^(t-i)*(3^b)^i = 2^(a*(t-i)+1)*3^(j+b*i) := by
      rw [pow_succ,pow_add,pow_mul,pow_mul]
      ring
    rw [e] at hi hi'
    exact (Nat.mul_le_mul_left G (menu_le
      (Nat.mul_le_mul_left a (Nat.sub_le t i)) hi)).trans hi'
  · let t := 2*3^b
    refine ⟨a*t,2*(3^b)^t,?_⟩
    intro n hn
    obtain ⟨j,i,hit,hi,hi'⟩ := progression (by positivity) h h₁ hn
    have e : 2*3^j*(3^b)^(t-i)*(2^a)^i = 2^(a*i+1)*3^(j+b*(t-i)) := by
      rw [pow_succ,pow_add,pow_mul,pow_mul]
      ring
    rw [e] at hi hi'
    exact (Nat.mul_le_mul_left G (menu_le (Nat.mul_le_mul_left a hit) hi)).trans hi'

structure Size (R G n₀ : ℕ) : Prop where
  pos : 1 ≤ G
  close : ∀ n, n₀ ≤ n → G*(menu n R).len ≤ (G+1)*n

theorem size (G : ℕ) (hG : 1 ≤ G) : ∃ R n₀ : ℕ, Size R G n₀ := by
  obtain ⟨R,n₀,h⟩ := lengths G hG
  exact ⟨R,n₀,hG,h⟩

end PolylogExtractors.Dense.Binary

end
