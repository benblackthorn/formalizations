module

public import PEDenseHashLengths

public section
noncomputable section

/-! # The ceilings in the hash threshold -/

section

namespace PolylogExtractors.Dense.Hashing
open JointCells JointCells.Layout

private theorem div (n v : ℕ) (hn : 1 ≤ n) (hv : 1 ≤ v) :
    (n+v-1)/v = (n-1)/v+1 := by
  rw [show n+v-1 = n-1+v by omega, Nat.add_div_right _ hv]

theorem ratio {n v w : ℕ} (hn : 1 ≤ n) (hv : 1 ≤ v) (h : v ≤ w) :
    readRatio w n ≤ readRatio v n := by
  unfold readRatio
  rw [div n v hn hv,div n w hn (hv.trans h)]
  refine Nat.add_le_add_left (Nat.clog_mono_right _ (max_le_max le_rfl
    (Nat.add_le_add_right ?_ _))) _
  exact (Nat.le_div_iff_mul_le hv).2 ((Nat.mul_le_mul_left _ h).trans (Nat.div_mul_le_self _ _))

/-- Multiplier converting the hash charge into a bound on key length. -/
abbrev priceFactor (C : ℕ) := (C+100)*10240
/-- Common budget for the key, base precision and observation rank parameter. -/
abbrev units (p : HashJob) (C : ℕ) := (priceFactor C+1)*p.charge

variable (p : HashJob) (C : ℕ)

theorem charge : p.B + p.ρ ≤ p.charge :=
  Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by unfold readRatio;omega)) _

theorem positive : 1 ≤ p.charge := by
  have b := charge p
  unfold HashJob.B scale at b
  omega

theorem paid (hn : 1 ≤ p.n) :
    nameBits p.rev C + p.B + p.ρ ≤ units p C := by
  have hb : 1 ≤ p.B := by unfold HashJob.B scale;omega
  have hw : V p.rev = 10240 * p.B := by
    change 20*(512*p.B) = _
    rw [← mul_assoc]
    rfl
  have hv : p.B ≤ V p.rev := by omega
  have f : nameBits p.rev C ≤ priceFactor C * p.charge := by
    unfold nameBits
    refine le_trans (Nat.mul_le_mul_left _ (ratio hn hb hv)) ?_
    rw [hw, ← mul_assoc (C+100) 10240, mul_assoc (priceFactor C)]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  rw [units,add_mul,one_mul]
  have := charge p
  omega

end PolylogExtractors.Dense.Hashing

end

/-! ## A common reserve for the seed and the difference set -/

section

namespace PolylogExtractors.Dense.Hashing
open JointCells JointCells.Layout

variable {p : HashJob} {C G R n₀ : ℕ}

/-- Fixed entropy reserve for the field size and paired pole bounds. -/
abbrev overhead (G R n₀ : ℕ) := 4*G + n₀ + 2^R*(Poles.cost 1 * Seed.pairCount^2) +
    2*Seed.pairCount*Seed.pairCount

/-- Hash charge multiplier covering the reserves required from the first source. -/
abbrev threshold (C G R n₀ : ℕ) :=
  overhead G R n₀ + 256*G*(100*(priceFactor C+1)) + 1

/-- First source entropy bounds covering field overhead, reciprocal tests and output loss. -/
structure Funds (p : HashJob) (C G R n₀ : ℕ) : Prop where
  fixed : overhead G R n₀ ≤ p.k₁
  tests : 256*G*(scale p.n + fee (nameBits p.rev C) p.ρ) ≤ p.k₁
  loss : slack p.rev C + 1 + 40*nameBits p.rev C ≤ p.k₁/G
  width : p.charge ≤ p.k₁

theorem saved (hn : 1 ≤ p.n) (hg : 1 ≤ G)
    (hk : threshold C G R n₀ * p.charge ≤ p.k₁) : Funds p C G R n₀ := by
  unfold threshold at hk
  rw [add_mul,one_mul,add_mul,mul_assoc (256*G),mul_assoc 100] at hk
  have ht : 256*G*(100*units p C) ≤ p.k₁ := by unfold units;omega
  have hd := paid p C hn
  have hf : overhead G R n₀ ≤ p.k₁ :=
    (Nat.le_mul_of_pos_right _ (positive p)).trans (by omega)
  refine ⟨hf,?_,?_,by omega⟩
  · refine le_trans (Nat.mul_le_mul_left _ ?_) ht
    unfold fee
    unfold HashJob.B at hd
    omega
  rw [Nat.le_div_iff_mul_le hg,mul_comm]
  refine (Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by decide : 0 < 256)) ?_).trans ht
  change nameBits p.rev C+p.u+p.r+1+40*nameBits p.rev C ≤ _
  unfold HashJob.B scale at hd
  omega

end PolylogExtractors.Dense.Hashing

end

/-! ## The hash parameters for both field degrees -/

section

namespace PolylogExtractors.Dense.Hashing
open JointCells JointCells.Layout

/-- Read lengths and reciprocal tests fit the entropy remaining after disclosures and shifts. -/
structure Fits (γ : ℝ) (C G R : ℕ) (p : HashJob) : Prop where
  shape : Sized p.rev C
  tests : Tests p.n p.k₁ (target p.n G) (nameBits p.rev C) R G p.ρ
  width : p.charge ≤ p.n
  loss : ∀ Δ : ℕ, (1/2+γ)*p.n + Δ ≤ p.k₂ →
    2*Dense.width γ p.n+(Δ+slack p.rev C+1)+target p.n G+40*nameBits p.rev C ≤ p.k₂

variable {γ : ℝ} {G R C n₀ : ℕ}

theorem fits (m : Margins γ G) (hs : Binary.Size R G n₀)
    (i : hashDomain γ (threshold C G R n₀)) : Fits γ C G R i.val := by
  rcases i with ⟨p,hn,hx,hy,hd,hk⟩
  have hx' : p.k₁ ≤ p.n := by omega
  have hg : 1 ≤ G := (le_trans (by decide) m.big)
  have f := saved hn hg hk
  have hc := f.fixed.trans hx'
  unfold overhead at hc
  have h₀ : 4*G ≤ p.n := by omega
  have hn₀ : n₀ ≤ p.n := by omega
  have h₁ := m.retained (Δ:=0) h₀ (by simpa using hd)
  have h₂ := f.loss.trans (Nat.div_le_div_right hx')
  have h₃ := f.loss.trans (Nat.div_le_self p.k₁ G)
  obtain ⟨a,b⟩ := m.field_space hs h₀ hn₀ le_rfl (Nat.le_succ _)
  obtain ⟨c,d⟩ := m.field_space hs h₀ hn₀ (Nat.le_succ _) le_rfl
  change Fits γ C G R p
  refine ⟨⟨hn,hy,hx',rfl,?_⟩,
    ⟨⟨hg,a,b,hx',f.tests⟩,⟨hg,c,d,hx',f.tests⟩,by omega,
      ⟨le_rfl,by unfold Seed.pairCount;omega,?_⟩,?_⟩,
    f.width.trans hx',?_⟩
  · change slack p.rev C ≤ min p.k₂ p.k₁
    unfold target at h₁
    omega
  · by_contra! h
    have up := (Binary.menu_width (p.n+1) R).trans (Nat.mul_le_mul_left _ h)
    omega
  · exact le_trans (by omega : 2*Seed.pairCount*Seed.pairCount ≤ p.n)
      (Nat.le_self_pow (by decide) _)
  intro Δ h
  have := m.retained h₀ h
  omega

end PolylogExtractors.Dense.Hashing

end

/-! ## Realizing all lengths with two padded strong reads -/

section

namespace PolylogExtractors.Dense.Hashing
open JointCells JointCells.Layout

variable {p : CellCase} {C : ℕ} (h : Sized p C) (m : Mode)

namespace Sized

/-- Long read request at the dense side's adjusted entropy and precision `V`. -/
@[expose] def dense : LongRequest :=
  ⟨⟨p.n,yEnt p C m,V p,h.hn,((h.free m).1.trans (by have := h.y; omega)),
    h.high.1⟩,h.high.2.1,Nat.le_add_left _ _⟩

/-- Request for the short side, yielding zero output in sum mode. -/
@[expose] def short : LongRequest :=
  ⟨⟨p.n,xEnt p C m,V p,h.hn,((h.free m).2.trans (by have := h.x; omega)),
    h.high.1⟩,h.high.2.1,Nat.le_add_left _ _⟩

end Sized

variable (a : LongRead C)

theorem padded (i : LongRequest) (hn : i.val.n = p.n) (hu : i.val.u = V p) :
    Strong (a.padded i (nameBits p C)) i.val.k i.val.u := by
  apply a.padded_law
  rw [hu]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    (Admit.mono_ratio (i.val.hk.trans_eq hn))

/-- Pad both strong reads to use one common key length. -/
@[expose] def build : Reads p m where
  d := nameBits p C
  y := yEnt p C m - 8*V p
  x := xEnt p C m - 8*V p
  L := a.padded (h.dense m) (nameBits p C)
  T := a.padded (h.short m) (nameBits p C)
  len := by simpa only [yEnt,xEnt,Nat.add_sub_cancel] using h.length m
  missing := by rintro rfl; simp [xEnt,xBits]
  dense := by
    have b := padded (p:=p) a (h.dense m) rfl rfl
    change Strong _ (yEnt p C m) (V p) at b
    simpa only [V,L,yEnt,Nat.add_sub_cancel] using! b
  short := by
    have b := padded (p:=p) a (h.short m) rfl rfl
    change Strong _ (xEnt p C m) (V p) at b
    simpa only [V,L,xEnt,Nat.add_sub_cancel] using! b
  free := by simpa only [V,L,yEnt,Nat.add_sub_cancel] using (h.free m).1
  room := by simpa only [V,L,xEnt,Nat.add_sub_cancel] using (h.free m).2

end PolylogExtractors.Dense.Hashing

end

/-! ## The numerical name and its two level sets -/

section

namespace PolylogExtractors.Dense.Hashing.Reads
open Classical Finset JointCells Lengths

variable {p : CellCase} {m : Mode} (r : Reads p m) (R : ℕ)
  (u : Word p.k₂ ↪ Word p.n) (v : Word p.k₁ ↪ Word p.n)

/-- Frame packing the tilted key and two reads into the output, with the tag retained in the
second fiber. -/
@[expose] def frame : Frame p m where
  key := ⟨p.n+p.n,0,40*r.d,r.d,2,p.ρ⟩
  X := v.trans ⟨west,west_inj⟩
  Y := u.trans ⟨east,east_inj⟩
  G w :=
    let z := (Fin.appendEquiv p.n p.n).symm w
    draw (base p) (raw R r.d m z.2 z.1)
  out s w := r.atKey s (v w.1) (u w.2)
  index z := (r.join.symm z).1
  index_out s w := by simp only [atKey,Equiv.symm_apply_apply]
  g := 0
  left _ _ := 0
  right _ _ := 0
  fst s _ y := univ.filter fun y' => r.L s (v y') = r.L s (v y)
  snd s _ x := univ.filter fun x' => p.tag m x' = p.tag m x ∧ r.T s (u x') = r.T s (u x)
  fibers := by
    intro s y x y' x'
    simp only [mem_filter,mem_univ,true_and]
    exact r.same s v u y x y' x'
  separate := by
    intro y x y' x' _ h
    change west (v y') + east (u x') = west (v y) + east (u x) at h
    rw [Lengths.blocks,Lengths.blocks] at h
    have e : (v y',u x') = (v y,u x) := (Fin.appendEquiv p.n p.n).injective h
    exact Prod.ext (v.injective (congrArg Prod.fst e)) (u.injective (congrArg Prod.snd e))

theorem label (y x) :
    (r.frame R u v).β (y,x) = draw (base p) (raw R r.d m (u x) (v y)) := by
  change (r.frame R u v).G (west (v y) + east (u x)) = _
  rw [Lengths.blocks]
  change (r.frame R u v).G ((Fin.appendEquiv p.n p.n) (v y,u x)) = _
  simp only [frame,Equiv.symm_apply_apply]

theorem uniform (f : Word r.d → ℝ) :
    avg (fun z => f ((r.frame R u v).index z)) = avg f := by
  rw [← Avg.reindex r.join,Avg.product]
  simp only [frame,Equiv.symm_apply_apply,Avg.const]

end PolylogExtractors.Dense.Hashing.Reads

end

/-! ## Recovering the hash from the canonical sum or pair -/

section

namespace PolylogExtractors.Dense.Hashing.Reads
open Classical Finset JointCells Lengths

variable {p : CellCase} {m : Mode} (r : Reads p m) (R : ℕ)
  (u : Word p.k₂ ↪ Word p.n) (v : Word p.k₁ ↪ Word p.n)

/-- Compute the tilted key and append the reads of the canonical pair or sum. -/
@[expose] def run (w : Word p.n × Word p.n) : Answer p m :=
  let s := draw (base p) (raw R r.d m w.1 w.2)
  r.join (s,r.L s (if m = .sum then w.1 else w.2),r.T s w.1)

theorem empty (hm : m = .sum) (z z' : Word r.x) : z = z' := by
  funext j
  exact False.elim (by have := j.isLt; have := r.missing hm; omega)

theorem output (y x) :
    (r.frame R u v).run (y,x) = r.run R (read m (u x) (v y)) := by
  rw [Frame.run, r.label]
  change r.atKey _ (v y) (u x) = _
  cases m
  · simp [atKey, run, read]
  simp only [atKey,run,read,cond,raw,add_zero,ite_true,r.dense.1]
  apply congrArg r.join
  exact Prod.ext rfl (Prod.ext (add_comm _ _) (r.empty rfl _ _))

end PolylogExtractors.Dense.Hashing.Reads

end

/-! ## Replacing the long dense read in a bounded test -/

section

namespace PolylogExtractors.Dense.Hashing.Reads
open Classical Finset JointCells Lengths

variable {p : CellCase} {m : Mode} (r : Reads p m) (R : ℕ)
  (u : Word p.k₂ ↪ Word p.n) (v : Word p.k₁ ↪ Word p.n)
  (A : Obs p) (T : p.Row m → Answer p m → ℝ) (ht : ∀ w z, 0 ≤ T w z ∧ T w z ≤ 1)

include ht in
theorem first :
    (avg fun s => avg fun y => avg fun x => T (p.tag m x,A y x) (r.atKey s (v y) (u x))) ≤
      (avg fun s => avg fun y => avg fun x => avg fun c =>
        T (p.tag m x,A y x) (r.join (s,c,r.T s (u x)))) + 2 * δ p := by
  rw [JointCells.shift, JointCells.shift (fun s y x => avg fun c =>
    T (p.tag m x,A y x) (r.join (s,c,r.T s (u x))))]
  refine led fun x => ?_
  let w (s) := if m = .sum then r.L s (u x) else 0
  have a := test_tag (Lengths.restrict v v.injective r.dense.2) r.free
    (fun y => A y x) (fun i s c => T (p.tag m x,i) (r.join (s,c+w s,r.T s (u x))))
    (fun _ _ _ => ht _ _)
  refine a.trans_eq ?_
  apply congrArg (· + 2*δ p)
  exact Avg.cong fun s => Avg.cong fun y =>
    Avg.reindex (Equiv.addRight (w s)) (fun c => T (p.tag m x,A y x) (r.join (s,c,r.T s (u x))))

include ht in
theorem second :
    (avg fun s => avg fun y => avg fun x => avg fun c =>
        T (p.tag m x,A y x) (r.join (s,c,r.T s (u x)))) ≤
      (avg fun s => avg fun y => avg fun x => avg fun z => avg fun c =>
        T (p.tag m x,A y x) (r.join (s,c,z))) + 2 * δ p := by
  rw [Avg.interchange,Avg.interchange (fun s y => avg fun x => avg fun z => avg fun c =>
    T (p.tag m x,A y x) (r.join (s,c,z)))]
  refine led fun y => ?_
  cases m
  · refine test_tag (Lengths.restrict u u.injective r.short.2) r.room (A y)
      (fun i s z => avg fun c => T (0,i) (r.join (s,c,z))) ?_
    intro i s z
    exact ⟨Avg.nonneg fun c => (ht _ _).1,Avg.le fun c => (ht _ _).2⟩
  refine le_add_of_le_of_nonneg (le_of_eq ?_) (by unfold δ; positivity)
  refine Avg.cong fun s => Avg.cong fun x => ?_
  symm
  exact (Avg.cong fun z => by rw [r.empty rfl z (r.T s (u x))]).trans (Avg.const _)

end PolylogExtractors.Dense.Hashing.Reads

end

/-! ## The error bound for the two numerical hash maps -/

section

namespace PolylogExtractors.Dense.Hashing.Reads
open Classical Finset JointCells Lengths

variable {p : CellCase} {m : Mode} (r : Reads p m) (R : ℕ)
  (u : Word p.k₂ ↪ Word p.n) (v : Word p.k₁ ↪ Word p.n)

theorem fresh : (r.frame R u v).Fresh := by
  intro A T ht
  refine (r.first u v A T ht).trans ?_
  have b := r.second u A T ht
  rw [rotate (fun s y x => avg fun z => avg fun c =>
    T (p.tag m x,A y x) (r.join (s,c,z)))] at b
  have h (f : Answer p m → ℝ) :
      (avg fun s => avg fun z => avg fun c => f (r.join (s,c,z))) = avg f := by
    rw [← Avg.reindex r.join,Avg.product]
    exact Avg.cong fun s => (Avg.interchange _).trans (Avg.product (fun w => f (r.join (s,w)))).symm
  simp_rw [h] at b
  linarith only [b,show 0 ≤ δ p by unfold δ; positivity]

theorem estimate {t G k Δ l : ℕ} {e : ℝ} {A : Obs p}
    (hf : p.H = 4) (hsm : p.u+p.r ≤ p.small) (hw : 2*p.precision ≤ r.d)
    (ht : Tests p.n p.k₂ k r.d R G p.ρ) (hc : 2*t+(Δ+l+1)+k+40*r.d ≤ p.k₁)
    (hl : p.k₁ ≤ r.y+l) (htr : Triple v Δ)
    {c : Word p.k₁ → Word t} (ho : OnParts c (fun x y => A y x) p.ρ)
    (he : 0 ≤ e) (hr : (2:ℝ)^(p.r+2)*e^2 = 1) :
    distance (fair p.k₁) (fair p.k₂) (fun _ _ => 1) (fun y x => (p.tag m x,A y x))
      (fun y x => r.run R (read m (u x) (v y))) ≤ e := by
  have w : Window (r.frame R u v) u v R G k t (Δ+l+1) := by
    refine ⟨⟨hf,hsm,hw,?_,r.uniform R u v,r.fresh R u v⟩,
      u.injective,v.injective,ht,rfl,rfl,hc,r.label R u v,?_⟩
    · rw [hf]
      exact le_rfl
    intro h s x x' hx
    subst m
    exact (mem_filter.mp hx).2.1
  simp_rw [← r.output R u v]
  exact w.distance r.dense (fun _ _ _ h => (mem_filter.mp h).2)
    (by have := r.free; omega) hl htr ho he hr

end PolylogExtractors.Dense.Hashing.Reads

end
