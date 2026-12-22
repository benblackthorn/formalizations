module

public import PECellBudgetRatio

public section
noncomputable section

/-! # Accounting for the second read in both entropy regimes -/

section

open Classical Finset

namespace PolylogExtractors.JointCells
variable {n k V T H ρ A d W : ℕ}

theorem needed (h : sufficient A n k ρ W) (hk : k ≤ n) :
    W*(ρ+1)^2 ≤ k := by
  rcases h.2 with ht|ht
  · have hv : 1 ≤ scale n := by unfold scale;omega
    exact le_trans (Nat.mul_le_mul_left W (Nat.pow_le_pow_left
      (Nat.add_le_add_left (one_le_pow₀ hv) _) _)) ht
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left hk A)).trans ht) (pow_pos h.1 _)

namespace Bill

theorem drop_power (hA : 1 ≤ A) (h : W*n^A ≤ k*k^A) (hn : k ≤ n) (hk : 1 ≤ k) :
    W*n ≤ k*k := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hA
  rw [pow_add,pow_add,pow_one,pow_one,← mul_assoc,← mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left (W*n) (Nat.pow_le_pow_left hn i)).trans h)
    (Nat.pow_pos hk)

theorem base (h : sufficient A n k ρ W) (hn : k ≤ n) : W ≤ k :=
  (Nat.le_mul_of_pos_right _ (show 0 < (ρ+1)^2 by positivity)).trans (needed h hn)

theorem ratio (hA : 1 ≤ A) (h : sufficient A n k ρ W) (hn : k ≤ n)
    (hv : 1 ≤ V) (ht : 10 ≤ T) (hw : T^2*V ≤ W) : T*V*readRatio V n ≤ k := by
  have hu : T*V ≤ W :=
    (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 2 ≠ 0) T)).trans hw
  have hx := base h hn
  have hk := h.1
  rcases h.2 with e|e
  · have h₀ : max 1 ((n+V-1)/V) ≤ 2*n := by
      refine max_le (by omega) ?_
      rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hv,Nat.succ_mul]
      have := Nat.le_mul_of_pos_right (2*n) hv
      omega
    have h₁ : readRatio V n ≤ scale n := by
      unfold readRatio scale
      have := Nat.clog_mono_right 2 h₀
      omega
    have h₂ := (Nat.le_self_pow (by decide : 2 ≠ 0) (scale n)).trans
      (Nat.le_add_left _ ρ)
    exact (Nat.mul_le_mul hu ((h₁.trans h₂).trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) _))).trans e
  · apply rate hv (by omega)
    · rw [← mul_assoc]
      exact (Nat.mul_le_mul_right _ (show 10*T ≤ T^2 by
        rw [sq]; exact Nat.mul_le_mul_right T ht)).trans (hw.trans hx)
    · exact (Nat.mul_le_mul_right n (hw.trans
        (Nat.le_mul_of_pos_right W (Nat.pow_pos (Nat.succ_pos ρ))))).trans (drop_power hA e hn hk)

end Bill

end PolylogExtractors.JointCells

end

/-! ## Halving the ambient rate and keeping a quarter of the entropy -/

section

open Classical Finset

namespace PolylogExtractors.JointCells
variable {n k V T H ρ A d W : ℕ}

namespace Bill

theorem doubled {a b : ℕ} (hb : b ≤ a+a) :
    Nat.clog 2 (2*b) ≤ Nat.clog 2 (2*a)+1 := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [pow_succ]
  have := Nat.le_pow_clog (by decide : 1 < 2) (2*a)
  omega

theorem stretch {n' : ℕ} (hn' : n' ≤ n+n) : scale n' ≤ 2*scale n := by
  unfold scale
  have := doubled (a := n) hn'
  omega

theorem quarter {n' : ℕ} (hn' : n' ≤ n+n) (hk : 8 ≤ k)
    (hb : (64+8*16^A)*V ≤ W) (h : sufficient A n k ρ W) :
    sufficient A n' (k/4) ρ V := by
  have h₄ : k ≤ 8*(k/4) := by omega
  refine ⟨by omega,?_⟩
  rcases h.2 with e|e
  · left
    have hx : ρ+scale n'^2 ≤ 4*(ρ+scale n^2) := by
      have hs := Nat.pow_le_pow_left (stretch hn') 2
      rw [mul_pow] at hs
      omega
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 4),mul_comm _ 4]
    calc
      _ ≤ 4*(V*(4*(ρ+scale n^2))^2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _))
      _ = 64*V*(ρ+scale n^2)^2 := by ring
      _ ≤ W*(ρ+scale n^2)^2 := Nat.mul_le_mul_right _
        ((Nat.mul_le_mul_right V (Nat.le_add_right 64 _)).trans hb)
      _ ≤ k := e
  · right
    refine Nat.le_of_mul_le_mul_left (c := 8*8^A) ?_ (by positivity)
    calc
      _ ≤ 8*8^A*(V*(ρ+1)^2*(2*n)^A) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) A))
      _ = 8*16^A*V*(ρ+1)^2*n^A := by
        rw [show 16=8*2 by decide,mul_pow 8,mul_pow 2]
        ring
      _ ≤ W*(ρ+1)^2*n^A := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        ((Nat.mul_le_mul_right V (Nat.le_add_left _ 64)).trans hb))
      _ ≤ k*k^A := e
      _ ≤ 8*(k/4)*(8*(k/4))^A := Nat.mul_le_mul h₄ (Nat.pow_le_pow_left h₄ A)
      _ = 8*8^A*(k/4*(k/4)^A) := by rw [mul_pow]; ring

end Bill

end PolylogExtractors.JointCells

end

/-! ## Doubling the number of changes and the moment budget -/

section

open Classical Finset

namespace PolylogExtractors.JointCells
variable {n k V T H ρ A d W : ℕ}

namespace Bill

theorem log_pos (hh : 4 ≤ H) : 1 ≤ Nat.clog 2 (2*H) :=
  Nat.clog_pos (by decide) (by omega)

/-- Entropy cost `H⁶⌈log₂(2H)⌉ z` for `H > 0`, zero at `H = 0`. -/
@[expose] def weight (H z : ℕ) := H^6 * Nat.clog 2 (2*H) * z

theorem paid (hh : 4 ≤ H) (z : ℕ) : H^2*z ≤ weight H z :=
  Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by omega : 0 < H) (show 2 ≤ 6 by decide)).trans
    (Nat.le_mul_of_pos_right _ (log_pos hh)))

theorem headline {n' z : ℕ} (hn : n' ≤ n+n) (hz : scale n ≤ z)
    (hh : 4 ≤ H) (hd : d ≤ 2^161*(128*H*z)) :
    scale n'+10*H*d+d ≤ 2^173 * (H^2*z) := by
  have hw : H*d ≤ 2^168*(H^2*z) := by
    refine (Nat.mul_le_mul_left H hd).trans_eq ?_
    ring
  have hc : d ≤ H*d := Nat.le_mul_of_pos_left _ (by omega)
  have hr := stretch hn
  have hu : z ≤ H^2*z := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  rw [mul_assoc 10]
  omega

theorem scaled {n' z : ℕ} (hn : n' ≤ n+n) (hz : scale n ≤ z)
    (hh : 4 ≤ H) (hd : d ≤ 2^161*(128*H*z)) :
    (scale n'+10*H*d+d)*(H+1)^4*Nat.clog 2 (2*(H+1)) ≤ 2^178*weight H z := by
  have ha : Nat.clog 2 (2*(H+1)) ≤ 2*Nat.clog 2 (2*H) := by
    have := doubled (a := H) (b := H+1) (by omega)
    have := log_pos hh
    omega
  refine (Nat.mul_le_mul (Nat.mul_le_mul (headline hn hz hh hd)
    (Nat.pow_le_pow_left (show H+1 ≤ 2*H by omega) 4)) ha).trans_eq ?_
  unfold weight
  ring

end Bill

end PolylogExtractors.JointCells

end

/-! ## Reserving room for the long key and for all changes -/

section

open Classical Finset

namespace PolylogExtractors.JointCells
variable {n k V T H ρ A d W : ℕ}

namespace Bill
variable {C z : ℕ}

theorem read {L : ℕ} (ha : 1 ≤ A) (hc : 1 ≤ C) (hn : k ≤ n) (hh : 4 ≤ H)
    (hz : 1 ≤ z) (e : L = 128*H*z)
    (h : sufficient A n k ρ W) (hv : ((200*C)^2*2^12)*weight H z ≤ W) :
    200*(C*(20*L)*readRatio (20*L) n) ≤ k := by
  have ht : 10 ≤ 200*C := by omega
  have hl : 1 ≤ 20*L := by
    rw [e]; exact Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hz)
  have hL : 20*L ≤ 2^12*weight H z := by
    have he := (Nat.mul_le_mul_right z (Nat.le_self_pow (by decide : 2 ≠ 0) H)).trans (paid hh z)
    rw [e,mul_assoc 128]
    omega
  rw [← mul_assoc,← mul_assoc]
  exact ratio ha h hn hl ht ((Nat.mul_le_mul_left _ hL).trans (by rwa [← mul_assoc]))

theorem combined (hh : 4 ≤ H) (hz : 1 ≤ z) (hd : d ≤ 2^161*(128*H*z))
    (h : 2^180 * weight H z ≤ k) {g : ℕ} (hg : 200*g ≤ k) :
    8 ≤ k ∧ 100*g+100*d+100*H*d ≤ k := by
  have hv := paid hh z
  have hn : 1 ≤ H^2*z := Nat.mul_pos (Nat.pow_pos (by omega)) hz
  have e : H*d ≤ 2^168*(H^2*z) := by
    refine (Nat.mul_le_mul_left H hd).trans_eq ?_
    ring
  have h' : d ≤ H*d := Nat.le_mul_of_pos_left _ (by omega)
  rw [mul_assoc 100 H]
  omega

end Bill

end PolylogExtractors.JointCells

end

/-! ## One choice of the absolute constant for the cell experiment -/

section

open Classical Finset

namespace PolylogExtractors.JointCells
variable {n k V T H ρ A d W : ℕ}

open Bill

theorem budget {A J C : ℕ} (ha : 1 ≤ A) (hc : 1 ≤ C) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ (n k u r H ρ d n' : ℕ), k ≤ n → 4 ≤ H → n' ≤ n+n →
      sufficient A n k ρ (B * (H^6 * Nat.clog 2 (2*H) * (scale n + u + r))) →
      let L := 128*H*(scale n+u+r)
      let g := C*(20*L)*readRatio (20*L) n
      d ≤ 2^161*L →
      (100*g+100*d+100*H*d ≤ k) ∧
        sufficient A n' (k/4) ρ (J*((scale n'+10*H*d+d)*(H+1)^4*Nat.clog 2 (2*(H+1)))) := by
  let B := 2^180 + (200*C)^2*2^12 + ((64+8*16^A)*J)*2^178
  refine ⟨B,by unfold B; omega,?_⟩
  intro n k u r H ρ d n' hn hh hn' h L g hd
  let z := scale n+u+r
  have hz : 1 ≤ z := by unfold z scale; omega
  have h₁ : 2^180 ≤ B := by unfold B; omega
  have h₂ : (200*C)^2*2^12 ≤ B := by unfold B; omega
  have h₃ : ((64+8*16^A)*J)*2^178 ≤ B := Nat.le_add_left _ _
  have hs : scale n ≤ z := by unfold z; omega
  have hg : 200*g ≤ k :=
    Bill.read ha hc hn hh hz rfl h (Nat.mul_le_mul_right _ h₂)
  have hw := (Nat.mul_le_mul_right (weight H z) h₁).trans (base h hn)
  obtain ⟨hk,ht⟩ := combined hh hz hd hw hg
  refine ⟨ht,quarter hn' hk ?_ h⟩
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_left _ (scaled hn' hs hh hd)).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ h₃

end PolylogExtractors.JointCells

end

/-! ## A common domain for both choices of the ambient input -/

section

namespace PolylogExtractors.JointCells
open Layout

variable {A : ℕ}

/-- Space for the output layout and seed budget through twice the input dimension. -/
structure Admit (a : Kit A) (p : CellCase) : Prop where
  space : Space p a.C
  fit : ∀ t, t ≤ p.n+p.n →
    sufficient A t (p.small/4) p.ρ (a.J *
      ((scale t+10*p.H*d p+d p)*(p.H+1)^4*Nat.clog 2 (2*(p.H+1))))

theorem domain (a : Kit A) (h : 1 ≤ A) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ p : Domain A B, Admit a p.val := by
  obtain ⟨B,hB,ok⟩ := budget (J := a.J) h a.hc
  refine ⟨B,hB,?_⟩
  rintro ⟨p,hn,hx,hy,h4,_,f⟩
  have enough (t) (u : t ≤ p.n+p.n) :=
    ok p.n p.small p.u p.r p.H p.ρ (d p) t
      ((min_le_left _ _).trans hx) h4 u f (d_upper p h4)
  exact ⟨⟨hn,hx,hy,h4,(enough p.n (Nat.le_add_right _ _)).1⟩,
    fun t c => (enough t c).2⟩

namespace Admit

variable {a : Kit A} {p : CellCase} (h : Admit a p)

/-- Certified joint seed request at any ambient width between n and 2n. -/
@[expose] def seed (t : ℕ) (l : p.n ≤ t) (r : t ≤ p.n+p.n) : JointCases A a.J := by
  have hs := lower p h.space.four
  have hb := big p
  have ht := h.space.hn
  have four := h.space.four
  refine ⟨⟨t,p.small/4,10*p.H*d p,d p,p.H,p.ρ⟩,ht.trans l,?_,?_,?_,h.fit t r⟩
  · change 1 ≤ 10*p.H*d p
    apply Nat.one_le_iff_ne_zero.mpr
    exact Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega))
  · change 1 ≤ d p
    omega
  change p.small/4 ≤ t
  have hk : p.small ≤ t := (min_le_left _ _).trans (h.space.x.trans l)
  omega

end Admit
end PolylogExtractors.JointCells

end
