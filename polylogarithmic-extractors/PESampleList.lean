module

public import PESampleOrdinary
import PEConsequences
import PEProofs

public section
noncomputable section

/-! # Precision and both entropy branches for the cell law -/

section

open Classical Finset
namespace PolylogExtractors.Sample

open JointCells
variable {A C H j : ℕ}

/-- Half-entropy inputs, one observed bit and two further bits of loss with `H` moments. -/
@[expose] def cell (j H : ℕ) : CellCase := ⟨⟨N j,K j,K j,1,1⟩,2,H⟩
/-- Full-entropy instance using eight moments and three bits of total loss. -/
@[expose] def full (j : ℕ) : CellCase := ⟨⟨N j,N j,N j,1,1⟩,2,8⟩

/-- Coefficient covering the `H⁶⌈log₂(2H)⌉` cost of the general moment bound. -/
@[expose] def bill (C H : ℕ) := C * (H^6 * Nat.clog 2 (2*H)) * 2

theorem cell_paid (b : ample (budget A (bill C H)) j) :
    sufficient A (cell j H).n (cell j H).small (cell j H).ρ
      (C*generalCost (cell j H)) := by
  have q : (cell j H).small = K j := min_self _
  rw [q]
  apply ample_paid b le_rfl
  change C*(H^6*Nat.clog 2 (2*H)*(L j+1+2)) ≤ C*(H^6*Nat.clog 2 (2*H))*2*L j
  rw [← mul_assoc C,mul_assoc _ 2]
  exact Nat.mul_le_mul_left _ (by have := scale_pos j; omega)

theorem cell_screen (b : ample (budget A (bill C H)) j) (m : Mode)
    (a : 4 ≤ H) (d : 4 ∣ H) : Screen A C (cell j H) m :=
  ⟨by change 1 ≤ N j;unfold N K;omega,small_le _,small_le _,a,d,Or.inl (cell_paid b)⟩

theorem cell_large (m : Mode) (u : H ≤ j) : H ≤ (cell j H).toContext.lack m := by
  cases m <;> simp [cell,Context.lack,Disclosure.ambient,Context.available,N,K] <;> omega

theorem full_size (m : Mode) (j : ℕ) : volume (full j) m = 8 := by
  cases m <;> simp [volume,full,Context.lack,Disclosure.ambient,Context.available]

theorem full_price (m : Mode) (j : ℕ) : permCost (full j) m ≤ 12*L j := by
  have z : suffix (full j) m = 3 := by
    cases m <;> simp [suffix,full,Context.lack,Disclosure.ambient,Context.available]
  have x : bits (full j) m = 1 := by rw [bits,z];change 1+(3-Nat.log 2 8)=1;decide
  have y : layers (full j) m ≤ 3 := by
    rw [layers,full_size]
    exact Nat.clog_le_of_le_pow (by change max 2 (min 8 8) ≤ 2^3;decide)
  rw [permCost,size,x]
  change (1+1)^2 * (L j+8*1*layers (full j) m) ≤ 12*L j
  have := scale_pos j
  omega

theorem full_screen (b : ample (12*C) j) (m : Mode) : Screen A C (full j) m := by
  refine ⟨by change 1 ≤ N j;unfold N K;omega,le_rfl,le_rfl,
    by change 4 ≤ 8;decide,by change 4 ∣ 8;decide,Or.inr ?_⟩
  have q : (full j).small = N j := min_self _
  rw [q]
  refine (Nat.mul_le_mul_left C (full_price m j)).trans ?_
  rw [← mul_assoc,mul_comm C]
  exact (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 10 ≠ 0) _)).trans
    (b.trans (small_le _))

end PolylogExtractors.Sample

end

/-! ## Testing the two error estimates on the same extractor -/

section

open Classical Finset
namespace PolylogExtractors.Sample

open JointCells Highest Real
variable {A C : ℕ} {p : CellCase} {m : Mode}

/-- One map meets both binomial bounds, including the exponential estimate on flat examples. -/
@[expose] def Attains (p : CellCase) (m : Mode) :=
  ∃ F : Output p m,
    secure p.toContext m (Profile p m + 2400003/((p.H:ℝ)*√(load p))) F ∧
    secure p.toContext m (Profile p m + 5/(2:ℝ)^p.H) F ∧
    ∃ μ ν : Word p.n → ℝ, ExactSource μ p.k₁ ∧ ExactSource ν p.k₂ ∧
      Observed (bit (n := p.n) p.u) p.ρ ∧
      Shortfall.adv m μ ν (bit p.u) (fun x y => F (read m x y)) ≤
        Profile p m + 5/(2:ℝ)^p.H

/-- Sufficiently many moments give attainable error bounds and Poisson comparison for admissible
`W`. -/
@[expose] def Pays (A C : ℕ) :=
  ∀ (p : CellCase) (m : Mode), Screen A C p m → 1 ≤ p.small →
    min (volume p m) (128*2^p.r) ≤ p.H →
    Bracket p m ∧ Attains p m ∧
    ∀ W : ℕ, 1 ≤ W → W ≤ p.H → W ≤ p.toContext.lack m →
      |bestError p m - psi (2^p.u) (load p)| * √(load p) ≤ 2400003/W

theorem pays_of (h : ErrorProfileAt A) : ∃ C : ℕ, 1 ≤ C ∧ Pays A C := by
  obtain ⟨⟨B,b,f⟩,C,c,g⟩ := h
  refine ⟨B+C,by omega,?_⟩
  intro p m s k u
  obtain ⟨r,t⟩ := g p m (relax s (Nat.le_add_left _ _))
  obtain ⟨F,v,_⟩ := f m
  let i : {p : CellCase // Screen A B p m} := ⟨p,relax s (Nat.le_add_right _ _)⟩
  have a := (v i).2 true (fun _ => u)
  obtain ⟨μ,hμ⟩ := law (le_min_iff.mp k).1 s.one
  obtain ⟨ν,hν⟩ := law (le_min_iff.mp k).2 s.two
  have o := observed p.n p.u p.ρ
  refine ⟨r,⟨F i,(v i).2 false (by simp),a,μ,ν,hμ,hν,o,?_⟩,t⟩
  specialize a μ ν _ hμ.1 hν.1 o
  cases m
  · exact a
  exact a.1

/-- Both profile bounds and a Poisson comparison at `W` for one admissible instance. -/
@[expose] def Seen (A C : ℕ) (p : CellCase) (m : Mode) (W : ℕ) :=
  Screen A C p m ∧ min (volume p m) (128*2^p.r) ≤ p.H ∧
    Bracket p m ∧ Attains p m ∧ 1 ≤ W ∧ W ≤ p.H ∧ W ≤ p.toContext.lack m ∧
    |bestError p m - psi (2^p.u) (load p)| * √(load p) ≤ 2400003/W

theorem seen (a : Pays A C) (s : Screen A C p m) (k : 1 ≤ p.small)
    (u : min (volume p m) (128*2^p.r) ≤ p.H)
    {W : ℕ} (i : 1 ≤ W) (j : W ≤ p.H) (l : W ≤ p.toContext.lack m) :
    Seen A C p m W := by
  obtain ⟨b,x,t⟩ := a p m s k u
  exact ⟨s,u,b,x,i,j,l,t _ i j l⟩

end PolylogExtractors.Sample

end

/-! ## Examples meeting each branch of the sharp moment condition -/

section

open Classical Finset
namespace PolylogExtractors.Sample

open JointCells

section
variable {A C j H : ℕ}

theorem far_seen (a : Pays A C) (b : ample (budget A (bill C H)) j)
    (r : 512 ≤ H) (u : 4 ∣ H) (d : H ≤ j) (m : Mode) :
    Seen A C (cell j H) m H := by
  have w : 1 ≤ (cell j H).small := by change 1 ≤ min (K j) (K j);unfold K; omega
  have f : 128*2^(cell j H).r ≤ (cell j H).H := by change 128*2^2 ≤ H; omega
  exact seen a (cell_screen b m (by omega) u) w (min_le_of_right_le f) (by omega)
    le_rfl (cell_large m d)

theorem full_seen (a : Pays A C) (b : ample (12*C) j) (m : Mode) :
    Seen A C (full j) m 1 := by
  have w : 1 ≤ (full j).small := by change 1 ≤ min (N j) (N j); unfold N K; omega
  have f : volume (full j) m ≤ (full j).H := (full_size m j).le
  exact seen a (full_screen b m) w (min_le_of_left_le f) le_rfl
    (by change 1 ≤ 8; decide) (Nat.le_add_left _ _)

end

theorem minimax_applied :
    ∃ A C : ℕ, 1 ≤ A ∧ 1 ≤ C ∧ (∀ H M : ℕ, 512 ≤ H → 4 ∣ H →
    ∃ j : ℕ, M ≤ j ∧ H ≤ j ∧
      ∀ m : Mode, Seen A C (cell j H) m H ∧ Seen A C (full j) m 1) := by
  obtain ⟨A,e,f⟩ := Results.profile
  obtain ⟨C,c,a⟩ := pays_of f
  refine ⟨A,C,e,c,?_⟩
  intro H M r d
  obtain ⟨j,v,b⟩ := large (budget A (bill C H) + 12*C) (M+H)
  exact ⟨j,by omega,by omega,fun m =>
    ⟨far_seen a (b.lower (Nat.le_add_right _ _)) r d (by omega) m,
     full_seen a (b.lower (Nat.le_add_left _ _)) m⟩⟩

/-- Two different moment cutoffs in a common dimension. -/
theorem paired_cutoffs :
    ∃ A C j : ℕ, 1 ≤ A ∧ 1 ≤ C ∧ 1024 ≤ j ∧
      Seen A C (cell j 512) .pair 512 ∧ Seen A C (cell j 1024) .sum 1024 := by
  obtain ⟨A,e,f⟩ := Verified.profile
  obtain ⟨C,c,a⟩ := pays_of f
  obtain ⟨j,u,b⟩ := large (budget A (bill C 512) + budget A (bill C 1024)) 1024
  exact ⟨A,C,j,e,c,u,
    far_seen (H := 512) a (b.lower (Nat.le_add_right _ _)) le_rfl (by decide) (by omega) .pair,
    far_seen (H := 1024) a (b.lower (Nat.le_add_left _ _)) (by decide) (by decide) u .sum⟩

end PolylogExtractors.Sample

end

/-! ## The signed short seed on an everywhere-active translation -/

section

open Classical Finset
namespace PolylogExtractors.Sample

variable {A C j : ℕ}

/-- Three seed bits at error `1/32` with half-entropy inputs and up to two changes. -/
@[expose] def instanceSeed (j : ℕ) : Seed := ⟨N j,K j,5,3,2,1⟩

/-- Entropy coefficient for the concrete three-bit seed with two allowed changes. -/
@[expose] def seedCost (A C : ℕ) := budget A (C*2*3^4*3)

theorem seed_price (C j : ℕ) : C*(instanceSeed j).price ≤ C*2*3^4*3*L j := by
  have z := scale_pos j
  have d : Nat.clog 2 (2*3) ≤ 3 :=
    Nat.clog_le_of_le_pow (by decide : 2*3 ≤ 2^3)
  change C*((L j+5+3)*3^4*Nat.clog 2 (2*3)) ≤ _
  calc
    _ ≤ C*((2*L j)*3^4*3) := by
      have a : L j+5+3 ≤ 2*L j := by omega
      gcongr
    _ = _ := by ring

/-- Positive input, precision and seed lengths with enough entropy to cover the seed cost. -/
@[expose] def SeedInput (A C : ℕ) (p : Seed) : Prop :=
  1 ≤ p.n ∧ 1 ≤ p.a ∧ 1 ≤ p.d ∧ p.k ≤ p.n ∧
    sufficient A p.n p.k p.ρ (C*p.price)

theorem seed_input (b : ample (seedCost A C) j) :
    SeedInput A C (instanceSeed j) := by
  refine ⟨?_,by change 1 ≤ 5;decide,by change 1 ≤ 3;decide,small_le j,
    ample_paid b le_rfl (seed_price C j)⟩
  change 1 ≤ N j
  unfold N K
  omega

/-- Weighted seed error bounds for either disclosed summand and one changed sum on flat sources. -/
@[expose] def SeedTest (p : Seed) (G : Word p.n → Word p.d) :=
  ∃ μ ν : Word p.n → ℝ, ExactSource μ p.k ∧ ExactSource ν p.k ∧
    1 ≤ p.R ∧ ProductTest (crossing (n := p.n)) p.ρ (scale p.n+p.a+p.d) (p.R+1) ∧
    Weight (side (n := p.n)) ∧ (∀ x y, distinct (move p.n 1) (stay p.n 1) x y) ∧
    distance μ ν (fun x y => crossing x y * side x)
      (fun x y => (y,other G (move p.n 1) (stay p.n 1) x y)) (fun x y => G (x+y)) ≤ 1/(2:ℝ)^p.a ∧
    distance μ ν (fun x y => crossing x y * side y)
      (fun x y => (x,other G (move p.n 1) (stay p.n 1) x y)) (fun x y => G (x+y)) ≤ 1/(2:ℝ)^p.a

theorem on_seed {p : Seed} {G : Word p.n → Word p.d} (a : SeedInput A C p)
    (s : 1 ≤ p.R) (h : p.joint G) : SeedTest p G := by
  obtain ⟨μ,c⟩ := law a.2.2.2.2.1 a.2.2.2.1
  have g := product p.n p.ρ (by unfold scale;omega : 5 ≤ scale p.n+p.a+p.d)
    (by omega : 1 ≤ p.R+1)
  refine ⟨μ,μ,c,c,s,g,weight _,active a.1,?_⟩
  have b := h μ μ c.1 c.1 1 s (move p.n 1) (stay p.n 1) crossing side g (weight _)
  simpa only [active a.1,↓reduceIte] using b

end PolylogExtractors.Sample

end

/-! ## The actual joint observation on equal flat support labels -/

section

open Classical Finset
namespace PolylogExtractors.Sample

open JointCells
variable {A C j H : ℕ}

/-- Witness the factorial moment representation for initial-bit parity, reversing disclosure for
equal-entropy sums. -/
@[expose] def RowsTest (p : CellCase) (m : Mode) (F : Output p m) :=
  ∃ (X : Word p.k₁ ↪ Word p.n) (Y : Word p.k₂ ↪ Word p.n),
    let A : Obs p := fun x y => if flag x ↔ flag y then 0 else 1
    let out := fun x y => F (read m (X x) (Y y))
    Observed A p.ρ ∧
    Represents p m A
      (distance (fair p.k₁) (fair p.k₂) (fun _ _ => 1) (fun x y => (p.tag m y,A x y)) out) ∧
    (m = .sum → ∀ e : p.k₁ = p.k₂, Represents p m (reverse e A)
      (distance (fair p.k₁) (fair p.k₂) (fun _ _ => 1) (fun x y => (x,A x y)) out))

theorem row_test (m : Mode) {F : Output (cell j H) m}
    (w : Works (cell j H) m F) : RowsTest (cell j H) m F := by
  obtain ⟨X⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Word (K j)) ≤ Fintype.card (Word (N j)) by
      rw [TV.card,TV.card]; exact Nat.pow_le_pow_right (by decide) (small_le _))
  have a := observed (K j) 1 1
  exact ⟨X,X,a,w X X (bit 1) a⟩

end PolylogExtractors.Sample

end

/-! ## Seed and cell programs on explicit inputs -/

section

open Classical Finset
namespace PolylogExtractors.Sample

open JointCells
variable {A : ℕ}

/-- Both hypotheses on the entropy hold, and the signed conclusion applies
to the same seed in both directions. -/
@[expose] def SeedExample (A C j : ℕ) : Prop :=
  let p := instanceSeed j
  SeedInput A C p ∧ C*p.price*(p.ρ+scale p.n^2)^2 ≤ p.k ∧
    C*p.price*(p.ρ+1)^2*p.n^A ≤ p.k*p.k^A ∧
    ∃ G : Word p.n → Word p.d, p.joint G ∧ SeedTest p G

theorem seed_examples (h : JointSeed A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ j : ℕ, ample (seedCost A C) j → SeedExample A C j := by
  obtain ⟨C,hc,G,l,_⟩ := h
  refine ⟨C,hc,?_⟩
  intro j b
  let i : JointCases A C := ⟨instanceSeed j,seed_input b⟩
  have w := ample_both b le_rfl (seed_price C j)
  exact ⟨seed_input b,w.1,w.2,G i,l i,on_seed (seed_input b) (by change 1 ≤ 2;decide) (l i)⟩

/-- Half-entropy map satisfying the general counting theorem and its initial-bit parity test. -/
@[expose] def CountExample (A C j H : ℕ) (m : Mode) : Prop :=
  let p := cell j H
  Screen A C p m ∧ sufficient A p.n p.small p.ρ (C*generalCost p) ∧
    ∃ F : Output p m, p.u+p.r ≤ p.small ∧ Works p m F ∧ RowsTest p m F

theorem count_examples (h : Construction A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ j H : ℕ, ample (budget A (bill C H)) j → 4 ≤ H →
      4 ∣ H → ∀ m : Mode, CountExample A C j H m := by
  obtain ⟨C,c,f⟩ := h
  refine ⟨C,c,?_⟩
  intro j H b a d m
  have s := cell_screen b m a d
  let i : Domain A C := ⟨cell j H,s.len,s.one,s.two,s.four,s.dvd,cell_paid b⟩
  obtain ⟨F,w,_⟩ := f m
  exact ⟨s,cell_paid b,F i,(w i).1,(w i).2,row_test m (w i).2⟩

end PolylogExtractors.Sample

end

/-! ## The entropy price for one to fifteen list entries -/

section

open Classical Finset
namespace PolylogExtractors.Sample

open JointChanges
variable {A C j b t k : ℕ}

/-- List instance at size `N j` with one observed bit and log rank one. -/
@[expose] def listCase (j k b t : ℕ) : ListCase := ⟨N j,k,b,t,1,1⟩

/-- Uniform cost coefficient covering the concrete lists of at most fifteen substitutions. -/
@[expose] def surcharge (C : ℕ) := C*(2*16^6*5*4*67)

theorem rate_paid (A j k b t : ℕ) :
    rate A (listCase j k b t) ≤ 4*L j^4 :=
  (min_le_left _ _).trans (rate_le j)

theorem log_paid (A j k b : ℕ) (h : t ≤ 15) :
    1 + Nat.clog 2 (2+(t+1)*rate A (listCase j k b t)) ≤ 67*L j^4 := by
  have l := scale_pos j
  have p := Nat.one_le_pow 4 (L j) (by omega)
  have e := Nat.mul_le_mul (show t+1 ≤ 16 by omega) (rate_paid A j k b t)
  have g : Nat.clog 2 (2+(t+1)*rate A (listCase j k b t)) ≤ 2+(t+1)*rate A (listCase j k b t) :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  omega

theorem list_price (A C j k : ℕ) (a : b ≤ 2) (h : t ≤ 15) :
    C*price A (listCase j k b t) ≤ surcharge C*L j^10 := by
  let R := rate A (listCase j k b t)
  have i := scale_pos j
  have l : 1 ≤ L j := by omega
  have n : t+1 ≤ 16 := by omega
  have e : Nat.clog 2 (2*(t+1)) ≤ 5 := Nat.clog_le_of_le_pow (by omega)
  have y := rate_paid A j k b t
  have z := log_paid A j k b h
  have w : L j+b+1 ≤ 2*L j := by omega
  change C*((L j+b+1)*(t+1)^6*Nat.clog 2 (2*(t+1))*R*(1+Nat.clog 2 (2+(t+1)*R))) ≤ _
  calc
    _ ≤ C*((2*L j)*16^6*5*(4*L j^4)*(67*L j^4)) := by gcongr
    _ = surcharge C*L j^9 := by unfold surcharge;ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right l (by decide))

theorem list_paid (a : ample (surcharge C) j) (l : K j ≤ k) (r : k ≤ N j)
    (u : 1 ≤ b) (v : b ≤ 2) (s : 1 ≤ t) (z : t ≤ 15) :
    Valid A C (listCase j k b t) := by
  have i : 1 ≤ K j := by unfold K;omega
  exact ⟨i.trans (small_le _),i.trans l,r,u,s,(list_price A C j k v z).trans (a.trans l)⟩

end PolylogExtractors.Sample

end

/-! ## Marked-list construction examples and general length obstructions -/

section

open Classical Finset
namespace PolylogExtractors.Sample

open JointChanges
variable {v : ListCase} {m : Mode} {A C D c l : ℕ}

/-- Flat sources meet the error bound with only the initial substitution complementing the left
input. -/
@[expose] def Live (v : ListCase) (m : Mode) {l : ℕ} (F : Word v.n × Word v.n → Word l) :=
  ∃ μ ν : Word v.n → ℝ, ExactSource μ v.k ∧ ExactSource ν v.k ∧
    Observed (bit (n := v.n) v.obs) v.ρ ∧
    changeError m μ ν (bit v.obs) (move v.n v.t) (stay v.n v.t) F ≤ v.eps ∧
    ∀ x y i, reports m (move v.n v.t) (stay v.n v.t) F x y i =
      if i.val = 0 then some (F (read m (x+1) y)) else none

theorem live (h : Valid A C v) {F : Word v.n × Word v.n → Word l}
    (s : secure v m F) : Live v m F := by
  obtain ⟨μ,p⟩ := law h.2.1 h.2.2.1
  have q := observed v.n v.obs v.ρ
  exact ⟨μ,μ,p,p,q,s μ μ p.1 p.1 _ q _ _,fun x y i => marked h.1 m F x y i⟩

/-- Secure outputs have at most `m+1` bits, reduced to `m` under either obstruction or
surjectivity. -/
@[expose] def Obstruction (v : ListCase) (m : Mode) :=
  ∀ l, ∀ F : Word v.n × Word v.n → Word l, secure v m F →
    l ≤ v.m+1 ∧ (v.first ∨ v.blocked ∨ v.onto m F → l ≤ v.m) ∧
    (v.t = 1 ∨ 2 ≤ v.b ∧ v.t ≤ 2^v.b → l ≤ v.m)

/-- Base and conditional extra-bit constructions with their image sizes, report tests and length
bounds. -/
@[expose] def Lists (A C D c : ℕ) (v : ListCase) (m : Mode) :=
  Valid A C v ∧ Valid A D v ∧
    (∃ F : Word v.n × Word v.n → Word v.m,
      secure v m F ∧ Live v m F ∧ v.onto m F ∧ (Plan.mk v m c).alphabet false F) ∧
    (v.second → ∃ G : Word v.n × Word v.n → Word (v.m+1),
      secure v m G ∧ Live v m G ∧ ¬ v.onto m G ∧ (Plan.mk v m c).alphabet true G) ∧
    Obstruction v m

/-- Both modes admit the list constructions and converses whenever both cost conditions hold. -/
@[expose] def Installed (A C D c : ℕ) :=
  ∀ v, Valid A C v → Valid A D v → ∀ m, Lists A C D c v m

theorem install (h : Construction A) (w : Bounds A) :
    ∃ C D c : ℕ, 1 ≤ C ∧ 1 ≤ D ∧ 1 ≤ c ∧ Installed A C D c := by
  obtain ⟨B,r,b,e,p⟩ := h
  obtain ⟨R,g,t⟩ := w
  refine ⟨B,R,r,b,g,e,?_⟩
  intro v f z m
  obtain ⟨⟨F,a,_⟩,⟨G,q,_⟩⟩ := p m
  obtain ⟨l,i,j⟩ := a ⟨v,f⟩
  refine ⟨f,z,⟨_,l,live f l,i,j⟩,?_,t v m z⟩
  intro d
  obtain ⟨u,n⟩ := q ⟨v,f,d⟩
  refine ⟨_,u,live f u,?_,n⟩
  intro o
  exact Nat.not_succ_le_self v.m ((t v m z _ _ u).2.1 (.inr (.inr o)))

end PolylogExtractors.Sample

end
