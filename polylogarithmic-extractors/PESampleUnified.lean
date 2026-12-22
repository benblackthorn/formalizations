module

public import PESampleList
import PEConsequences
import PEOutput
import PEProofs
import PEQuarter

public section
noncomputable section

/-! # Examples satisfying each rounding test, including the fifteen changes -/

section

open Classical Finset
namespace PolylogExtractors.Sample

/-- Four changes at half error satisfying the extra-bit criterion with base length `j`. -/
@[expose] def extra (j : ℕ) : ListCase := listCase j (K j) 1 4
/-- Five changes where the ratio obstruction alone rules out the extra bit. -/
@[expose] def blocked (j : ℕ) : ListCase := listCase j (6*j+3) 1 5
/-- Fifteen changes at quarter error satisfying the extra-bit criterion for positive `j`. -/
@[expose] def fifteen (j : ℕ) : ListCase := listCase (2*j) (16*j+2) 2 15

theorem extra_case (j : ℕ) : (extra j).m = j ∧ (extra j).second :=
  ⟨Coordinates.sample_m j 1 1,Coordinates.sample_second j 1 1⟩

theorem blocked_case (j : ℕ) :
    (blocked j).m = j ∧ (blocked j).blocked ∧ ¬(blocked j).first := by
  have m : (blocked j).m = j := by
    unfold ListCase.m ListCase.effective
    simp only [blocked,listCase]
    omega
  have h : (blocked j).slack = 3 := by
    rw [ListCase.slack,m]
    simp only [ListCase.effective,blocked,listCase]
    omega
  refine ⟨m,?_,?_⟩
  · rw [ListCase.blocked,ListCase.ratio,h]
    norm_num [ListCase.increment,ListCase.preferred,ListCase.eps,blocked,listCase]
  rw [ListCase.first,h]
  have g : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  norm_num [ListCase.cutoff,ListCase.eps,blocked,listCase,g]

theorem fifteen_case {j : ℕ} (i : 1 ≤ j) :
    (fifteen j).m+1 = j ∧ (fifteen j).second := by
  have m : (fifteen j).m+1 = j := by
    unfold ListCase.m ListCase.effective
    simp only [fifteen,listCase]
    omega
  have h : (fifteen j).slack = 0 := by
    rw [ListCase.slack,m]
    simp only [ListCase.effective,fifteen,listCase]
    omega
  refine ⟨m,?_⟩
  rw [ListCase.second,ListCase.ratio,h]
  norm_num [ListCase.increment,ListCase.preferred,ListCase.eps,fifteen,listCase]

end PolylogExtractors.Sample

end

/-! ## Both attainable lengths and the two distinct converse obstructions -/

section

open Classical Finset
namespace PolylogExtractors.Sample

open JointChanges
variable {v : ListCase} {m : Mode} {A C D c j k b t : ℕ}

/-- A secure `F` with the prescribed reports attains maximum length `l`, with `v.onto m F`
exactly when `l = v.m`. -/
@[expose] def ExactLength (v : ListCase) (m : Mode) (l : ℕ) :=
  (∃ F : Word v.n × Word v.n → Word l,
    secure v m F ∧ Live v m F ∧ (v.onto m F ↔ l = v.m)) ∧
  ∀ l', ∀ G : Word v.n × Word v.n → Word l', secure v m G → l' ≤ l

theorem Lists.base (u : Lists A C D c v m)
    (h : v.first ∨ v.blocked ∨ v.t = 1 ∨ (2 ≤ v.b ∧ v.t ≤ 2^v.b)) :
    ExactLength v m v.m := by
  obtain ⟨F,s,l,a,_⟩ := u.2.2.1
  refine ⟨⟨F,s,l,iff_of_true a rfl⟩,?_⟩
  intro l' G g
  obtain ⟨_,p,q⟩ := u.2.2.2.2 _ _ g
  rcases h with i|i|i
  · exact p (.inl i)
  · exact p (.inr (.inl i))
  exact q i

theorem Lists.extra (u : Lists A C D c v m) (h : v.second) :
    ExactLength v m (v.m+1) := by
  obtain ⟨F,s,l,a,_⟩ := u.2.2.2.1 h
  exact ⟨⟨F,s,l,iff_of_false a (Nat.succ_ne_self v.m)⟩,
    fun _ _ g => (u.2.2.2.2 _ _ g).1⟩

theorem hit (h : Installed A C D c) (i : ample (surcharge (C+D)) j)
    (l : K j ≤ k) (r : k ≤ N j) (u : 1 ≤ b) (y : b ≤ 2)
    (s : 1 ≤ t) (z : t ≤ 15) (m : Mode) :
    Lists A C D c (listCase j k b t) m := by
  have w : surcharge C ≤ surcharge (C+D) := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have f : surcharge D ≤ surcharge (C+D) := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  exact h _ (list_paid (i.lower w) l r u y s z) (list_paid (i.lower f) l r u y s z) m

theorem extra_scale (C : ℕ) (b : ample (C*2^10) j) : ample C (2*j) := by
  have z : 2*N (2*j) ≤ 2^(Nat.clog 2 (2*N j)+1) := by
    rw [pow_succ]
    have g := Nat.le_pow_clog (show 1 < 2 by decide) (2*N j)
    unfold N K at *
    omega
  have x := Nat.clog_le_of_le_pow z
  have a : L (2*j) ≤ 2*L j := by unfold L scale; omega
  refine (Nat.mul_le_mul_left C (Nat.pow_le_pow_left a 10)).trans ?_
  rw [mul_pow,← mul_assoc]
  exact b.trans (by unfold K; omega)

end PolylogExtractors.Sample

end

/-! ## A common dimension for the base and extra-bit tests -/

section

open Classical Finset
namespace PolylogExtractors.Sample

open JointChanges
variable {A C D c j : ℕ}

/-- Half-entropy example with one change and error one half. -/
@[expose] def single (j : ℕ) := listCase j (K j) 1 1
/-- Four changes saturate the short-list threshold at error one quarter. -/
@[expose] def short (j : ℕ) := listCase j (K j) 2 4

theorem first_single (j : ℕ) : (single j).first := by
  unfold ListCase.first
  have e : (single j).t = (single j).cutoff := by simp [single,listCase,ListCase.cutoff]
  rw [e,sub_self,zero_mul]
  positivity

/-- At one dimension the five tests exercise the one-change bound, the
short-list rule, the ratio obstruction with the first test false, and two
different examples in the extra-bit range. -/
@[expose] def RangeTest (A C D c j : ℕ) (m : Mode) :=
  (let v := single (2*j)
   Lists A C D c v m ∧ v.first ∧ v.t = 1 ∧ ExactLength v m v.m) ∧
  (let v := short (2*j)
   Lists A C D c v m ∧ 2 ≤ v.b ∧ v.t = 2^v.b ∧ ExactLength v m v.m) ∧
  (let v := blocked (2*j)
   Lists A C D c v m ∧ v.m = 2*j ∧ v.blocked ∧ ¬v.first ∧ ExactLength v m v.m) ∧
  (let v := extra (2*j)
   Lists A C D c v m ∧ v.m = 2*j ∧ v.second ∧ ExactLength v m (v.m+1)) ∧
  (let v := fifteen j
   Lists A C D c v m ∧ v.m+1 = j ∧ v.second ∧ ExactLength v m j)

theorem range_test (h : Installed A C D c) (i : ample (surcharge (C+D)) (2*j))
    (e : 2 ≤ j) (m : Mode) : RangeTest A C D c j m := by
  have a : Lists A C D c (single (2*j)) m :=
    hit h i le_rfl (small_le _) le_rfl (by decide) le_rfl (by decide) m
  have s : Lists A C D c (short (2*j)) m :=
    hit h i le_rfl (small_le _) (by decide) le_rfl (by decide) (by decide) m
  have b : Lists A C D c (blocked (2*j)) m :=
    hit h i (by unfold K; omega) (by unfold N K; omega) le_rfl
      (by decide) (by decide) (by decide) m
  have d : Lists A C D c (extra (2*j)) m :=
    hit h i le_rfl (small_le _) le_rfl (by decide) (by decide) (by decide) m
  have f : Lists A C D c (fifteen j) m :=
    hit h i (by unfold K; omega) (by unfold N K; omega) (by decide) le_rfl
      (by decide) le_rfl m
  obtain ⟨ub,vb,wb⟩ := blocked_case (2*j)
  obtain ⟨ud,vd⟩ := extra_case (2*j)
  obtain ⟨uf,vf⟩ := fifteen_case (show 1 ≤ j by omega)
  exact ⟨⟨a,first_single _,rfl,a.base (.inr (.inr (.inl rfl)))⟩,
    ⟨s,le_rfl,rfl,s.base (.inr (.inr (.inr ⟨le_rfl,le_rfl⟩)))⟩,
    ⟨b,ub,vb,wb,b.base (.inr (.inl vb))⟩,⟨d,ud,vd,d.extra vd⟩,
    ⟨f,uf,vf,(congrArg (ExactLength (fifteen j) m) uf).mp (f.extra vf)⟩⟩

end PolylogExtractors.Sample

end

/-! ## Simultaneous admissibility for arbitrary threshold constants -/

section

open Classical Finset
namespace PolylogExtractors.Sample

open JointCells
variable {A C H j : ℕ}

/-- A single dimension works for both input models. Entropy is half the
dimension in each main comparison. The nearby deficits also satisfy the
alternative bound, and all orders of listed changes up to fifteen fit. -/
@[expose] def Ready (A C j H : ℕ) : Prop :=
  SeedInput A C (instanceSeed j) ∧
  (∀ k b t, K j ≤ k → k ≤ N j → 1 ≤ b → b ≤ 2 → 1 ≤ t → t ≤ 15 →
    JointChanges.Valid A C (listCase j k b t)) ∧
  ∀ m : Mode, (ordinary j).standard A C m ∧ Screen A C (cell j H) m ∧
    Screen A C (full j) m ∧
    ∀ d e u r : ℕ, d ≤ 4 → e ≤ 4 → u ≤ 4 → r ≤ 4 →
      let p := task j d e u r
      p.standard A C m ∧ C*((p.ρ+1)^2*(scale p.n+p.lack m+p.r)) ≤ p.small

/-- Combined entropy coefficient for seed, list, length and factorial moment examples. -/
@[expose] def toll (A C H : ℕ) :=
  seedCost A C + surcharge C + budget A (2*C) + budget A (bill C H) + 12*C

theorem ready (b : ample (toll A C H) j) (a : 4 ≤ H) (i : 4 ∣ H) : Ready A C j H := by
  unfold toll at b
  have f : ample (budget A (2*C)) j := b.lower (by omega)
  have h := scale_pos j
  have g : 5 ≤ K j := by unfold K;omega
  refine ⟨seed_input (b.lower (by omega)),fun _ _ _ => list_paid (b.lower (by omega)),?_⟩
  intro m
  refine ⟨regular f m le_rfl le_rfl (by omega),cell_screen (b.lower (by omega)) m a i,
    full_screen (b.lower (by omega)) m,?_⟩
  intro d e u r x y z w
  exact ⟨regular f m (by omega) (by omega) (by omega),near f m (by omega) (by omega) (by omega)⟩

end PolylogExtractors.Sample

end

/-! ## The constructions and converse on the same family of inputs -/

section

open Classical Finset
namespace PolylogExtractors.Sample

/-- Choose all program and converse constants before the inputs. Additional
thresholds of arbitrary exponent E and multiplier B hold on these same
inputs, even if they are larger than any of the chosen constants. -/
theorem constructions_applied :
    ∃ A S G C D c : ℕ, 1 ≤ A ∧ 1 ≤ S ∧ 1 ≤ G ∧ 1 ≤ C ∧ 1 ≤ D ∧ 1 ≤ c ∧
    (∀ E B H M : ℕ, 4 ≤ H → 4 ∣ H → ∃ j : ℕ, M ≤ j ∧ H ≤ j ∧
      Ready E B (2*j) H ∧
      (bit 1 (0 : Word (N (2*j))) 0 ≠ bit 1 (1 : Word (N (2*j))) 0 ∧
       bit 1 (0 : Word (N (2*j))) 0 ≠ bit 1 (0 : Word (N (2*j))) 1) ∧
      SeedExample A S (2*j) ∧
      ∀ m : Mode, CountExample A G (2*j) H m ∧ RangeTest A C D c j m) := by
  obtain ⟨A,h,s,f,g,bound⟩ := Headline.constructions
  obtain ⟨S,e,se⟩ := seed_examples s
  obtain ⟨G,q,co⟩ := count_examples f
  obtain ⟨C,D,c,w,u,v,l⟩ := install g bound
  refine ⟨A,S,G,C,D,c,h,e,q,w,u,v,?_⟩
  intro E B H M a d
  let R := toll E B H + seedCost A S + budget A (bill G H) + surcharge (C+D)
  obtain ⟨j,k,y⟩ := large (R*2^10) (M+H)
  have b := extra_scale R y
  unfold R at b
  have n : 0 < N (2*j) := by unfold N K;omega
  exact ⟨j,by omega,by omega,ready (b.lower (by omega)) a d,varies n (by decide),
    se _ (b.lower (by omega)),fun m => ⟨co _ _ (b.lower (by omega)) a d m,
      range_test l (b.lower (by omega)) (by omega) m⟩⟩

end PolylogExtractors.Sample

end

/-! ## The change in the optimum when only the disclosed threshold drops -/

section

open Classical Finset
namespace PolylogExtractors.Sample

open Maximum

/-- Keep both the original guarantee and one program for the marked output. -/
@[expose] def Marked {I : Type} (n m : I → ℕ) (args : I → List ℕ)
    (req : (i : I) → (Word (n i) × Word (n i) → Word (m i)) → Prop) :=
  Program n (fun i => registers (args i)) m ∧
  ∃ F : (i : I) → Word (n i) × Word (n i) → Word (m i),
    (∀ i, req i (F i)) ∧
    Program (fun z : Calls n => n z.1)
      (fun z => registers (args z.1 ++ [number z.2.1,number z.2.2]))
      (fun z => 2^(m z.1) + number (F z.1 z.2))

/-- Test the all-zero word, then lift the original maps with their full properties. -/
theorem width_test :
    (Nat.log 2 (2^7 + number (0 : Word 7)) = 7 ∧
      Place.word 7 (2^7 + number (0 : Word 7)) = 0) ∧
    (∀ b : Mode, Marked (fun i : Recovery.Feasible b => i.val.n)
      (fun i => i.val.available b + 1 - i.val.u)
      (fun i => [i.val.n,i.val.k₁,i.val.k₂,i.val.u])
      (fun _ F => Reveals b (fun x y => F (read b x y)))) ∧
    (∃ C : ℕ, 1 ≤ C ∧ ∀ b : Mode,
      Marked (fun i : Density.HashCases (1/8) C => i.val.n)
        (fun i => i.val.rev.length b i.val.r) (fun i => i.val.args ++ [i.val.r])
        (fun i F => i.val.u+i.val.r+24 ≤ i.val.small ∧
          Density.Retains (1/8) i.val b F ∧ Density.Tight (1/8) i.val b)) ∧
    ∃ A C : ℕ, 1 ≤ A ∧ 1 ≤ C ∧
      Bounded (fun i : Harvest.ViewCases A C => i.val.n)
        (fun i => i.val.k₁ - (2*i.val.b+2)) ∧
      Marked (fun i : Harvest.ViewCases A C => i.val.n)
        (fun i => i.val.k₁ - (2*i.val.b+2)) (fun i => i.val.args ++ [i.val.b])
        (fun i g =>
          let f := fun x => g (x,0)
          Cuts.Generator i.val.k₁ i.val.k₂ i.val.b f ∧
          Cuts.Predictor i.val.k₁ i.val.k₂ i.val.b f) := by
  refine ⟨Output.widths.1 (0 : Word 7),?_,?_,?_⟩
  · intro b
    exact Verified.widths.2.1 (Verified.half b).1 (Verified.widths.2.2.2 b)
  · obtain ⟨C,c,h⟩ := Verified.shifts (1/8) (by norm_num) (by norm_num)
    refine ⟨C,c,?_⟩
    intro b
    cases b
    · exact Verified.widths.2.1 (h .pair) (Output.dense_widths.1 (1/8) c .pair).2.2
    · exact Verified.widths.2.1 (h .sum) (Verified.denseWidths.1 (1/8) c .sum).2.2
  · obtain ⟨A,a,C,c,q,h⟩ := Verified.cut
    exact ⟨A,C,a,c,(Verified.cutWidths q (fun i => i) (fun _ => [])).2,
      Verified.widths.2.1 h (Output.cut_widths q)⟩

/-- The same nontrivial output works with a uniform disclosed source but
fails on the larger class. This tests the smallest allowed dimension. -/
theorem quarter_test :
    ∃ (F : Word 3 → Word 2),
      Highest.secure ⟨3,2,3,0,0⟩ .sum (1/4) (fun z => F z.1) ∧
      ¬ Highest.secure ⟨3,2,2,0,0⟩ .sum (1/4) (fun z => F z.1) := by
  obtain ⟨F,h⟩ := (Verified.quarter 3 0 le_rfl).1
  have b := (quarter_boundary 3 0 le_rfl).2
  exact ⟨F,h,fun w => (by decide : ¬ 2 ≤ 3-2) (b 2 F w)⟩

variable {A C j d e u r : ℕ}

theorem endpoint (j : ℕ) (e : ℕ) (v : e ≤ 1) :
    (task j 1 e 0 2).optimalBits .sum 2 = N j - (1+e) := by
  have s : 5 ≤ K j := by unfold K; omega
  have n : 10 ≤ N j := by unfold N; omega
  have q := loss (j := j) (u := 0) (r := 2) .sum
    (by omega : 1 ≤ K j) (by omega : e ≤ K j)
  have g : (task j 1 e 0 2).lack .sum = 1 := q
  simp only [Context.optimalBits,Context.length,Context.bonus,g]
  have x : e = 0 ∨ e = 1 := by omega
  have h : N j - 1 ≠ N j := by omega
  rcases x with rfl | rfl <;> simp [task,Context.available,h] <;> omega

theorem quarter_end (h : Solves A C) (b : ample (budget A (2*C)) j)
    (e : ℕ) (u : e ≤ 1) :
    Sharp (task j 1 e 0 2) .sum (N j - (1+e)) (1/4) := by
  have x : 5 ≤ K j := by unfold K; omega
  have y := scale_pos j
  exact h _ _ (regular b .sum (by omega : 1 ≤ K j) (by omega : e ≤ K j) (by omega))
    _ _ (by norm_num) (by change (2:ℝ)^(2+2)*(1/4)^2 = 1; norm_num) (endpoint j e u)

/-- Positive error solving `2^(r+2) ε² = 1` for loss `r`. -/
@[expose] def tolerance (r : ℕ) := 1/Real.sqrt ((2:ℝ)^(r+2))

theorem table (h : Solves A C) (b : ample (budget A (2*C)) j)
    (m : Mode) (a : d ≤ 4) (v : e ≤ 4) (o : u ≤ 4) (w : r ≤ 4) :
    let p := task j d e u r
    p.standard A C m ∧ C*((p.ρ+1)^2*(scale p.n+p.lack m+p.r)) ≤ p.small ∧
      Sharp p m (p.optimalBits m r) (tolerance r) := by
  intro p
  have i : 5 ≤ K j := by unfold K; omega
  have z := scale_pos j
  have s : p.standard A C m := regular b m (by omega) (by omega) (by omega)
  refine ⟨s,near b m (by omega) (by omega) (by omega),
    h p m s _ _ (by unfold tolerance; positivity) ?_ rfl⟩
  change (2:ℝ)^(r+2)*(1/Real.sqrt ((2:ℝ)^(r+2)))^2 = 1
  rw [div_pow,Real.sq_sqrt (by positivity),one_pow,mul_one_div_cancel (by positivity)]

end PolylogExtractors.Sample

end

/-! ## Joint witnesses for the optimal length and every small deficit -/

section

open Classical Finset
namespace PolylogExtractors.Sample

open Maximum

/-- The same exponent, threshold and dimensions test both modes, the joint
observed regime, all boundary entries through r=4, and the two quarter-error
sum lengths that differ only at the disclosed entropy. -/
theorem lengths_applied :
    ∃ A C : ℕ, 1 ≤ A ∧ 1 ≤ C ∧ (∀ M : ℕ, ∃ j : ℕ, M ≤ j ∧
      (bit 1 (0 : Word (N j)) 0 ≠ bit 1 (1 : Word (N j)) 0 ∧
       bit 1 (0 : Word (N j)) 0 ≠ bit 1 (0 : Word (N j)) 1) ∧
      (∀ m : Mode, let p := ordinary j
        p.standard A C m ∧ 0 < p.available m-3 ∧ Sharp p m (p.available m-3) (1/4)) ∧
      Sharp (task j 1 0 0 2) .sum (N j - 1) (1/4) ∧
      Sharp (task j 1 1 0 2) .sum (N j - 2) (1/4) ∧
      ∀ (m : Mode) (d e u r : ℕ), d ≤ 4 → e ≤ 4 → u ≤ 4 → r ≤ 4 →
        let p := task j d e u r
        p.standard A C m ∧ C*((p.ρ+1)^2*(scale p.n+p.lack m+p.r)) ≤ p.small ∧
        Sharp p m (p.optimalBits m r) (tolerance r)) := by
  obtain ⟨A,a,f,v,_,_⟩ := Maximum.lengths
  obtain ⟨C,c,s⟩ := solver f v
  refine ⟨A,C,a,c,?_⟩
  intro M
  obtain ⟨j,h,b⟩ := large (budget A (2*C)) M
  have n : 0 < N j := by unfold N K; omega
  exact ⟨j,h,varies n (by decide),ordinary_hit s b,quarter_end s b 0 (by decide),
    quarter_end s b 1 (by decide),fun m _ _ _ _ => table s b m⟩

end PolylogExtractors.Sample

end

/-! ## One dimension after choosing all construction and converse constants -/

section

open Classical Finset
namespace PolylogExtractors.Sample

/-- For any multiple `H` of four with `H ≥ 512`, the two length guarantees, both error
    estimates, the seed and cell examples and all five list examples hold at a common
    dimension in both modes. -/
theorem simultaneous :
    ∃ A C D T E S G B P c : ℕ,
      1 ≤ A ∧ 1 ≤ C ∧ 1 ≤ D ∧ 1 ≤ T ∧ 1 ≤ E ∧ 1 ≤ S ∧ 1 ≤ G ∧ 1 ≤ B ∧ 1 ≤ P ∧ 1 ≤ c ∧
    (∀ H M : ℕ, 512 ≤ H → 4 ∣ H → ∃ j : ℕ, M ≤ j ∧ H ≤ j ∧
      SeedExample E S (2*j) ∧
      ∀ m : Mode,
        BothLengths A C D (2*j) m 0 (ordinary (2*j)) ∧
        BothLengths A C D (2*j) m 2 (task (2*j) 1 0 0 2) ∧
        Seen A T (cell (2*j) H) m H ∧ Seen A T (full (2*j)) m 1 ∧
        CountExample E G (2*j) H m ∧ RangeTest E B P c j m) := by
  obtain ⟨A,a,l,r,o,y⟩ := Verified.length
  obtain ⟨C,u,x⟩ := solver l r
  obtain ⟨D,v,w⟩ := regular_maps o
  obtain ⟨T,z,p⟩ := pays_of (JointCells.minimax_of y)
  obtain ⟨E,e,s,f,g,bound⟩ := Verified.changes
  obtain ⟨S,h,se⟩ := seed_examples s
  obtain ⟨G,q,co⟩ := count_examples f
  obtain ⟨B,P,c,b,t,i,d⟩ := install g bound
  refine ⟨A,C,D,T,E,S,G,B,P,c,a,u,v,z,e,h,q,b,t,i,?_⟩
  intro H M k mH
  let R := budget A (2*C) + budget A (2*D) + budget A (bill T H) + 12*T +
    seedCost E S + budget E (bill G H) + surcharge (B+P)
  obtain ⟨j,n,jb⟩ := large (R*2^10) (M+H)
  have jh := extra_scale R jb
  unfold R at jh
  refine ⟨j,by omega,by omega,se _ (jh.lower (by omega)),?_⟩
  intro m
  have m₁ := together x w (jh.lower (by omega)) (jh.lower (by omega)) m
  exact ⟨m₁.1,m₁.2,far_seen p (jh.lower (by omega)) k mH (by omega) m,
    full_seen p (jh.lower (by omega)) m,
    co _ _ (jh.lower (by omega)) (by omega) mH m,range_test d (jh.lower (by omega)) (by omega) m⟩

end PolylogExtractors.Sample

end
