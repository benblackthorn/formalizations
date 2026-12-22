module

public import PEBookResults
public import PESampleList
import PECapacity
import PECodecMany
import PECodecManyConverse
import PECodecRandomBatch
import PEProofs

public section
noncomputable section

/-! # Applied witnesses for one report and both list models -/

section

open Classical Finset
namespace PolylogExtractors.Concrete

open SplitState
open Sample

/-- Test the common seed exponent at arbitrarily large half-entropy inputs. -/
@[expose] def SeedChecks (A : ℕ) :=
  JointSeed A ∧ ∃ C : ℕ, 1 ≤ C ∧
    ∀ M : ℕ, ∃ j, M ≤ (instanceSeed j).k ∧
      (instanceSeed j).n = 2*(instanceSeed j).k ∧ SeedExample A C j

theorem seed_checks {A : ℕ} (h : JointSeed A) : SeedChecks A := by
  obtain ⟨C,c,e⟩ := seed_examples h
  refine ⟨h,C,c,?_⟩
  intro M
  obtain ⟨j,u,v⟩ := Sample.large (seedCost A C) M
  exact ⟨j,by change M ≤ 5*j+5; omega,rfl,e j v⟩


/-- Each party’s repeated initial flag affects the transcript of this bounded protocol. -/
@[expose] def Exchange (p : Params) :=
  Protocol (n := p.n) p.ℓ p.ℓ (exchange p.ℓ) ∧
  exchange p.ℓ ((0,0) : WordPair p.n) ≠ exchange p.ℓ ((1,0) : WordPair p.n) ∧
  exchange p.ℓ ((0,0) : WordPair p.n) ≠ exchange p.ℓ ((0,1) : WordPair p.n)

/-- Joint inputs for both implications of the list converse. -/
@[expose] def Shared (p : Params) (t : ℕ) :=
  ∃ (μ : Word p.m → WordPair p.n → ℝ) (D : Decoder p.n p.m),
    (∀ z, Source (μ z) 0) ∧ (∀ z s, 0 < μ z s → D s = some z) ∧
    PrivateList p false t μ D ∧ PrivateList p true t μ D

theorem one_applied :
    ∃ A C, 1 ≤ A ∧ 1 ≤ C ∧ SeedChecks A ∧ Single A C ∧
    (∀ m ℓ b M : ℕ, 2 ≤ m → 2 ≤ ℓ → 2 ≤ b → ∃ n : ℕ, M ≤ n ∧ ℓ ≤ n ∧
      let p : Params := ⟨n,m,ℓ,b⟩
      Room A C p ∧ Exchange p ∧ Used p) := by
  obtain ⟨A,h,seed,o⟩ := SplitState.one_report
  obtain ⟨C,c,u,v⟩ := single o
  refine ⟨A,C,h,c,seed_checks seed,u,?_⟩
  intro m ℓ b M i j k
  obtain ⟨n,z,w,r,_⟩ := admissible A C C 0 M i j k (le_refl 2)
  have a : ℓ ≤ n := w.2.2.2.2.1
  exact ⟨n,z,a,r,⟨protocol,speaks (by omega : 0 < n) (by omega : 0 < ℓ)⟩,
    use_one u v r (by change 1 ≤ ℓ;omega)⟩

/-- Choose both families first. The same parameters work at once for both
models and any prescribed extra allowance R in the batch inequalities. -/
theorem all_applied :
    ∃ A C B, 1 ≤ A ∧ 1 ≤ C ∧ 1 ≤ B ∧ SeedChecks A ∧ Single A C ∧ Series A B ∧
    (∀ m ℓ b t R M : ℕ, 2 ≤ m → 2 ≤ ℓ → 2 ≤ b → 2 ≤ t → ∃ n : ℕ, M ≤ n ∧
      let p : Params := ⟨n,m,ℓ,b⟩
      Inputs p t R ∧ Room A C p ∧ Exchange p ∧ Used p ∧ Shared p t ∧
      ¬ Permitted false (ask (n := n) (m := m) (ℓ := ℓ) true) ∧
      ∀ d : Bool, ManyRoom A B d p t ∧ Permitted d (ask (n := n) (m := m) (ℓ := ℓ) d) ∧
        ∃ (a : ℕ) (E : Encoder n m a) (D : Decoder n m), Several p d t E D) := by
  obtain ⟨A,h,seed,o,f⟩ := SplitState.all_programs
  obtain ⟨C,c,u,v⟩ := single o
  obtain ⟨B,e,s⟩ := series f
  refine ⟨A,C,B,h,c,e,seed_checks seed,u,s,?_⟩
  intro m ℓ b t R M i j k l
  obtain ⟨n,z,w,r,g⟩ := admissible A C B R M i j k l
  have a : ℓ ≤ n := w.2.2.2.2.1
  have x : 0 < n := by omega
  obtain ⟨_,E,D,y⟩ := use_many s (g true)
  exact ⟨n,z,w,r,⟨protocol,speaks x (by omega : 0 < ℓ)⟩,use_one u v r (by change 1 ≤ ℓ;omega),
    ⟨encoded E,D,y.2.1.1,y.2.1.2,y.2.2.1,y.1.2.2⟩,depends x,
    fun d => ⟨g d,permitted d,use_many s (g d)⟩⟩

end PolylogExtractors.Concrete

end

/-! ## Closed joint premises for privacy and batch statements -/

section

open Classical Finset
namespace PolylogExtractors.Concrete

open SplitState

theorem privacy_inputs :
    ∃ (n m ℓ b : ℕ) (μ : Word m → WordPair n → ℝ) (D : Decoder n m),
      1 ≤ m ∧ 1 ≤ b ∧ 1 ≤ ℓ ∧ ℓ ≤ n ∧
      (∀ z, Source (μ z) 0) ∧ (∀ z s, 0 < μ z s → D s = some z) ∧
      Private μ ℓ (1/(2:ℝ)^b) ∧ m = 4 ∧ ℓ = 3 ∧ b = 3 := by
  obtain ⟨_,_,_,_,_,_,u⟩ := one_applied
  obtain ⟨n,_,l,_,_,⟨_,E,D,_,h,v,_⟩,_⟩ := u 4 3 3 10 (by decide) (by decide) (by decide)
  exact ⟨n,4,3,3,encoded E,D,by decide,by decide,by decide,l,h.1,h.2,v,rfl,rfl,rfl⟩

/-- Both implications in the list converse have true antecedents on the
same law. The communication budget is nonzero and the list has four slots. -/
theorem many_inputs :
    ∃ (p : Params) (t : ℕ) (μ : Word p.m → WordPair p.n → ℝ) (D : Decoder p.n p.m),
      2 ≤ p.m ∧ 2 ≤ p.b ∧ 2 ≤ t ∧
      (∀ z, Source (μ z) 0) ∧ (∀ z s, 0 < μ z s → D s = some z) ∧
      PrivateList p false t μ D ∧ PrivateList p true t μ D ∧
      p.m = 4 ∧ p.ℓ = 3 ∧ p.b = 3 ∧ t = 4 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,u⟩ := all_applied
  obtain ⟨n,_,_,_,_,_,⟨μ,D,h,c,v,w⟩,_⟩ := u 4 3 3 4 1 10
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨⟨n,4,3,3⟩,4,μ,D,by norm_num,by norm_num,by decide,h,c,v,w,rfl,rfl,rfl,rfl⟩

/-- For each proposed constant, meet both numerical conditions before
specializing the batch sampler. This makes no claim about other inputs. -/
theorem batch_inputs :
    ∃ t : ℕ, 1 ≤ t ∧ t = 4 ∧ ∀ R : ℕ,
    ∃ p : Params, 1 ≤ p.n ∧ 1 ≤ p.m ∧ 1 ≤ p.b ∧ 2 ≤ p.ℓ ∧
      (t+1)*p.m+2*p.ℓ+2*p.b+R ≤ 2*p.n ∧
      p.m+p.ℓ+2*p.b+Nat.clog 2 (2*p.n)+R ≤ p.n ∧
      ∃ (a : ℕ) (E : Encoder p.n p.m a) (D : Decoder p.n p.m), ManyWorks p false t E D := by
  obtain ⟨_,_,_,_,_,_,_,_,_,u⟩ := all_applied
  refine ⟨4,by decide,rfl,?_⟩
  intro R
  obtain ⟨n,v,w,_,_,_,_,_,g⟩ := u 4 3 3 4 R 1 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_,_,a,E,D,q⟩ := g false
  exact ⟨⟨n,4,3,3⟩,v,by norm_num,by norm_num,by norm_num,w.2.2.2.2.2.1,w.2.2.2.2.2.2,a,E,D,q.1⟩

end PolylogExtractors.Concrete

end

/-! ## Testing the four-report sampler after the constant is fixed -/

section

open Classical Finset
namespace PolylogExtractors.Numeral

open SplitState

/-- Test the four-report sampler on a two-way exchange. -/
theorem batch_applied :
    ∃ t : ℕ, 1 ≤ t ∧ t = 4 ∧
    ∃ p : Params, 1 ≤ p.n ∧ 1 ≤ p.m ∧ 1 ≤ p.b ∧ 2 ≤ p.ℓ ∧
      (t+1)*p.m+2*p.ℓ+2*p.b+batchSlack t ≤ 2*p.n ∧
      p.m+p.ℓ+2*p.b+Nat.clog 2 (2*p.n)+batchSlack t ≤ p.n ∧
      ∃ (E : Encoder p.n p.m (2*p.n-p.m)) (D : Decoder p.n p.m),
        Concrete.Several p false t E D := by
  obtain ⟨t,i,e,u⟩ := Concrete.batch_inputs
  obtain ⟨p,n,m,b,l,g,r,_⟩ := u (batchSlack t)
  obtain ⟨E,D,v⟩ := SplitState.randomBatch t i p n m b g r
  exact ⟨t,i,e,p,n,m,b,l,g,r,E,D,v,Concrete.correct v.2.1,v.2.2,
    v.2.2 _ Concrete.protocol _ (Concrete.permitted false)⟩

private theorem exact_clog {x j : ℕ} (a : 2^j < x) (b : x ≤ 2^(j+1)) :
    Nat.clog 2 x = j+1 :=
  Nat.le_antisymm (Nat.clog_le_of_le_pow b)
    ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr a)

/-- At zero communication both inequalities are sharp on the same parameters. -/
theorem batch_verified :
    (3+1)*18+2*4+batchSlack 3 = 2*47 ∧
    18+2*4+Nat.clog 2 (2*47)+batchSlack 3 = 47 ∧
    ∃ (E : Encoder 47 18 76) (D : Decoder 47 18),
      ManyWorks ⟨47,18,0,4⟩ false 3 E D ∧ Concrete.CorrectLaw E D := by
  have c : batchSlack 3 = 14 := by
    unfold batchSlack
    exact exact_clog (j:=13) (by decide) (by decide)
  have d : Nat.clog 2 (2*47) = 7 := exact_clog (j:=6) (by decide) (by decide)
  have a : (3+1)*18+2*4+batchSlack 3 = 2*47 := by rw [c]
  have b : 18+2*4+Nat.clog 2 (2*47)+batchSlack 3 = 47 := by rw [d,c]
  obtain ⟨E,D,v⟩ := Verified.batch 3 (by decide) ⟨47,18,0,4⟩
    (by decide) (by decide) (by decide) a.le b.le
  exact ⟨a,b,E,D,v,Concrete.correct v.2.1⟩

/-- A copy, a fixed pair and a left translation on the same original states. -/
@[expose] def threeRequests (i : Fin 3) : LocalMaps 47 :=
  if i = 0 then (id,id) else if i = 1 then (fun _ => 0,fun _ => 0) else (fun x => x+1,id)

/-- Obtain a single simulator for the displayed three requests and apply
the converse to the same total decoder and correct encoding laws. -/
theorem oneToMany_verified :
    ∃ (μ : Word 18 → WordPair 47 → ℝ) (G : WordPair 47 → Word 18),
      (∀ z, Source (μ z) 0) ∧ (∀ z s, 0 < μ z s → G s = z) ∧
      CopySymbols 3 μ G (1/(2:ℝ)^4) ∧
      (∃ ρ : (Fin 3 → Option (Word 18)) → ℝ, Source ρ 0 ∧
        (∀ z, tv (marginalLaw (μ z) (decodedList G threeRequests))
          (marginalLaw ρ (substitute z)) ≤ 1/(2:ℝ)^4)) ∧
      (3+1)*(18-1)+2*4 ≤ 2*47+8 := by
  obtain ⟨_,_,E,D,y,c⟩ := batch_verified
  obtain ⟨f,g⟩ := Verified.oneToMany
  let G := fun s => (D s).getD 0
  have ok (z s) (h : 0 < Concrete.encoded E z s) : G s = z := by
    unfold G
    rw [c.2 z s h]
    rfl
  have v := f 47 18 3 4 (Concrete.encoded E) D c.1 c.2 y.2.2 0
  exact ⟨Concrete.encoded E,G,c.1,ok,v,v threeRequests,
    g 47 18 3 4 (by decide) (by decide) (by decide) _ G c.1 ok v⟩

end PolylogExtractors.Numeral

end

/-! ## A cubic numerator at a simple pole in a binary field -/

section

open Classical Finset
namespace PolylogExtractors.Numeral

open Polynomial Dense.Binary Dense.Weil

/-- In the degree-54 trinomial field the explicit bound is less than
one part in 2^18 of the size of the field. Division at the pole gives zero. -/
theorem character_applied :
    ∃ v : View, v.len = 54 ∧ Fintype.card v.F = 2^54 ∧
      |∑ z : v.F, sign (tr 54 (z^3 / (z-1)) = 0)| < (2:ℝ)^36 := by
  let v := base 3
  have h : Fintype.card v.F = 2^54 := v.card
  refine ⟨v,rfl,h,?_⟩
  refine lt_of_le_of_lt (Verified.characterSum (j:=3) (P:=X^3)
    (W:=X-C 1) (x:=1) h (by decide) ?_ ?_ rootMultiplicity_X_sub_C_self
    (by simp) _ ?_ ?_) ?_
  · simp
  · rw [natDegree_X_sub_C]; decide
  · intro z
    simp only [sign]
    split <;> norm_num
  · intro z _
    simp
  · norm_num [root]

end PolylogExtractors.Numeral

end

/-! ## The exact column threshold at two errors with four changes -/

section

open Classical Finset
namespace PolylogExtractors.Numeral

open Inst Inst.Lists

/-- Protected sums attain the maximum `m+d` bits, with surjective outputs limited to `m`. -/
@[expose] def ColumnMaximum (v : ListCase) (d : ℕ) :=
  (∃ F : Word v.n × Word v.n → Word (v.m+d),
    Measured v F ∧ Expanded.Protected v .sum F ∧ (v.onto .sum F ↔ d = 0)) ∧
  ∀ l, ∀ F : Word v.n × Word v.n → Word l,
    Expanded.Protected v .sum F → l ≤ v.m+d ∧ (v.onto .sum F → l ≤ v.m)

/-- A full alphabet is possible at the shorter endpoint. At the longer
endpoint a full alphabet fails even for the constant-column tests alone. -/
theorem column_applied :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ N : ℕ, ∃ j, N < j ∧
      Expanded.valid B (four j) ∧ Expanded.valid B (extra j) ∧
      (four j).m = j ∧ (extra j).m = j ∧
      ColumnMaximum (four j) 0 ∧ ColumnMaximum (extra j) 1 := by
  obtain ⟨B,b,t⟩ := Coordinates.column_bounds
  obtain ⟨A,_,_,_,_,_,_,_,_,⟨F,f,_⟩,_,⟨G,g,_⟩⟩ := lists_applied
  refine ⟨B,b,?_⟩
  intro N
  let s := 100*(2*(A+B))+34+N
  let j := 2^s
  have n : N < j := lt_of_le_of_lt (by unfold s; omega : N ≤ s) Nat.lt_two_pow_self
  have d : Expanded.valid (2*(A+B)) (extra j) :=
    Coordinates.sample_valid (by unfold s; omega)
  let i : Index A := ⟨j,by omega,Coordinates.sample_valid (by unfold s; omega)⟩
  have h : Expanded.valid B (four j) := eligible d (by omega) (by decide) le_rfl (by decide) le_rfl
  have r : Expanded.valid B (extra j) := Coordinates.sample_valid (by unfold s; omega)
  have a := f i
  have c := g i
  have w := a.1.column (by norm_num [gap])
  have u := c.1.column (by norm_num [gap])
  refine ⟨j,n,h,r,(four_case j).1,Coordinates.sample_m _ _ _,
    ⟨⟨F i,a.2.1,w,iff_of_true (a.2.2.2.mpr rfl) rfl⟩,?_⟩,
    ⟨⟨G i,c.2.1,u,iff_of_false ?_ (by decide)⟩,?_⟩⟩
  · intro l Y e
    have m := (t _ h l Y e).2.2 (.inr ⟨le_rfl,le_rfl⟩)
    exact ⟨m,fun _ => m⟩
  · intro o
    exact Nat.not_succ_le_self _ ((t _ r _ _ u).2.1 (.inr (.inr o)))
  intro l Y e
  have m := t _ r l Y e
  exact ⟨m.1,fun o => m.2.1 (.inr (.inr o))⟩

/-- For one report the same maximum follows for the larger class of
competitors that only meet the constant-column tests. -/
theorem column_verified :
    ∃ B : ℕ, 1 ≤ B ∧ ∃ j, 128 ≤ j ∧ j ≤ (test j 2 1).m ∧
      Expanded.valid B (test j 2 1) ∧ ColumnMaximum (test j 2 1) 0 := by
  obtain ⟨B,h,c⟩ := Verified.column
  obtain ⟨_,_,q⟩ := rational_verified
  obtain ⟨j,a,b,u,_,⟨F,r,w,f⟩,_⟩ := q B 128
  refine ⟨B,h,j,a,b,u,⟨F,w,r.column (by norm_num [gap]),iff_of_true f rfl⟩,?_⟩
  intro l G v
  have e := (c _ u l G v).2.2 (.inl rfl)
  exact ⟨e,fun _ => e⟩

end PolylogExtractors.Numeral

end

/-! ## Both communication converses on one encoding law -/

section

open Classical Finset
namespace PolylogExtractors.Numeral

open SplitState

theorem reports_applied :
    ∃ (p : Params) (t : ℕ) (μ : Word p.m → WordPair p.n → ℝ) (D : Decoder p.n p.m),
      p.m = 4 ∧ p.ℓ = 3 ∧ p.b = 3 ∧ t = 4 ∧
      (∀ z, Source (μ z) 0) ∧ (∀ z s, 0 < μ z s → D s = some z) ∧
      PrivateList p false t μ D ∧ PrivateList p true t μ D ∧ p.m ≤ p.n ∧
      (t+1)*(p.m-1)+2*p.ℓ+2*p.b ≤ 2*p.n+8 ∧ t*p.m+p.ℓ+2*p.b ≤ p.n+t+7 := by
  obtain ⟨p,t,μ,D,m,b,h,u,v,w,x,y,z,e,r⟩ := Concrete.many_inputs
  have j := SplitState.manyConverse.1 p t true b (by omega) μ D u v x
  obtain ⟨a,c⟩ := SplitState.manyConverse.2 p t m b h μ D u v
  exact ⟨p,t,μ,D,y,z,e,r,u,v,w,x,j,a w,c x⟩

open Concrete

/-- A single report with six message bits, two bits each way and error 1/16. -/
theorem coding_verified :
    ∃ A C n : ℕ, 1 ≤ A ∧ 1 ≤ C ∧ 64 ≤ n ∧ SeedChecks A ∧ Single A C ∧
      Room A C ⟨n,6,2,4⟩ ∧ Exchange ⟨n,6,2,4⟩ ∧ Used ⟨n,6,2,4⟩ := by
  obtain ⟨A,h,seed,o⟩ := Verified.coding
  obtain ⟨C,c,u,v⟩ := single o
  obtain ⟨n,z,_,r,_⟩ := admissible A C C 0 64
    (by decide : 2 ≤ 6) (le_refl 2) (by decide : 2 ≤ 4) (le_refl 2)
  exact ⟨A,C,n,h,c,z,seed_checks seed,u,r,⟨protocol,speaks (by omega : 0 < n) (by decide : 0 < 2)⟩,
    use_one u v r (by change 1 ≤ 2; decide)⟩

/-- The second request can depend on the first reply. Separately, the
feedback encoder gives both privacy premises on one law for three reports. -/
theorem feedback_verified :
    ∃ n : ℕ, 64 ≤ n ∧ Shared ⟨n,5,2,4⟩ 3 ∧
      ¬ Permitted false (ask (n:=n) (m:=5) (ℓ:=2) true) ∧
      ∃ A B C : ℕ, 1 ≤ A ∧ 1 ≤ B ∧ 1 ≤ C ∧ SeedChecks A ∧ Single A C ∧
        Room A C ⟨n,5,2,4⟩ ∧ Used ⟨n,5,2,4⟩ ∧ Series A B ∧
        (∀ d : Bool, ManyRoom A B d ⟨n,5,2,4⟩ 3 ∧
          Permitted d (ask (n:=n) (m:=5) (ℓ:=2) d) ∧
          ∃ (a : ℕ) (E : Encoder n 5 a) (D : Decoder n 5), Several ⟨n,5,2,4⟩ d 3 E D) := by
  obtain ⟨A,h,seed,o,f⟩ := Verified.feedback
  obtain ⟨C,c,u,v⟩ := single o
  obtain ⟨B,e,s⟩ := series f
  obtain ⟨n,z,_,r,g⟩ := admissible A C B 0 64
    (by decide : 2 ≤ 5) (le_refl 2) (by decide : 2 ≤ 4) (by decide : 2 ≤ 3)
  obtain ⟨_,E,D,y⟩ := use_many s (g true)
  exact ⟨n,z,⟨encoded E,D,y.2.1.1,y.2.1.2,y.2.2.1,y.1.2.2⟩,depends (by omega),
    A,B,C,h,e,c,seed_checks seed,u,r,use_one u v r (by change 1 ≤ 2; decide),s,
    fun d => ⟨g d,permitted d,use_many s (g d)⟩⟩

/-- For a single request the two views coincide since its history is empty. -/
private theorem first_report : ∃ n : ℕ, Shared ⟨n,18,0,4⟩ 1 := by
  have c : batchSlack 1 = 10 := by
    unfold batchSlack
    exact exact_clog (j:=9) (by decide) (by decide)
  have d : Nat.clog 2 (2*43) = 7 := exact_clog (j:=6) (by decide) (by decide)
  have a : (1+1)*18+2*4+batchSlack 1 ≤ 2*43 := by rw [c]; decide
  have b : 18+2*4+Nat.clog 2 (2*43)+batchSlack 1 = 43 := by rw [d,c]
  obtain ⟨E,D,v⟩ := Verified.batch 1 (by decide) ⟨43,18,0,4⟩
    (by decide) (by decide) (by decide) a b.le
  have h := correct v.2.1
  refine ⟨43,encoded E,D,h.1,h.2,v.2.2,?_⟩
  intro L w F _ z
  exact v.2.2 L w (fun l _ _ => F l 0 Fin.elim0) (.inr (fun _ _ _ _ => rfl)) z

/-- A quarter of a state for communication and the same for the message.
Both programs and the random construction work for unbounded accuracy.
The separate one-report example exercises the empty transcript. -/
theorem capacity_test :
    (∃ k : ℕ, Shared ⟨k,18,0,4⟩ 1 ∧ 18+2*4 ≤ k+8) ∧
    ∀ j : ℕ, ∃ k : ℕ, j+2 ≤ k ∧
      (∀ d : Bool, ∃ (a : ℕ) (E : Encoder (4*k) k a) (D : Decoder (4*k) k),
        ManyWorks ⟨4*k,k,k,j+2⟩ d 2 E D) ∧
      ∃ (E : Encoder (4*k) k (8*k-k)) (D : Decoder (4*k) k),
        ManyWorks ⟨4*k,k,k,j+2⟩ false 2 E D := by
  obtain ⟨_,A,C,_,_,fam,window⟩ := Verified.capacity
  constructor
  · obtain ⟨k,μ,D,h,c,u,w⟩ := first_report
    have e := SplitState.margins.1 ⟨k,18,0,4⟩ 1 false le_rfl
      (by decide : 1 ≤ 18) (by decide : 2 ≤ 4)
      (Nat.zero_le _) μ D h c u
    exact ⟨k,⟨μ,D,h,c,u,w⟩,e.1⟩
  intro j
  let b := j+2
  have hb : 2 ≤ b := by unfold b; omega
  obtain ⟨v,N,_,cost⟩ := window 2 4 (by decide) (by decide)
  let k := N + v*b + b
  let p : Params := ⟨4*k,k,k,b⟩
  obtain ⟨room,batch⟩ := cost p (by unfold p k; dsimp; omega)
    (by unfold p k; dsimp; omega) (by change 1 ≤ b; omega) (by unfold p k; dsimp; omega)
  refine ⟨k,by unfold k; omega,?_,?_⟩
  · intro d
    have r := room d (by cases d <;> norm_num [p] <;> omega)
    let i : ManyCases A C d := ⟨(p,2),r⟩
    obtain ⟨a,E,D,w,_⟩ := fam d
    exact ⟨a i,E i,D i,w i⟩
  rw [show 8*k = 2*(4*k) by ring]
  exact batch (by norm_num [p]; omega)

theorem reports_verified :
    (∃ k : ℕ, Shared ⟨k,18,0,4⟩ 1 ∧ 18 ≤ k) ∧
    ∃ n : ℕ, 64 ≤ n ∧ Shared ⟨n,5,2,4⟩ 3 ∧
      4*4+2*2+2*4 ≤ 2*n+8 ∧ 3*5+2+2*4 ≤ n+3+7 := by
  obtain ⟨k,μ,D₀,h₀,c₀,v₀,w₀⟩ := first_report
  have bound := Verified.reportsBound.1 ⟨k,18,0,4⟩ 1 false
    (by decide : 2 ≤ 4) le_rfl μ D₀ h₀ c₀ v₀
  refine ⟨⟨k,⟨μ,D₀,h₀,c₀,v₀,w₀⟩,bound⟩,?_⟩
  obtain ⟨n,z,⟨μ,D,h,c,v,w⟩,_⟩ := feedback_verified
  obtain ⟨q,r⟩ := Verified.reportsBound.2 ⟨n,5,2,4⟩ 3
    (by change 2 ≤ 5; decide) (by change 2 ≤ 4; decide) (by decide) μ D h c
  exact ⟨n,z,⟨μ,D,h,c,v,w⟩,q v,r w⟩

end PolylogExtractors.Numeral

end

/-! ## The short seed with a joint sign and an active translation -/

section

open Classical Finset
namespace PolylogExtractors.Numeral

open Sample

/-- The same constants allow both entropy inequalities at arbitrarily
large half-entropy inputs. One translated test works in both directions. -/
theorem seed_applied : ∃ A, 1 ≤ A ∧ Concrete.SeedChecks A := by
  obtain ⟨A,a,h⟩ := Verified.seed
  exact ⟨A,a,Concrete.seed_checks h⟩

end PolylogExtractors.Numeral

end

namespace PolylogExtractors.Numeral

open Classical Finset Polynomial Dense.Binary Dense.Weil

/-- In the degree-54 field, assigning i at the unique pole gives a nonreal sum. -/
theorem character_complex_applied :
    ∃ v : View, v.len = 54 ∧ Fintype.card v.F = 2^54 ∧
      let u (z : v.F) : ℂ :=
        if z = 1 then Complex.I else (sign (tr 54 (z^3 / (z-1)) = 0) : ℂ)
      (∑ z, u z).im = 1 ∧ ‖∑ z, u z‖ < (2:ℝ)^36 := by
  let v := base 3
  have h : Fintype.card v.F = 2^54 := v.card
  refine ⟨v,rfl,h,?_⟩
  intro u
  constructor
  · have hi (z : v.F) : (u z).im = if z = 1 then (1 : ℝ) else 0 := by
      by_cases hz : z = 1 <;> simp [u,hz]
    rw [Complex.im_sum]
    simp_rw [hi]
    simp
  · refine lt_of_le_of_lt (Verified.characterSumComplex (j:=3) (P:=X^3)
      (W:=X-C 1) (x:=1) h (by decide) ?_ ?_ rootMultiplicity_X_sub_C_self
      (by simp) u ?_ ?_) ?_
    · simp
    · rw [natDegree_X_sub_C]
      decide
    · intro z
      unfold u
      split
      · rw [Complex.norm_I]
      · rw [Complex.norm_real, Real.norm_eq_abs, sign]
        split <;> norm_num
    · intro z hz
      have hz' : z ≠ 1 := by simpa [sub_eq_zero] using hz
      simp [u,hz']
    · norm_num [root]

end PolylogExtractors.Numeral

/-! ## An actual sequence on which both limiting assertions apply -/

namespace PolylogExtractors.Numeral

open Filter SplitState
open scoped Topology

/-- Two reports and no communication. The rate is one eighth. The explicit
feedback and batch codes and the unrestricted sampler all have positive
limiting precision per state bit. Use the actual feedback laws in the upper bound. -/
theorem rates_applied :
    (∀ d : Bool, Achieves (fun _ => 0) (1/8) (fun p =>
      ∃ (a : ℕ) (E : Encoder p.n p.m a) (D : Decoder p.n p.m), ManyWorks p d 2 E D)) ∧
    Achieves (fun _ => 0) (1/8) (fun p =>
      ∃ (E : Encoder p.n p.m (2*p.n-p.m)) (D : Decoder p.n p.m), ManyWorks p false 2 E D) ∧
    (1/8 : ℝ) ≤ (1-0)/((2*2:ℕ):ℝ) := by
  obtain ⟨A,C,_,_,fam,H⟩ := Verified.achievableRates
  have hℓ : Tendsto (fun n : ℕ => ((0:ℕ):ℝ)/n) atTop (𝓝 0) := by
    simp
  obtain ⟨f,e,r⟩ := H 2 (by decide) 0 (fun _ => 0) (1/8)
    (by norm_num) hℓ (by norm_num)
  have ready (d : Bool) :
      Achieves (fun _ => 0) (1/8) (fun p =>
        ∃ (a : ℕ) (E : Encoder p.n p.m a) (D : Decoder p.n p.m), ManyWorks p d 2 E D) := by
    have h : Achieves (fun _ => 0) (1/8) (fun p => ManyRoom A C d p 2) := by
      cases d
      · exact e (by norm_num)
      · exact f (by norm_num)
    obtain ⟨v,hv,hR,hb,ok⟩ := h
    obtain ⟨a,E,D,good,_⟩ := fam d
    refine ⟨v,hv,hR,hb,?_⟩
    filter_upwards [ok] with n hn
    obtain ⟨h₁,h₂,h₃,room⟩ := hn
    let i : ManyCases A C d := ⟨(⟨n,⌊2*(1/8:ℝ)*n⌋₊,0,n/v⟩,2),room⟩
    exact ⟨h₁,h₂,h₃,a i,E i,D i,good i⟩
  refine ⟨ready,r (by norm_num),?_⟩
  obtain ⟨v,hv,limR,_,ok⟩ := ready true
  refine Verified.capacityUpper 2 true (fun _ => 0) (fun n => ⌊2*(1/8:ℝ)*n⌋₊)
    0 (1/8) (by decide) (by norm_num) hℓ limR ?_
  filter_upwards [ok,eventually_ge_atTop (2*v)] with n h hn
  obtain ⟨_,hm,_,a,E,D,g⟩ := h
  have c := Concrete.correct g.2.1
  exact ⟨hm,n/v,Concrete.encoded E,D,(Nat.le_div_iff_mul_le hv).2 hn,c.1,c.2,g.2.2⟩

end PolylogExtractors.Numeral
