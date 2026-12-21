module

public import PECodecReadBack

public section
noncomputable section

/-! # A bijection before the auxiliary message bits are dropped -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Machine
variable {p : Format}

@[expose] def place (B : Machine p) (z : Word p.m) (X : p.State) (V : Word p.q)
    (t : Word p.e) (r : Word (p.x-p.M)) : p.State :=
  let s := window p.d 0 t
  let P := B.H (B.T s V) X.1
  let y := B.prescribe (B.T s X.1.2) V (B.mate z P) r
  ((y,V),B.peel X (y,V) t)

@[expose] def make (B : Machine p) (z : Word p.m) (w : p.Tape) : p.State × p.State :=
  (w.1,B.place z w.1 w.2.1 w.2.2.1 w.2.2.2)

@[expose] def unpack (B : Machine p) (X Y : p.State) : p.Tape :=
  (X,Y.1.2,B.whole X Y,B.free (B.T (B.key X Y) X.1.2) Y.1)

theorem placed (B : Machine p) (z : Word p.m) (X : p.State) (V : Word p.q)
    (t : Word p.e) (r : Word (p.x-p.M)) :
    B.decode X (B.place z X V t r) = some z := by
  rw [decode,decodeAt,mate_iff]
  simp only [place,answerAt,key,B.right,B.dictated]

theorem unpack_make (B : Machine p) (z : Word p.m) (w : p.Tape) :
    B.unpack (B.make z w).1 (B.make z w).2 = w := by
  obtain ⟨X,V,t,r⟩ := w
  simp only [unpack,make,place,B.right,key,free_after]

theorem make_unpack (B : Machine p) {z : Word p.m} (X Y : p.State)
    (h : B.decode X Y = some z) : B.make z (B.unpack X Y) = (X,Y) := by
  rw [decode,decodeAt,mate_iff,answerAt,answerAt] at h
  unfold key at h
  simp only [make,unpack,place,key,← h,B.recover,Prod.mk.eta,B.left]

theorem exact_tape (B : Machine p) (z : Word p.m) :
    ∃ e : p.Tape ≃ {s : p.State × p.State // B.decode s.1 s.2 = some z},
      ∀ w, (e w).val = B.make z w := by
  refine ⟨⟨fun w => ⟨B.make z w,B.placed _ _ _ _ _⟩,fun s => B.unpack s.val.1 s.val.2,
      B.unpack_make z,?_⟩,fun _ => rfl⟩
  exact fun s => Subtype.ext (B.make_unpack _ _ s.property)

end Machine

end PolylogExtractors.SplitState

end

/-! ## Removing auxiliary message bits preserves the uniform fibres -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

/-- The layouts only group consecutive bits and transport the sizes. -/
structure Layout (p : Format) (n m f t : ℕ) where
  state : Word n ≃ p.State
  message : Word m × Word f ≃ Word p.m
  tape : Word t ≃ Word f × p.Tape

variable {p : Format} {n m f t : ℕ}

/-- Perfect correctness with exactly one tape for each point of the fibre. -/
@[expose] def Exact (E : Encoder n m t) (D : Decoder n m) :=
  ∀ z, ∃ e : Word t ≃ {s : WordPair n // D s = some z}, ∀ w, (e w).val = E z w

namespace Layout

variable (L : Layout p n m f t) (B : Machine p)

@[expose] def recover (h : Word p.m) : Word m := (L.message.symm h).1

@[expose] def encode (z : Word m) (w : Word t) : WordPair n :=
  let u := L.tape w
  let v := B.make (L.message (z,u.1)) u.2
  (L.state.symm v.1,L.state.symm v.2)

@[expose] def decode (s : WordPair n) :=
  (B.decode (L.state s.1) (L.state s.2)).map L.recover

theorem restore (z : Word m) (w : Word t) :
    L.decode B (L.encode B z w) = some z := by
  simp only [decode,encode,Equiv.apply_symm_apply]
  rw [Machine.make,B.placed]
  simp [recover]

theorem complete (z : Word m) (s : WordPair n) (h : L.decode B s = some z) :
    ∃! w, L.encode B z w = s := by
  let X := L.state s.1
  let Y := L.state s.2
  change (B.decode X Y).map L.recover = some z at h
  obtain ⟨a,u,v⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨⟨z',r⟩,rfl⟩ := L.message.surjective a
  simp only [recover,Equiv.symm_apply_apply] at v
  subst z'
  refine ⟨L.tape.symm (r,B.unpack X Y),?_,?_⟩
  · simp only [encode,Equiv.apply_symm_apply,B.make_unpack _ _ u]
    simp [X,Y]
  intro w e
  have a : B.make (L.message (z,(L.tape w).1)) (L.tape w).2 = (X,Y) := by
    simpa only [encode,Equiv.apply_symm_apply] using
      congrArg (fun t : WordPair n => (L.state t.1,L.state t.2)) e
  have c : B.decode X Y = some (L.message (z,(L.tape w).1)) := by
    have q := congrArg (fun t => B.decode t.1 t.2) a.symm
    exact q.trans (B.placed _ _ _ _ _)
  have b := (Prod.mk.inj (L.message.injective (Option.some.inj (c.symm.trans u)))).2
  apply L.tape.injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext b
  have d := congrArg (fun t => B.unpack t.1 t.2) a
  exact (B.unpack_make _ _).symm.trans d

theorem bijective : Exact (L.encode B) (L.decode B) := by
  intro z
  let e : Word t → {s : WordPair n // L.decode B s = some z} :=
    fun w => ⟨L.encode B z w,L.restore B z w⟩
  have a : Function.Bijective e := by
    refine ⟨fun x y h => (L.complete B z _ (L.restore B z y)).unique
      (congrArg Subtype.val h) rfl,?_⟩
    intro s
    obtain ⟨w,g,_⟩ := L.complete B z s.val s.property
    exact ⟨w,Subtype.ext g⟩
  exact ⟨Equiv.ofBijective e a,fun _ => rfl⟩

end Layout

end PolylogExtractors.SplitState

end

/-! ## Exact uniform sampling on the entire decoding fibre -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Exact
variable {n m t : ℕ} {E : Encoder n m t} {D : Decoder n m}

theorem correct (u : Exact E D) (z : Word m) (r : Word t) : D (E z r) = some z := by
  obtain ⟨e,h⟩ := u z
  rw [← h]
  exact (e r).property

theorem uniform (u : Exact E D) (z : Word m) (s : WordPair n) :
    marginalLaw (fair t) (E z) s =
      if D s = some z then 1/(Nat.card {x : WordPair n // D x = some z} : ℝ) else 0 := by
  obtain ⟨e,h⟩ := u z
  by_cases b : D s = some z
  · let x : {x : WordPair n // D x = some z} := ⟨s,b⟩
    obtain ⟨r,v⟩ := e.surjective x
    have a (l : Word t) : E z l = s ↔ l = r := by
      rw [← h,← e.injective.eq_iff,v]
      exact ⟨fun g => Subtype.ext g,fun g => congrArg Subtype.val g⟩
    rw [ite_eq_left b,← Nat.card_congr e,Nat.card_eq_fintype_card,TV.card_real]
    simp [marginalLaw,a,fair]
  have a (r : Word t) : E z r ≠ s := fun t => b (t ▸ u.correct z r)
  simp [marginalLaw,a,b]

end Exact

end PolylogExtractors.SplitState

end

/-! ## Bit layouts and the exact tape length -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Format

@[expose] def length (p : Format) := p.n+(p.q+(p.e+(p.x-p.M)))

@[expose] def coreBits (p : Format) : p.Core ≃ Word (p.x+p.q) := Fin.appendEquiv _ _

@[expose] def stateBits (p : Format) : p.State ≃ Word p.n :=
  (Equiv.prodCongr p.coreBits (Equiv.refl (Word p.e))).trans (Fin.appendEquiv _ _)

@[expose] def tapeBits (p : Format) : p.Tape ≃ Word p.length :=
  (Equiv.prodCongr p.stateBits
    ((Equiv.prodCongr (Equiv.refl _) (Fin.appendEquiv p.e (p.x-p.M))).trans
      (Fin.appendEquiv _ _))).trans (Fin.appendEquiv _ _)

theorem length_eq (p : Format) : p.length + p.M = 2*p.n := by
  have := p.fits
  unfold length n M
  omega

@[expose] def warp {a b : ℕ} (e : a = b) : Word a ≃ Word b :=
  ⟨Strip.relabel e,Strip.relabel e.symm,by cases e; exact fun _ => rfl,
    by cases e; exact fun _ => rfl⟩

@[expose] def layout (p : Format) {n m f : ℕ} (u : n = p.n) (v : m+f = p.m) :
    Layout p n m f (f+p.length) where
  state := (warp u).trans p.stateBits.symm
  message := (Fin.appendEquiv m f).trans (warp v)
  tape := (Fin.appendEquiv f p.length).symm.trans
    (Equiv.prodCongr (Equiv.refl _) p.tapeBits.symm)

end Format

end PolylogExtractors.SplitState

end

/-! ## Connecting padded words and field elements -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Salt
open Tower
variable {j : ℕ} {p : Format}

abbrev Kit (p : Format) := Word p.q → Word p.q → Word (p.e+(p.e+p.e))
abbrev Check (p : Format) := Word p.m → Word p.m → Word p.a

variable (c : p.e = deg j) (G : Kit p)

@[expose] def word {e : ℕ} (u : e = deg j) : Word e ≃ K j :=
  (Format.warp u).trans (bits j).symm.toEquiv

@[expose] def triple {e : ℕ} (u : e = deg j) : Word (e+(e+e)) ≃ Draw j :=
  (Fin.appendEquiv _ _).symm.trans (Equiv.prodCongr (word u)
    ((Fin.appendEquiv _ _).symm.trans (Equiv.prodCongr (word u) (word u))))

@[expose] def line (X : p.State) : Piece p.x j := (X.1.1,word c X.2)

@[expose] def atDraw (X Y : p.State) (w : Draw j) :=
  (word c).symm (read (line (p := p) c X) (line (p := p) c Y) w)

@[expose] def whole (X Y : p.State) :=
  atDraw (p := p) c X Y (triple c (G X.1.2 Y.1.2))

@[expose] def peel (X : p.State) (y : p.Core) (t : Word p.e) :=
  (word c).symm (undo (line (p := p) c X) y.1 (triple c (G X.1.2 y.2)) (word c t))

end Salt

end PolylogExtractors.SplitState

end

/-! ## Surjectivity on a prescribed initial block -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Index
variable {s n m k l u : ℕ} {H : Word s → Word n → Word m}

theorem append_zero (x : Word l) (q : ℕ) : window (l+q) 0 x = Fin.append x (0 : Word q) := by
  funext i
  cases i using Fin.addCases
  · simp only [Fin.append_left,window,zero_add,Fin.val_castAdd,Window.get]
  · simp only [Fin.append_right,window,zero_add,Fin.val_natAdd,digit,Pi.zero_apply]
    split
    · omega
    rfl

@[expose] def fix (l : ℕ) (E : Word s → Word n → Word m) :=
  Repair.replace (window (n := l) n 0) (window (n := l) n 0) (window m 0) E

theorem onto (hl : l ≤ n) (hm : m ≤ l) (E : Word s → Word n → Word m) (r : Word s) :
    Function.Surjective (fix l E r ∘ window n 0 : Word l → Word m) := by
  have g : Function.Surjective (window (n := n) m 0 ∘ window n 0 : Word l → Word m) := by
    intro z
    obtain ⟨x,hx⟩ := Window.onto hm z
    refine ⟨x,?_⟩
    rw [Function.comp_apply,← hx]
    funext i
    simpa only [window,zero_add,Fin.val_castLE] using
      (congrFun (Density.crop_pad hl x) (i.castLE hm)).trans (Window.get x (i.castLE hm)).symm
  exact (Repair.fills_replace ⟨g,g⟩ E r).1

theorem full (h : Strong H k (u+3)) (hk : k ≤ l) (hl : l ≤ n) : Strong (fix l H) k u :=
  Repair.changed_strength h (Compression.pad hl) (Compression.pad hl)
    (fun x y => Window.add x y _ _) (fun x y => Window.add x y _ _)
    (fun x y => Window.add x y _ _) hk

end Index

end PolylogExtractors.SplitState

end

/-! ## Charging the same exceptional seeds for a shorter output -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Index
open Readout Repair Lengths
variable {s n m k l u a d : ℕ} {H : Word s → Word n → Word m}

theorem truncated (h : Strong H k (u+3)) (hk : k ≤ l) (hl : l ≤ n)
    (hp : Sound (fun r x => window d 0 (H r x)) a (1 / (2:ℝ)^(u+3))) :
    Sound (fun r x => window d 0 (fix l H r x)) a (1 / (2:ℝ)^u) := by
  intro p e
  let L := window (n := l) n 0
  obtain ⟨T,r,w⟩ := TV.optimal (fair s) p (fun _ _ => 1) (fun z _ => z)
    (fun z x => window d 0 (fix l H z x))
  have a₁ : TV.score (fair s) p (fun _ _ => 1) (fun z _ => z)
      (fun z x => window d 0 (H z x)) T ≤ 1/(2:ℝ)^(u+3) :=
    (TV.bounded r).trans (hp p e)
  have t (z : Word s) :
      ∑ x, p x*(T z (window d 0 (fix l H z x))-avg (T z)) ≤
        (∑ x, p x*(T z (window d 0 (H z x))-avg (T z))) + bad (H z ∘ L) := by
    rw [← one_mul (bad _),← e.2.1,sum_mul,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (e.1 x)
    by_cases g : Function.Surjective (H z ∘ L)
    · unfold L at g
      simp [fix,replace,fills,bad,L,g]
    have b := (r z (window d 0 (fix l H z x))).2
    have c := (r z (window d 0 (H z x))).1
    rw [bad,ite_eq_right g]
    linarith
  rw [← w,hash_score]
  apply (Avg.mono t).trans
  rw [Avg.add,← hash_score]
  refine (add_le_add a₁ (bad_mass h L (Compression.pad hl)
    (fun x y => Window.add x y _ _) hk)).trans ?_
  rw [pow_add]
  field_simp
  norm_num

end Index

end PolylogExtractors.SplitState

end

/-! ## Independent seed blocks for the two answer lengths -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Index
open Readout

variable {n j m s k l u h : ℕ} {A : Word s → Word n → Word j}
    {E : Word s → Word n → Word (m-j)}

@[expose] def both (m : ℕ) (A : Word s → Word n → Word j)
    (E : Word s → Word n → Word (m-j)) (z : Word (s+s)) (x : Word n) :=
  window m 0 (extend A E z x)

theorem both_strong (hj : j ≤ m) (ha : Strong A h (u+5)) (he : Strong E l (u+5))
    (hk : h ≤ k) (hl : j + l + (u+5) ≤ k) : Strong (both m A E) k (u+3) := by
  refine ⟨fun z x y => ?_,?_⟩
  · simp only [both,extend,ha.1,he.1,Net.plus,Window.add]
  have f : Sound A k (1 / (2:ℝ)^(u+5)) := Sound.mono ha.2 hk le_rfl
  have g : Sound E l (1 / (2:ℝ)^(u+5)) := he.2
  have r := prefix_sound (D := m) (extend_sound f g hl (by positivity)) (by omega)
  apply Sound.mono r le_rfl
  simp only [pow_add]
  field_simp
  norm_num

theorem both_prefix (hj : j ≤ m) (ha : Strong A h (u+5)) :
    Sound (fun r x => window j 0 (both m A E r x)) h (1 / (2:ℝ)^(u+3)) := by
  have eq (z : Word (s+s)) (x : Word n) :
      window j 0 (both m A E z x) = A (window s 0 z) x := by
    have take (y : Word (j+(m-j))) : window j 0 (window m 0 y) = window j 0 y := by
      funext i
      simpa only [window,zero_add,Fin.val_castLE] using Window.get (window m 0 y) (i.castLE hj)
    rw [both,take,extend,Lengths.appended]
  simp only [eq]
  apply Sound.mono (pad_sound (E := A) ha.2 (Nat.le_add_right s s)) le_rfl
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

end Index

end PolylogExtractors.SplitState

end
