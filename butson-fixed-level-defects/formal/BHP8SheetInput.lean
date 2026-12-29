module

public import BHP8OcticGrid
public import BHP8SheetAxes
public import BHP8SheetCycle

public section

/- The entire input of Rotation.receive follows from coefficient rows
   on the two fixed physical generators and eight integral traces. -/
namespace Butson.EightMoment.Exact
open Butson.EightMoment.Rotation (Partition U V Input three)

/-- Exact orthogonal splitting of the 36-dimensional seed space. -/
structure CheckedSplit (K L M : Sheet) : Prop where
  /-- The first rotation projection has rank nine. -/
  fst : CheckedProjection K 9
  /-- The second rotation projection has rank nine. -/
  snd : CheckedProjection L 9
  /-- The common complement has rank eighteen. -/
  fin : CheckedProjection M 18
  /-- The two rotation projections have zero product. -/
  kl : EqualRows (product K L) nullSheet
  /-- The first projection annihilates the complement. -/
  km : EqualRows (product K M) nullSheet
  /-- The second projection annihilates the complement. -/
  lm : EqualRows (product L M) nullSheet
  /-- The three projections sum to the identity on the seed coordinates. -/
  cover : EqualRows (combine (combine K L) M) unitSheet

theorem split_of_rows {K L M : Sheet} (d : CheckedSplit K L M) :
    Partition (unpack (root 8) K) (unpack (root 8) L) (unpack (root 8) M) := by
  refine ⟨project d.fst,project d.snd,project d.fin,?_,?_,?_,?_⟩
  · simpa only [unpack_null] using read_multiply fourth K L nullSheet d.kl
  · simpa only [unpack_null] using read_multiply fourth K M nullSheet d.km
  · simpa only [unpack_null] using read_multiply fourth L M nullSheet d.lm
  · simpa only [unpack_combine,unpack_unit] using read_rows (root 8) d.cover

/-- The projection commutes with the given Galois twist of the Berezin operator. -/
@[expose] def Reduces (K : Sheet) (u : (ZMod 8)ˣ) : Prop :=
  EqualRows (product K (letter u)) (product (letter u) K)

theorem commutes {K : Sheet} {u : (ZMod 8)ˣ} (h : Reduces K u) :
    unpack (root 8) K * B u = B u * unpack (root 8) K := by
  simpa only [unpack_product fourth,unpack_letter] using
    read_rows (root 8) (A := product K (letter u)) (B := product (letter u) K) h

/-- Exact projection, axis and finite-order matrices for the seed. -/
structure Panels where
  /-- Projection onto the first rotation block. -/
  K : Sheet
  /-- Projection onto the second rotation block. -/
  L : Sheet
  /-- Projection onto the common complement of both rotation blocks. -/
  M : Sheet
  /-- First-axis projection for the block of cosine `-2/3`. -/
  R : Sheet
  /-- Map to the second axis in the first rotation block. -/
  W : Sheet
  /-- Transverse map in the first rotation block. -/
  J : Sheet
  /-- First-axis projection for the quarter-turn block. -/
  R₂ : Sheet
  /-- Map to the second axis in the quarter-turn block. -/
  W₂ : Sheet
  /-- Transverse map in the quarter-turn block. -/
  J₂ : Sheet
  /-- First power of the untwisted operator on the complement. -/
  T₁ : Sheet
  /-- Second power of the untwisted operator on the complement. -/
  T₂ : Sheet
  /-- Third power of the untwisted operator on the complement. -/
  T₃ : Sheet

/-- Exact matrix conditions realizing the invariant splitting and its actions. -/
structure Checked (a : Panels) : Prop where
  /-- All three blocks are orthogonal and exhaust the phase space. -/
  part : CheckedSplit a.K a.L a.M
  /-- The first rotation projection commutes with the original generator. -/
  ku : Reduces a.K 1
  /-- The second rotation projection commutes with the original generator. -/
  lu : Reduces a.L 1
  /-- The complementary projection commutes with the original generator. -/
  mu : Reduces a.M 1
  /-- The first rotation projection commutes with the exponent-three twist. -/
  kv : Reduces a.K three
  /-- The second rotation projection commutes with the exponent-three twist. -/
  lv : Reduces a.L three
  /-- The complementary projection commutes with the exponent-three twist. -/
  mv : Reduces a.M three
  /-- The complementary action has period dividing four and specified traces. -/
  cyc : CheckedCycle a.M a.T₁ a.T₂ a.T₃
  /-- Gram relations for the axes at inner product `-1/5`. -/
  g1 : CheckedGram firstCoeffs a.K a.R a.W a.J
  /-- First-block generator actions with cosine `-2/3`. -/
  a1 : CheckedAction firstCoeffs (letter 1) (letter three) a.R a.W a.J
  /-- Gram relations for the axes at inner product `1/3`. -/
  g2 : CheckedGram secondCoeffs a.L a.R₂ a.W₂ a.J₂
  /-- The two negated generators act by quarter-turns on the second block. -/
  a2 : CheckedAction secondCoeffs (opposite (letter 1)) (opposite (letter three))
    a.R₂ a.W₂ a.J₂

theorem checked_input {a : Panels} (d : Checked a) :
    Input (unpack (root 8) a.K) (unpack (root 8) a.L) (unpack (root 8) a.M)
      (unpack (root 8) a.R) (unpack (root 8) a.W) (unpack (root 8) a.J)
      (unpack (root 8) a.R₂) (unpack (root 8) a.W₂) (unpack (root 8) a.J₂) := by
  have cyc := cycle_of_rows d.cyc
  refine ⟨split_of_rows d.part,commutes d.ku,commutes d.lu,commutes d.mu,
    commutes d.kv,commutes d.lv,commutes d.mv,cyc.uv,cyc.fourth,cyc.tr1,cyc.tr2,cyc.tr3,
    gram_of_rows first_values d.part.fst d.g1,?_,gram_of_rows second_values d.part.snd d.g2,?_⟩
  · simpa only [unpack_letter,U,V] using action_of_rows first_values d.a1
  · simpa only [opposite_eq,unpack_letter,U,V] using action_of_rows second_values d.a2

end Butson.EightMoment.Exact
