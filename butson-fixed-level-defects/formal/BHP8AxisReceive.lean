module

public import BHP8SixMoment
public import BHP8AxisAction
public import BHP8AxisSplit

public section

/- Receiver for the actual ordered labels. There is no proof here
   of the finite Input, of group density, or of a Haar moment. -/
noncomputable section

namespace Butson.EightMoment.Rotation
open scoped ComplexConjugate

/-- The self-inverse unit three modulo eight. -/
@[expose] def three : (ZMod 8)ˣ := ⟨3,3,by decide,by decide⟩
/-- Berezin matrix of the eighth-root seed. -/
@[expose] def U : Mat Cell := B 1
/-- Berezin matrix of the twist by the unit three modulo eight. -/
@[expose] def V : Mat Cell := B three

variable {K L M R W J R₂ W₂ J₂ : Mat Cell}

/-- Invariant splitting, finite-order action and the two rotation systems for the seed. -/
structure Input (K L M R W J R₂ W₂ J₂ : Mat Cell) : Prop where
  /-- The three projections give an orthogonal decomposition. -/
  part : Partition K L M
  /-- The untwisted action commutes with the first rotation projection. -/
  ku : K*U = U*K
  /-- The untwisted action commutes with the second rotation projection. -/
  lu : L*U = U*L
  /-- The untwisted action commutes with the complementary projection. -/
  mu : M*U = U*M
  /-- The third-power twist commutes with the first rotation projection. -/
  kv : K*V = V*K
  /-- The third-power twist commutes with the second rotation projection. -/
  lv : L*V = V*L
  /-- The third-power twist commutes with the complementary projection. -/
  mv : M*V = V*M
  /-- The two operators act inversely on the complement. -/
  uv : U*V*M = M
  /-- The fourth power acts trivially on the complement. -/
  fourth : U^4*M = M
  /-- On the complement the untwisted operator has trace ten. -/
  tr1 : (U*M).trace = 10
  /-- Its square on the complement also has trace ten. -/
  tr2 : (U^2*M).trace = 10
  /-- Its cube has trace ten, completing the nonidentity trace data. -/
  tr3 : (U^3*M).trace = 10
  /-- Gram data for the first rotation block with axis parameter `-1/5`. -/
  g1 : Gram K R W J (-2/3) (-1/5)
  /-- Actions of both generators on the first block with cosine `-2/3`. -/
  a1 : Action U V R W J (-2/3) (-1/5)
  /-- Gram data for the second rotation block with axis parameter `1/3`. -/
  g2 : Gram L R₂ W₂ J₂ 0 (1/3)
  /-- The negated generators act by quarter-turns on the second block. -/
  a2 : Action (-U) (-V) R₂ W₂ J₂ 0 (1/3)

private theorem properFirst : Proper (-2/3) (-1/5) := by
  constructor
  · change conj (-1/5 : ℂ) = _
    have e : (-1/5 : ℂ) = ((-1/5 : ℝ) : ℂ) := by norm_num
    rw [e,Complex.conj_ofReal]
  · norm_num
  · norm_num [area]

private theorem properSecond : Proper 0 (1/3) := by
  constructor
  · change conj (1/3 : ℂ) = _
    have e : (1/3 : ℂ) = ((1/3 : ℝ) : ℂ) := by norm_num
    rw [e,Complex.conj_ofReal]
  · norm_num
  · norm_num [area]

/-- Dimension, coordinate inversion and generator actions in a nine-dimensional rotation block. -/
@[expose] def Chart (K R W J A D : Mat Cell) (c t : ℂ) : Prop :=
  Module.finrank ℂ (block K) = 9 ∧ Module.finrank ℂ (block R) = 3 ∧
  ∃ e : Triple R ≃ₗ[ℂ] block K,
    (∀ v : Triple R, (e v).val = mix R W J v.1.val v.2.1.val v.2.2.val) ∧
    (∀ w : block K, let x := e.symm w; extract R W J c t w.val = (x.1.val,x.2.1.val,x.2.2.val)) ∧
    ∀ v : Triple R,
      A.mulVec (e v).val = (e (aboutFirst c t v)).val ∧
      D.mulVec (e v).val = (e (aboutSecond c t v)).val

private theorem chart {c t : ℂ} {A D : Mat Cell}
    (g : Gram K R W J c t) (h : Proper c t) (a : Action A D R W J c t) :
    Chart K R W J A D c t :=
  ⟨g.whole.dimension,g.pole.dimension,frame g h,fun _ => rfl,
    read_back g h,intertwine g h a⟩

private theorem cyclic (d : Input K L M R W J R₂ W₂ J₂) : V*M = U^3*M := by
  have v : M*(V*M) = V*M := by rw [← mul_assoc,d.mv,mul_assoc,d.part.fin.idem]
  calc
    V*M = U^4*(V*M) := by
      calc
        V*M = M*(V*M) := v.symm
        _ = (U^4*M)*(V*M) := by rw [d.fourth]
        _ = U^4*(V*M) := by rw [mul_assoc,v]
    _ = U^3*M := by
      rw [show U^4 = U^3*U from pow_succ U 3,mul_assoc,← mul_assoc U V M,d.uv]

private theorem not_identity (p : Projection M 18) {A : Mat Cell}
    (h : (A*M).trace = 10) : A*M ≠ M := by
  intro eq
  rw [eq,p.tr] at h
  norm_num at h

theorem receive (d : Input K L M R W J R₂ W₂ J₂) :
    Aligned d.part U ∧ Aligned d.part V ∧
    Chart K R W J U V (-2/3) (-1/5) ∧
    Chart L R₂ W₂ J₂ (-U) (-V) 0 (1/3) ∧
    Module.finrank ℂ (block M) = 18 ∧
    V*M = U^3*M ∧ U^4*M = M ∧ U*M ≠ M ∧ U^2*M ≠ M ∧ U^3*M ≠ M :=
  ⟨align d.part d.ku d.lu d.mu,align d.part d.kv d.lv d.mv,
   chart d.g1 properFirst d.a1,chart d.g2 properSecond d.a2,d.part.fin.dimension,
   cyclic d,d.fourth,not_identity d.part.fin d.tr1,not_identity d.part.fin d.tr2,
   not_identity d.part.fin d.tr3⟩

end Butson.EightMoment.Rotation
