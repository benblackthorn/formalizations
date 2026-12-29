module

public import Order25PrintedRowKernelFourierStatement
public import Order25OriginalProjectiveKernelAlignment
import Order25LinesEntries
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Prove the Fourier criterion using the row translation kernel. -/

public section

noncomputable section
namespace LegendrePairs.Order25.FifthCensus.ProjectiveRows

open GapData (F phase)
open GapPair.Projected.FourierRigidity (literalMoves)
open GapPair.Projected.FourierRigidity.TableProjective
  (Moves ProjectiveWord Word anchor readWord wordClass)
open LegendrePairs.Order25.Lines (A Fourier normal tone tone_add tone_unit)

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

private theorem dim_cases (d : ℕ) (hd : d ≤ 2) : d = 0 ∨ d = 1 ∨ d = 2 := by
  cases d with
  | zero => exact Or.inl rfl
  | succ d =>
    cases d with
    | zero => exact Or.inr (Or.inl rfl)
    | succ d =>
      have hd₀ : d ≤ 0 := Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hd)
      have hz : d = 0 := Nat.eq_zero_of_le_zero hd₀
      exact Or.inr (Or.inr (congrArg (fun n : ℕ => n.succ.succ) hz))

private theorem kernel_orders (e : Axis → Word) :
    Nat.card (OriginalRowKernel e) = 1 ∨ Nat.card (OriginalRowKernel e) = 5 ∨
      Nat.card (OriginalRowKernel e) = 25 := by
  let d := Module.finrank F ↥(rowKernelSubspace e)
  have hPow : Nat.card (OriginalRowKernel e) = 5 ^ d :=
    (Nat.card_congr (projectiveKernelEquiv e)).trans (rowKernelSubspace_card_pow e)
  have hSub : Nat.card ↥(rowKernelSubspace e) = 5 ^ d := rowKernelSubspace_card_pow e
  have hp : (5:ℕ)^d ≤ 5^2 := by
    rw [← hSub]
    exact rowKernelSubspace_card_le e
  have hd : d ≤ 2 := (Nat.pow_le_pow_iff_right (a := 5) (by decide)).mp hp
  have ds := dim_cases d hd
  rcases ds with h | h | h
  · exact Or.inl (by rw [hPow, h]; rfl)
  · exact Or.inr (Or.inl (by rw [hPow, h]; rfl))
  · exact Or.inr (Or.inr (by rw [hPow, h]; rfl))

private theorem zero_class_moves (e : Axis → Word) : Moves e (wordClass 0) := by
  have at_row (i : Axis) : wordClass (e i) =
      wordClass (fun j => e i j + readWord (wordClass 0) j) :=
    ((translateClass_fixed_iff (wordClass (e i)) (wordClass 0)).mpr rfl).symm.trans
      (translate_original_word (e i) (wordClass 0))
  exact ⟨fun i => ⟨i, at_row i⟩, fun i => ⟨i, at_row i⟩⟩

private theorem kernel_card_ne_one (e : Axis → Word)
    (h : ∃ q : ProjectiveWord, Moves e q ∧ q ≠ wordClass 0) :
    Nat.card (OriginalRowKernel e) ≠ 1 := by
  obtain ⟨q, hq, hn⟩ := h
  intro hcard
  have hs := (Nat.card_eq_one_iff_unique.mp hcard).1
  exact hn (congrArg Subtype.val (hs.elim ⟨q, hq⟩ ⟨wordClass 0, zero_class_moves e⟩))

private theorem kernel_card_eq_one_iff (e : Axis → Word) :
    Nat.card (OriginalRowKernel e) = 1 ↔ ¬ ∃ q : ProjectiveWord, Moves e q ∧ q ≠ wordClass 0 := by
  constructor
  · intro hCard hNonzero
    exact kernel_card_ne_one e hNonzero hCard
  · intro h
    have hz (u : OriginalRowKernel e) : u.val = wordClass 0 := by
      classical
      by_contra hne
      exact h ⟨u.val, u.property, hne⟩
    let : Subsingleton (OriginalRowKernel e) :=
      ⟨fun u v => Subtype.ext ((hz u).trans (hz v).symm)⟩
    let : Nonempty (OriginalRowKernel e) := ⟨⟨wordClass 0, zero_class_moves e⟩⟩
    exact Nat.card_unique

private theorem axis_finrank : Module.finrank F Axis = 2 := by
  change Module.finrank F (F × F) = 2
  simp [Module.finrank_prod]

private theorem eval_pair (p : Module.Dual F Axis) (x : Axis) :
    p x = x.2*p (0,1) + p (1,0)*x.1 := by
  have hx : x.1 • ((1,0) : Axis) + x.2 • ((0,1) : Axis) = x := by
    apply Prod.ext <;> simp [smul_eq_mul]
  calc
    p x = p (x.1 • ((1,0) : Axis) + x.2 • ((0,1) : Axis)) := congrArg p hx.symm
    _ = _ := by
      rw [map_add, map_smul, map_smul]
      change x.1*p (1,0) + x.2*p (0,1) = _
      ring

theorem originalKernel_standardFourier_entries {H : Square} (hB : butson H)
    {e : Axis → Word} (he : ReadsOriginal H e)
    (hK : Nat.card (OriginalRowKernel e) = 25) (i₀ : Axis) :
    ∃ R C : Equiv.Perm Axis, ∀ i j,
      rowKernelDephased e i₀ i j = A Fourier (R i) (C j) := by
  obtain ⟨r, hr⟩ := originalKernelRowIndex hB he hK i₀
  let L : ↥(rowKernelSubspace e) ≃ₗ[F] Axis :=
    LinearEquiv.ofFinrankEq _ _ ((rowKernel_finrank_two e hK).trans axis_finrank.symm)
  let coords (p : Module.Dual F ↥(rowKernelSubspace e)) : Axis :=
    (p (L.symm (0,1)), p (L.symm (1,0)))
  have eval (p : Module.Dual F ↥(rowKernelSubspace e)) (v : rowKernelSubspace e) :
      p v = A Fourier (L v) (coords p) := by
    have h := eval_pair (p.comp L.symm.toLinearMap) (L v)
    simpa [A, Fourier, coords] using h
  have cinj : Function.Injective coords := by
    intro p q h
    apply LinearMap.ext
    intro v
    rw [eval p v, eval q v, h]
  let cf : Axis → Axis := fun j => coords (columnKernelEval e j)
  have fi : Function.Injective cf := cinj.comp (columnKernelEval_injective hB he hK i₀)
  let C := Equiv.ofBijective cf ⟨fi, Finite.surjective_of_injective fi⟩
  refine ⟨r.trans L.toEquiv, C, fun i j => ?_⟩
  change rowKernelDephased e i₀ i j = A Fourier (L (r i)) (C j)
  rw [← columnKernelEval_of_hit e i₀ i (r i) (hr i) j]
  exact eval (columnKernelEval e j) (r i)

theorem originalKernel_standardFourier_ordinary {H : Square} (hB : butson H)
    {e : Axis → Word} (he : ReadsOriginal H e)
    (hK : Nat.card (OriginalRowKernel e) = 25) : ordinary standardFourierSquare H := by
  obtain ⟨R, C, same⟩ := originalKernel_standardFourier_entries hB he hK (0,0)
  refine ⟨R, C, (fun i => tone (e i (0,0) - e (0,0) (0,0))), (fun j => tone (e (0,0) j)),
    (fun _ => tone_unit _), (fun _ => tone_unit _), ?_⟩
  intro i j
  rw [he i j]
  change tone (e i j) =
    tone (A Fourier (R i) (C j)) * tone (e i (0,0) - e (0,0) (0,0)) * tone (e (0,0) j)
  rw [← tone_add, ← tone_add, ← same i j]
  apply congrArg tone
  unfold rowKernelDephased normal
  ring

private theorem normalized_word_moves (e : Axis → Word) {w : Word} (hw : w (0,0) = 0)
    (hm : Moves e (wordClass w)) : w ∈ rowKernelSubspace e := by
  change literalMoves (normal e) w
  have aw : anchor w = w := by
    funext j
    simp [anchor, hw]
  have hit (i j : Axis) (h : wordClass (e j) =
      wordClass (fun t => e i t + readWord (wordClass w) t)) (t : Axis) :
      normal e j t = normal e i t + w t := by
    have eq : anchor (e j) = anchor (fun x => e i x + readWord (wordClass w) x) :=
      Quotient.exact h
    have hv := congrFun eq t
    change normal e j t = (e i t + anchor w t) - (e i (0,0) + anchor w (0,0)) at hv
    rw [aw, hw, add_zero] at hv
    calc
      normal e j t = (e i t + w t) - e i (0,0) := hv
      _ = _ := by unfold normal; ring
  constructor
  · intro i
    obtain ⟨j, hj⟩ := hm.1 i
    exact ⟨j, hit i j hj⟩
  · intro j
    obtain ⟨i, hi⟩ := hm.2 j
    exact ⟨i, hit i j hi⟩

theorem anchored_subspace_word_moves (e : Axis → Word) (v : rowKernelSubspace e) :
    Moves e (wordClass v.val) := by
  have hm : literalMoves (normal e) v.val := v.property
  have hv : v.val (0,0) = 0 := rowKernelVector_anchor e v
  have aw : anchor v.val = v.val := by
    funext j
    simp [anchor, hv]
  have hit (i j : Axis) (h : ∀ k, normal e j k = normal e i k + v.val k) :
      wordClass (e j) = wordClass (fun k => e i k + readWord (wordClass v.val) k) := by
    apply Quotient.sound
    change anchor (e j) = anchor (fun k => e i k + anchor v.val k)
    rw [aw]
    funext k
    change normal e j k = (e i k + v.val k) - (e i (0,0) + v.val (0,0))
    rw [h k, hv]
    unfold normal
    ring
  exact ⟨fun i => by obtain ⟨j, h⟩ := hm.1 i; exact ⟨j, hit i j h⟩,
    fun j => by obtain ⟨i, h⟩ := hm.2 j; exact ⟨i, hit i j h⟩⟩

theorem originalKernel_two_plane (e : Axis → Word) (hK : Nat.card (OriginalRowKernel e) = 25) :
    ∃ P : Axis →ₗ[F] Word, Function.Injective P ∧
      ∀ v : Word, (∃ x : Axis, P x = v) ↔ v (0,0) = 0 ∧ Moves e (wordClass v) := by
  let b : Axis ≃ₗ[F] ↥(rowKernelSubspace e) :=
    (LinearEquiv.ofFinrankEq _ _ ((rowKernel_finrank_two e hK).trans axis_finrank.symm)).symm
  let P : Axis →ₗ[F] Word := (rowKernelSubspace e).subtype.comp b.toLinearMap
  have read (x : Axis) : P x = (b x).val := rfl
  refine ⟨P, ?_, ?_⟩
  · intro x y h
    exact b.injective (Subtype.ext ((read x).symm.trans (h.trans (read y))))
  · intro v
    constructor
    · rintro ⟨x, rfl⟩
      rw [read]
      exact ⟨rowKernelVector_anchor e (b x), anchored_subspace_word_moves e (b x)⟩
    · rintro ⟨hv, hm⟩
      let u : rowKernelSubspace e := ⟨v, normalized_word_moves e hv hm⟩
      refine ⟨b.symm u, ?_⟩
      rw [read, b.apply_symm_apply]

theorem originalKernel_regular_coset {H : Square} (hB : butson H)
    {e : Axis → Word} (he : ReadsOriginal H e) (hK : Nat.card (OriginalRowKernel e) = 25)
    (i₀ : Axis) (w : Word) :
    (∃ i : Axis, anchor (e i) = w) ↔
      ∃ v : Word, v (0,0) = 0 ∧ Moves e (wordClass v) ∧ w = anchor (e i₀) + v := by
  constructor
  · rintro ⟨i, hi⟩
    have on := (rowKernelOrbitAt_bijective_of_card25 hB he hK i₀).2
    obtain ⟨v, hv⟩ := on ⟨normal e i, ⟨i, rfl⟩⟩
    refine ⟨v.val, rowKernelVector_anchor e v, anchored_subspace_word_moves e v, ?_⟩
    have eq : (rowKernelOrbitAt e i₀ v).val = normal e i := congrArg Subtype.val hv
    rw [rowKernelOrbitAt_value] at eq
    exact hi.symm.trans eq.symm
  · rintro ⟨v, hv, mv, h⟩
    let x : rowKernelSubspace e := ⟨v, normalized_word_moves e hv mv⟩
    have hit := (rowKernelOrbitAt e i₀ x).property
    obtain ⟨i, hi⟩ := hit
    rw [rowKernelOrbitAt_value] at hi
    exact ⟨i, hi.trans h.symm⟩

theorem originalKernel_generator_word_alignment {H : Square} (hB : butson H)
    {e : Axis → Word} (he : ReadsOriginal H e) (hK : Nat.card (OriginalRowKernel e) = 25)
    (i₀ : Axis) (g h : Word) (ga : g (0,0) = 0) (ha : h (0,0) = 0)
    (gm : Moves e (wordClass g)) (hm : Moves e (wordClass h)) (hg : g ≠ 0) (hh : h ≠ 0) :
    ∃ R C : Equiv.Perm Axis,
      (∀ j, h (C j) = g j) ∧
      ∀ i j, rowKernelDephased e i₀ (R i) (C j) = rowKernelDephased e i₀ i j := by
  let u : rowKernelSubspace e := ⟨g, normalized_word_moves e ga gm⟩
  let v : rowKernelSubspace e := ⟨h, normalized_word_moves e ha hm⟩
  have un : u ≠ 0 := fun z => hg (congrArg Subtype.val z)
  have vn : v ≠ 0 := fun z => hh (congrArg Subtype.val z)
  obtain ⟨_, _, R, C, _, _, _, _, _, word_match, entries_match⟩ :=
    originalKernelGeneratorAlignment hB he hK i₀ un vn
  exact ⟨R, C, word_match, entries_match⟩

theorem originalRowKernelFourierNative :
  originalProjectiveRowsClaim ∧
  ∀ H : Square, butson H →
    ∀ e : Axis → Word, ReadsOriginal H e →
      (Nat.card (OriginalRowKernel e) = 1 ↔ ¬ ∃ q : ProjectiveWord, Moves e q ∧ q ≠ wordClass 0) ∧
      (Nat.card (OriginalRowKernel e) = 1 ∨ Nat.card (OriginalRowKernel e) = 5 ∨
        Nat.card (OriginalRowKernel e) = 25) ∧
      (Nat.card (OriginalRowKernel e) = 25 →
        ordinary standardFourierSquare H ∧
        (∃ P : Axis →ₗ[F] Word, Function.Injective P ∧
          ∀ v : Word, (∃ x : Axis, P x = v) ↔ v (0,0) = 0 ∧ Moves e (wordClass v)) ∧
        (∀ (i₀ : Axis) (w : Word),
          (∃ i : Axis, anchor (e i) = w) ↔
            ∃ v : Word, v (0,0) = 0 ∧ Moves e (wordClass v) ∧ w = anchor (e i₀) + v) ∧
        ∀ i₀ : Axis, ∃ R C : Equiv.Perm Axis,
          ∀ i j, (e i j - e i (0,0)) - (e i₀ j - e i₀ (0,0)) = A Fourier (R i) (C j)) ∧
      ((∃ q : ProjectiveWord, Moves e q ∧ q ≠ wordClass 0) →
        ¬ ordinary standardFourierSquare H → Nat.card (OriginalRowKernel e) = 5) ∧
      (Nat.card (OriginalRowKernel e) = 25 →
        ∀ (i₀ : Axis) (g h : Word), g (0,0) = 0 → h (0,0) = 0 →
          Moves e (wordClass g) → Moves e (wordClass h) → g ≠ 0 → h ≠ 0 →
          ∃ R C : Equiv.Perm Axis,
            (∀ j, h (C j) = g j) ∧
            ∀ i j, (e (R i) (C j) - e (R i) (0,0)) - (e i₀ (C j) - e i₀ (0,0)) =
              (e i j - e i (0,0)) - (e i₀ j - e i₀ (0,0))) := by
  refine ⟨originalProjectiveRows, ?_⟩
  intro H hB e he
  refine ⟨kernel_card_eq_one_iff e, kernel_orders e, ?_, ?_, ?_⟩
  · intro hK
    exact ⟨originalKernel_standardFourier_ordinary hB he hK, originalKernel_two_plane e hK,
      originalKernel_regular_coset hB he hK, originalKernel_standardFourier_entries hB he hK⟩
  · intro hK notFourier
    rcases kernel_orders e with h | h | h
    · exact (kernel_card_ne_one e hK h).elim
    · exact h
    · exact (notFourier (originalKernel_standardFourier_ordinary hB he h)).elim
  · intro hK
    exact originalKernel_generator_word_alignment hB he hK

/-- The native proof conforms to the proof-free printed statement. -/
theorem originalRowKernelFourier : originalRowKernelFourierClaim :=
  originalRowKernelFourierNative

end LegendrePairs.Order25.FifthCensus.ProjectiveRows
end
