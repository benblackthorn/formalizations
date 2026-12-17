module

public import PSCutData
import PSProgramsProofsBasic
import PSProgramsProofsCut
import Mathlib.Algebra.Field.ZMod

/-! Partitioning inputs at a cut and extending answer spaces to a common pure rank. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

open Module

variable {n m s a : ℕ}

private theorem pureRank_mono {A B : Submodule F (V (n + m) →ₗ[F] F)} (h : A ≤ B) :
    pureRank n m A ≤ pureRank n m B :=
  Submodule.finrank_mono (Submodule.comap_mono h)

private theorem pureRank_eq_inf (A : Submodule F (V (n + m) →ₗ[F] F)) :
    pureRank n m A = finrank F ↥((mainBits n m).dualMap.range ⊓ A) := by
  have surj : Function.Surjective (mainBits n m) :=
    fun x => ⟨Fin.append x (0 : V m), funext (Fin.append_left x _)⟩
  have inj := LinearMap.dualMap_injective_of_surjective surj
  rw [← Submodule.map_comap_eq]
  exact (Submodule.equivMapOfInjective _ inj _).finrank_eq

private theorem pureRank_bot (n m : ℕ) : pureRank n m ⊥ = 0 := by
  rw [pureRank_eq_inf, inf_bot_eq, finrank_bot]

private theorem pureRank_top (n m : ℕ) : pureRank n m ⊤ = n := by
  rw [pureRank, Submodule.comap_top, finrank_top]
  change finrank F (Dual F (V n)) = n
  rw [Subspace.dual_finrank_eq, finrank_pi, Fintype.card_fin]

/-- Adjoining one query increases the dimension of the pure forms by at most one. -/
private theorem pureRank_sup_query (A : Submodule F (V (n + m) →ₗ[F] F))
    (q : V (n + m) →ₗ[F] F) :
    pureRank n m (A ⊔ Submodule.span F {q}) ≤ pureRank n m A + 1 := by
  by_cases hq : q ∈ A
  · rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem q A).mpr hq)]
    exact Nat.le_succ _
  let R := (mainBits n m).dualMap.range
  let B := A ⊔ Submodule.span F {q}
  have hdim : finrank F B = finrank F A + 1 := Submodule.finrank_sup_span_singleton hq
  have hle : finrank F ↥(R ⊔ A) ≤ finrank F ↥(R ⊔ B) :=
    Submodule.finrank_mono (sup_le_sup_left le_sup_left _)
  have hA := R.finrank_sup_add_finrank_inf_eq A
  have hB := R.finrank_sup_add_finrank_inf_eq B
  rw [pureRank_eq_inf, pureRank_eq_inf]
  change finrank F ↥(R ⊓ B) ≤ finrank F ↥(R ⊓ A) + 1
  rw [hdim, ← add_assoc, ← hA, add_assoc] at hB
  exact Nat.le_of_add_le_add_left ((Nat.add_le_add_right hle _).trans hB.le)

/-- Between nested spaces one can attain each intermediate pure rank by adjoining pure forms. -/
private theorem extend_pureRank {A B : Submodule F (V (n + m) →ₗ[F] F)}
    (hAB : A ≤ B) (hA : pureRank n m A ≤ a) (hB : a ≤ pureRank n m B) :
    ∃ U, A ≤ U ∧ U ≤ B ∧ pureRank n m U = a := by
  induction a, hA using Nat.le_induction with
  | base => exact ⟨A, le_rfl, hAB, rfl⟩
  | succ i _ ih =>
    obtain ⟨U, hAU, hUB, hU⟩ := ih (Nat.le_of_succ_le hB)
    let f := (mainBits n m).dualMap
    have hlt : U.comap f < B.comap f := by
      refine lt_of_le_not_ge (Submodule.comap_mono hUB) fun h => ?_
      exact Nat.not_succ_le_self i ((hB.trans (Submodule.finrank_mono h)).trans hU.le)
    obtain ⟨p, hpB, hpU⟩ := exists_mem_notMem_of_lt hlt
    let W := U ⊔ Submodule.span F {f p}
    have hUW : U.comap f < W.comap f := by
      refine lt_of_le_not_ge (Submodule.comap_mono le_sup_left) fun h => hpU (h ?_)
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self (f p))
    refine ⟨W, hAU.trans le_sup_left, sup_le hUB ?_, ?_⟩
    · exact (Submodule.span_singleton_le_iff_mem (f p) B).mpr hpB
    · rw [← hU]
      exact le_antisymm (pureRank_sup_query U (f p))
        (Submodule.finrank_lt_finrank_of_lt hUW)

variable {P : Program (n + m) s} {u v : Fin s} {mode : Bool}

private theorem past_le_strictPast (e : P.Edge u v) : P.past u ≤ P.strictPast v := by
  refine Submodule.span_mono (Set.image_mono fun w hw => ?_)
  exact ⟨Program.ancestors_mono e hw, (lt_of_le_of_lt (Program.path_le hw.2) e.lt).ne⟩

private theorem past_rank_le (P : Program (n + m) s) (u : Fin s) :
    pureRank n m (P.past u) ≤ pureRank n m (P.strictPast u) + 1 := by
  refine (pureRank_mono ?_).trans (pureRank_sup_query (P.strictPast u) (P.query u))
  apply Submodule.span_le.mpr
  rintro _ ⟨w, hw, rfl⟩
  by_cases he : w = u
  · subst w
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨w, ⟨hw, he⟩, rfl⟩)

private def beforeCut (P : Program (n + m) s) (mode : Bool) (a : ℕ) (u : Fin s) : Prop :=
  if mode then pureRank n m (P.past u) ≤ a else pureRank n m (P.strictPast u) < a

private theorem past_rank_of_early (h : beforeCut P mode a u) : pureRank n m (P.past u) ≤ a := by
  cases mode
  · exact (past_rank_le P u).trans h
  · exact h

private theorem beforeCut_root (hr : P.root = .inl u) (ha : 1 ≤ a) :
    beforeCut P mode a u := by
  have hempty : P.strictPast u = ⊥ := by
    rw [Program.strictPast, Program.ancestors_root hr]
    simp
  have hlt : pureRank n m (P.strictPast u) < a := by
    rw [hempty, pureRank_bot]
    exact ha
  cases mode
  · exact hlt
  · exact (past_rank_le P u).trans hlt

private theorem beforeCut_back (u v : Fin s) (e : P.Edge u v) (hv : beforeCut P mode a v) :
    beforeCut P mode a u := by
  cases mode
  · have h : P.strictPast u ≤ P.past u :=
      Submodule.span_mono (Set.image_mono fun _ hw => hw.1)
    exact lt_of_le_of_lt (pureRank_mono (h.trans (past_le_strictPast e))) hv
  · exact (pureRank_mono (Program.past_mono e)).trans hv

/-- At a strong crossing the child's past loses at most one pure dimension when
we remove the common query and retain the parent's entire past. -/
private theorem strong_crossing (strong : P.IsStrong) (e : P.Edge u v) (hv : P.Reachable v)
    (hu : pureRank n m (P.past u) ≤ a) (late : a < pureRank n m (P.past v)) :
    ∃ A, P.past u ≤ A ∧ pureRank n m A = a ∧ Disjoint A (P.future v) := by
  have hd : Disjoint (P.past u) (P.past v ⊓ P.future v) :=
    (strong.1 u v e).mono_right inf_le_right
  obtain ⟨C, huC, hC⟩ := hd.exists_isCompl
  have hsplit : (C ⊓ P.past v) ⊔ Submodule.span F {P.query v} = P.past v := by
    rw [← strong.2 v hv, sup_comm, ← sup_inf_assoc_of_le C inf_le_left,
      hC.symm.sup_eq_top, top_inf_eq]
  have hdim := pureRank_sup_query (C ⊓ P.past v) (P.query v)
  rw [hsplit] at hdim
  have hdisj : Disjoint (C ⊓ P.past v) (P.future v) := by
    rw [disjoint_iff, inf_assoc]
    exact hC.disjoint.eq_bot
  obtain ⟨A, huA, hAC, ha⟩ := extend_pureRank (le_inf huC (Program.past_mono e)) hu
    (Nat.le_of_succ_le_succ (late.trans_le hdim))
  exact ⟨A, huA, ha, hdisj.mono_left hAC⟩

private theorem answers_eq {A : Submodule F (V (n + m) →ₗ[F] F)} {i j : V (n + m)}
    (h : j - i ∈ A.dualCoannihilator) {q : V (n + m) →ₗ[F] F} (hq : q ∈ A) :
    q j = q i := by
  have hz := (Submodule.mem_dualCoannihilator _).mp h q hq
  rwa [map_sub, sub_eq_zero] at hz

private theorem future_stable {A : Submodule F (V (n + m) →ₗ[F] F)}
    (hd : Disjoint A (P.future v)) :
    StableSuffix true A (fun i => P.runFrom i (.inl v)) := by
  refine ⟨fun _ => P.future v, fun _ => hd, ?_, fun _ _ _ => rfl⟩
  intro i j hij
  refine ⟨rfl, Program.runFrom_congr fun w hw => ?_⟩
  exact answers_eq hij (Submodule.subset_span ⟨w, hw, rfl⟩)

private theorem sink_space (P : Program (n + m) s) (mode : Bool) (c : F) (han : a ≤ n)
    {U : Submodule F (V (n + m) →ₗ[F] F)} (hU : pureRank n m U ≤ a) :
    ∃ A, U ≤ A ∧ pureRank n m A = a ∧ StableSuffix mode A (fun i => P.runFrom i (.inr c)) := by
  obtain ⟨A, hUA, _, hA⟩ := extend_pureRank le_top hU (han.trans (pureRank_top n m).ge)
  refine ⟨A, hUA, hA, fun _ => ⊥, fun _ => disjoint_bot_right, ?_, fun _ _ _ => rfl⟩
  exact fun i j _ => ⟨rfl, (P.runFrom_inr j c).trans (P.runFrom_inr i c).symm⟩

private theorem crossing_space (suffix : WeakCutSuffix) (han : a ≤ n)
    (model : if mode then P.IsStrong else P.IsWeak) {e : Fin s × F}
    (cross : P.Crosses (beforeCut P mode a) e) (hu : P.Reachable e.1) :
    ∃ A, P.past e.1 ≤ A ∧ pureRank n m A = a ∧
      StableSuffix mode A (fun i => P.runFrom i (P.branch e.1 e.2)) := by
  have hdim := past_rank_of_early cross.1
  cases child : P.branch e.1 e.2 with
  | inr c => exact sink_space P mode c han hdim
  | inl v =>
    have edge : P.Edge e.1 v := ⟨e.2, child⟩
    have hv := hu.next edge
    have late := cross.2 v child
    cases mode
    · have hlow : a ≤ pureRank n m (P.strictPast v) := le_of_not_gt late
      obtain ⟨A, huA, hAv, hA⟩ := extend_pureRank (past_le_strictPast edge) hdim hlow
      exact ⟨A, huA, hA, suffix _ _ P model v hv A hAv⟩
    · obtain ⟨A, huA, hA, hd⟩ := strong_crossing model edge hv hdim (lt_of_not_ge late)
      exact ⟨A, huA, hA, future_stable hd⟩

private theorem branch_part (suffix : WeakCutSuffix) (han : a ≤ n)
    (model : if mode then P.IsStrong else P.IsWeak) (e : Fin s × F)
    (hne : (P.cutPart (beforeCut P mode a) e).Nonempty) :
    IsCutPart mode n m a (P.cutPart (beforeCut P mode a) e) P.run := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨cross, visit⟩ := Program.mem_cutPart.mp hx
  obtain ⟨A, huA, hA, stable⟩ := crossing_space suffix han model cross visit.reachable
  refine ⟨A, _, hA, stable, ?_, fun i hi => (Program.mem_cutPart.mp hi).2.run_eq⟩
  intro i hi j hij
  refine Program.mem_cutPart.mpr ⟨cross, (Program.mem_cutPart.mp hi).2.congr ?_⟩
  intro w hw
  exact (answers_eq hij (huA (Submodule.subset_span ⟨w, hw, rfl⟩))).symm

/-- For an internal root each input has one labeled branch, with its answer space
extended to the prescribed pure rank. A root sink gives one part containing all inputs. -/
theorem cut_partition : WeakCutSuffix → CutPartition := by
  intro suffix n m s a ha han mode P model
  cases root : P.root with
  | inl r =>
    let early := beforeCut P mode a
    refine ⟨fun e => e.elim ∅ (P.cutPart early), ?_, ?_⟩
    · intro u
      rw [Fintype.sum_option]
      simp only [Option.elim, Finset.sum_empty, zero_add]
      exact Program.sum_cutPart root (beforeCut_root root ha) beforeCut_back u
    · intro e
      cases e with
      | none => exact fun h => (Finset.not_nonempty_empty h).elim
      | some e => exact branch_part suffix han model e
  | inr c =>
    refine ⟨fun e => e.elim Finset.univ (fun _ => ∅), ?_, ?_⟩
    · intro u
      rw [Fintype.sum_option]
      simp
    · intro e
      cases e with
      | some _ => exact fun h => (Finset.not_nonempty_empty h).elim
      | none =>
        intro _
        have hzero : pureRank n m ⊥ ≤ a := (pureRank_bot n m).le.trans (Nat.zero_le _)
        obtain ⟨A, _, hA, stable⟩ := sink_space P mode c han hzero
        refine ⟨A, _, hA, stable, fun _ _ j _ => Finset.mem_univ j, ?_⟩
        intro i _
        rw [Program.run, root]

end PolynomialSums
