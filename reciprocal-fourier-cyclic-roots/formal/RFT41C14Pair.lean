module

public import RFT41C14JZeroCenter
public import RFT41C14PhysicalMasks
public import RFT41C14Select

public section

/- Order-14 support cut. Directly imports the sorted-rank selector. Neither a count nor any
midpoint classification is an input. -/
noncomputable section
namespace RF.T41.Fourteen.Newton
open RF.T41.Cyclic

open RF.T41.Fourteen.PhysicalLength renaming Key → G

/-- Fourier phase at two indices modulo fourteen. -/
@[expose] def phase (q : ℂ) (i j : G) : ℂ := q^(i.val*j.val)
/-- Fourier transform on the fourteen positions. -/
@[expose] def transform (q : ℂ) (v : G → ℂ) (i : G) : ℂ := ∑ j : G, phase q i j * v j

theorem phase_symm (q : ℂ) (i j : G) : phase q i j = phase q j i := by
  unfold phase
  rw [Nat.mul_comm]

/-- Full row rank gives every coordinate delta in the column span.
Pair a preimage with the proposed left null vector, bilinearly. -/
theorem forced_zero (q : ℂ) (U V : Shore) (v : G → ℂ)
    (supp : ∀ i, i ∉ U → v i = 0) (van : ∀ j ∈ V, transform q v j = 0)
    (full : U.card ≤ (physical q U V).rank) : ∀ i, v i = 0 := by
  let M := physical q U V
  have hr := M.finrank_range_mulVecLin.symm
  have top : LinearMap.range M.mulVecLin = ⊤ := by
    apply Submodule.eq_top_iff_finrank_eq.mpr
    rw [← hr, Module.finrank_pi, Fintype.card_coe]
    exact le_antisymm (by simpa using Matrix.rank_le_card_height M) full
  have col (j : ↥V) : (∑ i : ↥U, v i.val * M i j) = 0 := by
    let f := fun i : G => v i * phase q i j.val
    calc
      _ = ∑ i ∈ U, f i :=
        (Finset.sum_subtype U (p := fun i => i ∈ U) (fun _ => Iff.rfl) f).symm
      _ = ∑ i : G, f i := Finset.sum_subset (Finset.subset_univ U) (by
        intro i _ hi
        dsimp only [f]
        rw [supp i hi, zero_mul])
      _ = transform q v j.val := by
        unfold transform
        refine Finset.sum_congr rfl ?_
        intro i _
        dsimp only [f]
        rw [phase_symm q i j.val, mul_comm]
      _ = 0 := van j.val j.property
  intro x
  by_cases hx : x ∈ U
  · let r : ↥U := ⟨x,hx⟩
    let δ := fun i : ↥U => if i = r then (1 : ℂ) else 0
    have mem : δ ∈ LinearMap.range M.mulVecLin := by rw [top]; trivial
    obtain ⟨u,hu⟩ := mem
    have coord (i : ↥U) : (∑ j : ↥V, M i j * u j) = δ i := by
      rw [Matrix.mulVecLin_apply] at hu
      exact congrFun hu i
    change v r.val = 0
    calc
      _ = ∑ i : ↥U, v i.val * δ i := by simp [δ,mul_ite]
      _ = ∑ i : ↥U, v i.val * (∑ j : ↥V, M i j * u j) := by simp only [coord]
      _ = ∑ j : ↥V, (∑ i : ↥U, v i.val * M i j) * u j := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
        rw [Finset.sum_comm]
      _ = 0 := by simp only [col,zero_mul,Finset.sum_const_zero]
  · exact supp x hx

/-- Shift by seven preserves the key and interchanges the actual bits. -/
@[expose] def twin : G ≃ G := Equiv.addRight 7

theorem twin_twin : ∀ i : G, twin (twin i) = i := by decide
theorem twin_bit : ∀ i : G, bit (twin i) = !(bit i) := by decide
theorem twin_key : ∀ i : G, key (twin i) = key i := by decide

open RF.T41.Fourteen.Newton.JZero renaming spin → paritySign

theorem phase_twin {q : ℂ} (hq : IsPrimitiveRoot q 14) (i j : G) :
    phase q i (twin j) = paritySign (bit i) * phase q i j := by
  have sign : ∀ x y : G, crtSign x (twin y) =
      (if bit x then (-1 : ℤ) else 1) * crtSign x y := by decide
  have cast : ((if bit i then (-1 : ℤ) else 1 : ℤ) : ℂ) = paritySign (bit i) := by
    cases h : bit i <;> simp [paritySign]
  have h (y : G) : phase q i y = (crtSign i y : ℂ) * wave (-q) (key i * key y) :=
    entry14 hq i y
  rw [h (twin j), h j, sign, twin_key, Int.cast_mul, cast, mul_assoc]

/-- Move the odd layer onto the even labels only for set accounting. -/
@[expose] def oddOver (P : Shore) : Shore := (layer P true).map twin.toEmbedding
/-- Union of the even layer and the translated odd layer. -/
@[expose] def packed (P : Shore) : Shore := layer P false ∪ oddOver P
/-- Positions common to the even layer and the translated odd layer. -/
@[expose] def paired (P : Shore) : Shore := layer P false ∩ oddOver P

theorem oddOver_mem (P : Shore) (i : G) :
    i ∈ oddOver P ↔ bit i = false ∧ twin i ∈ P := by
  rw [oddOver, Finset.mem_map]
  constructor
  · rintro ⟨y,hy,ey⟩
    change twin y = i at ey
    subst i
    obtain ⟨py,eb⟩ := Finset.mem_filter.mp hy
    rw [twin_bit, eb, twin_twin]
    exact ⟨rfl,py⟩
  · rintro ⟨hi,pi⟩
    refine ⟨twin i, Finset.mem_filter.mpr ⟨pi,?_⟩, twin_twin i⟩
    rw [twin_bit,hi]; rfl

theorem packed_mem (P : Shore) (i : G) :
    i ∈ packed P ↔ bit i = false ∧ (i ∈ P ∨ twin i ∈ P) := by
  rw [packed, Finset.mem_union, oddOver_mem]
  simp only [layer, Finset.mem_filter]
  tauto

theorem paired_mem (P : Shore) (i : G) :
    i ∈ paired P ↔ bit i = false ∧ i ∈ P ∧ twin i ∈ P := by
  rw [paired, Finset.mem_inter, oddOver_mem]
  simp only [layer, Finset.mem_filter]
  tauto

theorem packed_count (P : Shore) :
    (packed P).card + (paired P).card = P.card := by
  unfold packed paired
  rw [Finset.card_union_add_card_inter, oddOver, Finset.card_map]
  exact width_sum P false

end RF.T41.Fourteen.Newton
