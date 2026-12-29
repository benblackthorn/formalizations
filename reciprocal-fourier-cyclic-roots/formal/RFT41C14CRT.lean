module

public import RFT41C14Pair
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

/- Independent CRT spine for both midpoint cases. No sign normalization, minority-triple shift,
determinant, or doubled-key hypothesis. -/
open RF.T41.Fourteen.Newton.JZero renaming spin → paritySign
open RF.T41.Fourteen.PhysicalLength renaming Key → G

noncomputable section
namespace RF.T41.Fourteen.Newton.CRT

/-- Time index with prescribed parity and residue modulo seven. -/
@[expose] def addr (b : Bool) (i : I) : G := (if b then 7 else 0) + 8*(i.val : G)

theorem addr_bit : ∀ b i, bit (addr b i) = b := by decide
theorem addr_key : ∀ b i, key (addr b i) = i := by decide

theorem addr_back (i : G) : addr (bit i) (key i) = i :=
  crt_ext _ _ (addr_bit _ _) (addr_key _ _)

theorem addr_twin (b : Bool) (i : I) : twin (addr b i) = addr (!b) i := by
  apply crt_ext
  · rw [twin_bit,addr_bit,addr_bit]
  · rw [twin_key,addr_key,addr_key]

/-- Residues appearing in the specified parity layer of the mask. -/
@[expose] def keys (S : Shore) (b : Bool) : Finset I := Finset.univ.filter fun i => addr b i ∈ S

theorem mem_keys {S : Shore} {b : Bool} {i : I} :
    i ∈ keys S b ↔ addr b i ∈ S := by simp [keys]

private def pin (b : Bool) : I ↪ G where
  toFun := addr b
  inj' := fun i j h => by simpa only [addr_key] using congrArg key h

private theorem map_keys (S : Shore) (b : Bool) :
    (keys S b).map (pin b) = layer S b := by
  ext i
  rw [Finset.mem_map,layer,Finset.mem_filter]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨mem_keys.mp hj,addr_bit b j⟩
  · rintro ⟨hi,bi⟩
    have e : addr b (key i) = i := by rw [← bi,addr_back]
    exact ⟨key i,mem_keys.mpr (e.symm ▸ hi),e⟩

theorem keys_card (S : Shore) (b : Bool) : (keys S b).card = width S b := by
  rw [width,← map_keys,Finset.card_map]

private theorem sum_bits (f : G → ℂ) : (∑ i : G, f i) =
    ∑ t : I, (f (addr false t) + f (addr true t)) := by
  have separate : Disjoint (layer Finset.univ false) (layer Finset.univ true) := by
    refine Finset.disjoint_left.mpr ?_
    intro i a b
    exact (by decide : false ≠ true)
      ((Finset.mem_filter.mp a).2.symm.trans (Finset.mem_filter.mp b).2)
  have cover : layer Finset.univ false ∪ layer Finset.univ true = Finset.univ := by
    ext i
    cases e : bit i <;> simp [layer,e]
  have all (b : Bool) : keys Finset.univ b = Finset.univ := by ext i; simp [keys]
  rw [Finset.sum_add_distrib]
  calc
    _ = ∑ i ∈ layer Finset.univ false ∪ layer Finset.univ true, f i := by rw [cover]
    _ = _ := by
      rw [Finset.sum_union separate,← map_keys,← map_keys,all,all,
        Finset.sum_map,Finset.sum_map]; rfl

variable {q : ℂ}

theorem phase_addr (hq : IsPrimitiveRoot q 14) (b j : Bool) (i t : I) :
    phase q (addr b i) (addr j t) = paritySign (b && j) * wave (-q) (i*t) := by
  have s : ∀ u v : G, crtSign u v = if bit u && bit v then (-1 : ℤ) else 1 := by decide
  have e : phase q (addr b i) (addr j t) =
      (crtSign (addr b i) (addr j t) : ℂ) *
      wave (-q) (key (addr b i) * key (addr j t)) := entry14 hq _ _
  rw [e,s,addr_bit,addr_bit,addr_key,addr_key]
  cases b <;> cases j <;> simp [paritySign]

/-- Fourier coefficient of the function restricted to one parity layer. -/
@[expose] def band (ψ : ℂ) (h : G → ℂ) (b : Bool) (t : I) : ℂ :=
  ∑ i : I, wave ψ (i*t) * h (addr b i)

theorem slots (hq : IsPrimitiveRoot q 14) (h : G → ℂ) (b j : Bool) (t : I) :
    transform q h (addr j t) =
      if j then paritySign b * (band (-q) h b t - band (-q) h (!b) t)
      else band (-q) h b t + band (-q) h (!b) t := by
  rw [transform,sum_bits]
  have flipped (e : Bool) (i : I) : phase q (addr j t) (addr e i) =
      paritySign (j && e) * wave (-q) (i*t) := by rw [phase_addr hq, mul_comm t]
  simp only [flipped,Finset.sum_add_distrib,band]
  cases b <;> cases j <;> simp [paritySign,Finset.sum_neg_distrib] <;> ring

end RF.T41.Fourteen.Newton.CRT
