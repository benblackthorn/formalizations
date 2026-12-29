module

public import RFC2pNewtonCyclotomicBound

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.C2pNewton

open scoped NumberField

variable {p t : ℕ} [hp : Fact p.Prime] {U : Finset (Fin (2*p))}

/-- Use the particular primitive root of the given matrix. There is
no unspecified conjugate and no choice of a comparison table. -/
noncomputable abbrev rootField (w : ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {w}

/-- Chosen root as an element of its simple extension. -/
@[expose] noncomputable def generator (w : ℂ) : ↥(rootField w) :=
  ⟨w, IntermediateField.mem_adjoin_simple_self ℚ w⟩

omit hp in
theorem generator_primitive {w : ℂ} (hw : IsPrimitiveRoot w p) :
    IsPrimitiveRoot (generator w) p :=
  IsPrimitiveRoot.of_map_of_injective (f := (rootField w).val)
    (show IsPrimitiveRoot ((rootField w).val (generator w)) p from hw)
    (rootField w).val.injective

/-- Primitive root viewed in the ring of integers of its field. -/
noncomputable abbrev rootInteger {w : ℂ} (hw : IsPrimitiveRoot w p) :
    𝓞 (rootField w) :=
  (generator_primitive hw).toInteger

end Legendre.Kary.Signed.C2pNewton
