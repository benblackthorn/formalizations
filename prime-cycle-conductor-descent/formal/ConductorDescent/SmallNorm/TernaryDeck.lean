module

public import ConductorDescent.SmallNorm.TernaryInventory

/-!
# Permuting the fifth-root exponents

A permutation of five entries is stored as five octal digits. All 120
rows are checked for injectivity. No order on a coset is assumed at
this stage.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

/-- All 120 permutations of five exponents, each stored in five three-bit fields. -/
@[expose]
def deck : ℕ :=
    0x31310a6142c44582e20cc40c6842d070a11941384350851911321c444688 +
    0x70231845380b50151831305c40c68129c08b80b5032a04cc0d180a8c2318 * 2 ^ 240 +
    0x09c28384350b0a14c42d08428ca1191133026540cc4190e22c444468c0d1 * 2 ^ 480 +
    0x10b50168c0d421a0e14c42846540ca70151828b81330231850b09c214642 * 2 ^ 720 +
    0x5017102ca81a30331070a0d421c44305c4438833130622c44c88818d111a * 2 ^ 960 +
    0x0546428c231a0632846888c189911310a7014cc09c2130a16842c445c08b * 2 ^ 1200 +
    0x0ca8c150b0a321409988330346308c4c18d030a6222c42d08ca113223444 * 2 ^ 1440 +
    0x0000000000000000000000000000000538427022e205c2838887016a10d4 * 2 ^ 1680

/-- Image of one fifth-root exponent under the selected permutation. -/
@[expose]
def entry (v : Fin 120) (i : Fin 5) : Fin 5 :=
  ⟨((deck >>> (15 * v.val + 3 * i.val)) % 8) % 5, Nat.mod_lt _ (by decide)⟩

theorem entry_inj (v : Fin 120) : Function.Injective (entry v) := by
  have t : ∀ d : Fin 120, ∀ i j : Fin 5, entry d i = entry d j → i = j := by
    decide +kernel
  exact fun i j => t v i j

/-- The permutation of fifth-root exponents selected for coset c by the code v. -/
@[expose]
noncomputable def shuffle (v c : ℕ) : Equiv.Perm (Fin 5) :=
  let i : Fin 120 := ⟨(v >>> (5 + 11 * c)) % 128 % 120, Nat.mod_lt _ (by decide)⟩
  Equiv.ofBijective (entry i) (Finite.injective_iff_bijective.mp (entry_inj i))

/-- Image of an exponent under the permutation encoded for this coset. -/
@[expose]
def renamed (v c : ℕ) (i : Fin 5) :=
  entry ⟨(v >>> (5 + 11 * c)) % 128 % 120, Nat.mod_lt _ (by decide)⟩ i


/-- The fifth-root index of a symbol. -/
@[expose]
def tone (x : ℕ) : Fin 5 := ⟨x / 3 % 5, Nat.mod_lt _ (by decide)⟩

theorem tone_mk {i a b : ℕ} (ha : a < 5) (hb : b < 3) :
    tone (15 * i + 3 * a + b) = ⟨a, ha⟩ := by
  apply Fin.ext
  simp only [tone]
  omega

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
