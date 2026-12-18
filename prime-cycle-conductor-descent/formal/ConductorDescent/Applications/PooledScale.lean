module

public import ConductorDescent.Applications.PooledCoverage
public import ConductorDescent.Applications.PooledRows

/-!
# Recovering a catalog entry after a unit change

Multiplication by a unit acts injectively on the positive half
after identification of opposite signs. It commutes with taking
the representative of a signed class.
-/

public section

namespace ConductorDescent.Pooled

variable {m i : ℕ} {x : List ℕ} {u v u' v' : Word}

theorem unit_bound (hm : m ∈ units) : m < 13 ∧ m.Coprime 25 := by
  have ht : ∀ n ∈ units, n < 13 ∧ n.Coprime 25 := by
    simp [units]
    decide
  exact ht _ hm

private theorem scale_ab (hm : m ∈ units) (hi : i < 25) :
    ab (m * i % 25) = scale m (ab i) := by
  have ht : ∀ a : Fin 13, a.val ∈ units → ∀ b : Fin 25,
      ab (a.val * b.val % 25) = scale a.val (ab b.val) := by decide
  exact ht ⟨m, (unit_bound hm).1⟩ hm ⟨i, hi⟩

private theorem scale_inj (hm : m ∈ units) {i j : ℕ} (hi : i ≤ 12) (hj : j ≤ 12)
    (he : scale m i = scale m j) : i = j := by
  have ht : ∀ a : Fin 13, a.val ∈ units → ∀ b c : Fin 13,
      scale a.val b.val = scale a.val c.val → b.val = c.val := by decide +kernel
  exact ht ⟨m, (unit_bound hm).1⟩ hm ⟨i, by omega⟩ ⟨j, by omega⟩ he

private theorem mapped_classes (hm : m ∈ units)
    (hu : digits u = (digits u').image (fun i => m * i % 25))
    (hv : digits v = (digits v').image (fun i => m * i % 25)) :
    classes u v = (classes u' v').image (scale m) := by
  ext i
  constructor
  · intro hi
    obtain ⟨hn, he⟩ := Finset.mem_erase.mp hi
    rw [hu, hv, ← Finset.image_union, Finset.image_image] at he
    obtain ⟨j, hj, hq⟩ := Finset.mem_image.mp he
    simp only [Function.comp_apply, scale_ab hm (union_lt hj)] at hq
    have hj' : j ≠ 0 := by
      rintro rfl
      exact hn (by simp [← hq, scale, ab])
    exact Finset.mem_image.mpr ⟨ab j, class_mem hj hj', hq⟩
  intro hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
  have hb := class_bound hj
  refine Finset.mem_erase.mpr ⟨(scale_pos hm hb.1 hb.2).1.ne', ?_⟩
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hj).2
  rw [hu, hv, ← Finset.image_union, Finset.image_image]
  exact Finset.mem_image.mpr ⟨z, hz, scale_ab hm (union_lt hz)⟩

theorem listing_of_scaled (hm : m ∈ units) (hx : x ∈ catalog)
    (he : classes u v = (x.map (scale m)).toFinset)
    (hu : digits u = (digits u').image (fun i => m * i % 25))
    (hv : digits v = (digits v').image (fun i => m * i % 25)) :
    Listing u' v' x := by
  obtain ⟨hn, _, hb⟩ := regular_at hx
  rw [mapped_classes hm hu hv] at he
  refine ⟨⟨hn, hb⟩, ?_⟩
  ext i
  rw [List.mem_toFinset]
  constructor
  · intro hi
    have hf := Finset.mem_image_of_mem (scale m) hi
    rw [he, List.mem_toFinset, List.mem_map] at hf
    obtain ⟨j, hj, hq⟩ := hf
    rwa [← scale_inj hm (hb _ hj).2 (class_bound hi).2 hq]
  intro hi
  have hf : scale m i ∈ (classes u' v').image (scale m) := by
    rw [he, List.mem_toFinset]
    exact List.mem_map_of_mem hi
  obtain ⟨j, hj, hq⟩ := Finset.mem_image.mp hf
  rwa [← scale_inj hm (class_bound hj).2 (hb _ hi).2 hq]

end ConductorDescent.Pooled
