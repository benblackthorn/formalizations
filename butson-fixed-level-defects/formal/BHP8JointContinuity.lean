module

public import BHP8JointModel
public import Mathlib.Topology.Instances.Matrix

import BHP8JointCopies

public section

noncomputable section
namespace Butson.EightMoment.PeakBridge.Joint

open Butson.EightMoment.Rotation (Input Mat U)

variable {q : ℕ} [NeZero q] {K L M R W J R₂ W₂ J₂ : Mat Cell}

theorem tagged_cont {Y : Type} [TopologicalSpace Y] (h : 4 ∣ q) (f : Fin 4 → Y) :
    Continuous (fun x : Space q => f (tag h x)) :=
  ⟨fun s _ => (standard (SO3 × SO3) q).open_tick ((fun i => f (label h i)) ⁻¹' s)⟩

omit [NeZero q] in
private theorem framed_cont (a : SplitFrame K) {f : Space q → Mat TripleIndex}
    (hf : Continuous f) : Continuous (fun x => a.embed * f x * a.read) := by
  have ce : Continuous (fun _ : Space q => a.embed) := continuous_const
  have cr : Continuous (fun _ : Space q => a.read) := continuous_const
  exact (ce.matrix_mul hf).matrix_mul cr

theorem rep_cont (h : 4 ∣ q) (d : Input K L M R W J R₂ W₂ J₂)
    (a : SplitFrame K) (b : SplitFrame L) (i j : Cell) :
    Continuous (fun x => rep h d a b x i j) := by
  have cx : Continuous (fun x : Space q => x.1.1.val) :=
    continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)
  have cy : Continuous (fun x : Space q => x.1.2.val) :=
    continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)
  have ca : Continuous (fun x : Space q => firstMatrix x) :=
    copies_cont (s := fun _ => 1) continuous_const cx
  have cb : Continuous (secondMatrix h) :=
    copies_cont (tagged_cont h parity) cy
  have cm := tagged_cont h (fun t => U^t.val * M)
  exact (((framed_cont a ca).add (framed_cont b cb)).add cm).matrix_elem i j

end Butson.EightMoment.PeakBridge.Joint
end
