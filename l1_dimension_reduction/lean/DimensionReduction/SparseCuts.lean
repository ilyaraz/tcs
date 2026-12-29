import DimensionReduction.Basic
import DimensionReduction.Sparsify

/-! Newman–Rabinovich cut sparsification. Apply the barrier bound on
the span of the square-root image and test it on point differences. -/

noncomputable section
open Finset Module
namespace L1DR
variable {I X : Type} [Fintype I] [MetricSpace X] [Fintype X]

namespace Cuts
variable (C : Cuts X I)

omit [Fintype X] in
private theorem taxi_sparse (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (s : Finset I) (x y : X) :
    taxi (fun i : s => w i * C.w i * C.bit x i) (fun i : s => w i * C.w i * C.bit y i) =
      ∑ i ∈ s, w i * (C.root x i - C.root y i)^2 := by
  rw [sum_subtype s (fun a => Iff.rfl)]
  unfold taxi
  apply sum_congr rfl
  intro i _
  rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (hw _) (C.nonneg _)),
    root, root, ← mul_sub, mul_pow, Real.sq_sqrt (C.nonneg _),
    bit_sq (C.binary x _) (C.binary y _), mul_assoc]

/-- The distortion-two case (2.4) of Newman–Rabinovich [NR13, Theorem 14]. -/
theorem sparse (C : Cuts X I) :
    ∃ s : Finset I, s.card ≤ 36 * Fintype.card X ∧ ∃ f : X → s → ℝ, EmbedsWith f 2 := by
  classical
  let E := Submodule.span ℝ (Set.range C.root)
  let F : BSS.Frame E I := {
    c := fun i => (LinearMap.proj i).comp E.subtype
    separates := fun x h => Subtype.ext (funext h) }
  obtain ⟨w,s,hw,hs,hq⟩ := F.sparsify
  have hr : finrank ℝ E ≤ Fintype.card X := finrank_range_le_card C.root
  refine ⟨s,hs.trans (Nat.mul_le_mul_left _ hr),fun x i => w i * C.w i * C.bit x i,fun x y => ?_⟩
  have hm (x : X) : C.root x ∈ E := Submodule.subset_span (Set.mem_range_self x)
  have ht := hq ⟨C.root x - C.root y, E.sub_mem (hm x) (hm y)⟩
  rw [C.taxi_sparse w hw, ← C.root_sq x y]
  exact ⟨ht.1, ht.2.trans (mul_le_mul_of_nonneg_right (by norm_num) (sqDist_nonneg _ _))⟩

end Cuts

end L1DR
