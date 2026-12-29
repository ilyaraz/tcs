import DimensionReduction.Localization
import DimensionReduction.Cotype

/-! The estimate for arbitrary short-edge conductances.
The target enters only through its stopped-walk cotype inequality. -/

noncomputable section
open Finset
namespace L1DR

variable {X J : Type} [MetricSpace X] [Fintype X] [Fintype J]

namespace Target

variable {V : Type*} [MetricSpace V]

variable {r : X → ℝ} {K L : ℝ}
  {I : Type} [Fintype I]

theorem coarse_walk {g : X → V} (hr : Radii r) (hK : 0 < K)
    (hg : ∀ i j, dist (g i) (g j) ≤ K * (dist i j + (r i + r j))) (W : Walk X) (i : X)
    (hw : W.expect (fun j => dist i j^2) i ≤ r i ^ 2) :
    W.expect (fun j => dist (g i) (g j)^2) i ≤ 16 * K^2 * r i^2 := by
  have hb (j) : dist (g i) (g j)^2 ≤ (8*K^2) * (dist i j^2 + r i^2) := by
    have h₁ := hr.lip j i
    rw [dist_comm j] at h₁
    have h₂ : dist (g i) (g j) ≤ K * (2 * (dist i j + r i)) :=
      (hg i j).trans (mul_le_mul_of_nonneg_left (by linarith) hK.le)
    have ht := pow_le_pow_left₀ dist_nonneg h₂ 2
    linarith only [ht, mul_le_mul_of_nonneg_left (sq_add_le (dist i j) (r i)) (sq_nonneg K)]
  have h := W.mono hb i
  rw [W.expect_mul, W.expect_add, W.expect_const] at h
  linarith only [h, mul_le_mul_of_nonneg_left hw (sq_nonneg K)]

/-- Equation (4.2) with the scale K from (2.9) restored. -/
theorem weighted {g : X → L1 J}
    (hr : Radii r) (hK : 0 < K)
    (hg : ∀ i j, dist (g i) (g j) ≤ K * (dist i j + (r i + r j)))
    {h : X → I → ℝ} (hh : LocalMap r h L)
    (α : X → ℝ) (hα : ∀ i, 0 < α i) (G : Graph X) (hs : G.ShortEdges r) :
    ∃ u, cost α G g u ≤ (5000*K)^2 *
      ((∑ i, α i * r i^2) + L^2 * G.energy dist) := by
  obtain ⟨W,rfl,ha,hb,hw⟩ := G.stopped_walk hr hh hs hα
  obtain ⟨u,hu⟩ := W.cotype g
  refine ⟨u, ?_⟩
  calc
    cost α W.G g u ≤ cost W.a W.G g u :=
      add_le_add (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha i) (sq_nonneg _)) le_rfl
    _ ≤ _ := hu
    _ ≤ 108 * ∑ i, W.a i * (16*K^2 * r i^2) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by norm_num)
      exact mul_le_mul_of_nonneg_left (coarse_walk hr hK hg W i (hw i)) (W.pos i).le
    _ = 108 * (16*K^2) * ∑ i, W.a i * r i^2 := by
      simp only [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
      have hn : 0 ≤ ∑ i, α i * r i^2 :=
        sum_nonneg fun i _ => mul_nonneg (hα i).le (sq_nonneg _)
      have hp : 0 ≤ K^2 * ((∑ i, α i * r i^2) + L^2 * W.G.energy dist) :=
        mul_nonneg (sq_nonneg _) (add_nonneg hn (mul_nonneg (sq_nonneg _) (W.G.energy_nonneg _)))
      linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg K),
        mul_nonneg (sq_nonneg K) hn, hp]

end Target
end L1DR
