import DimensionReduction.Walk
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A variational argument for choosing stopping weights. Minimize the graph
energy subject to a small allowed displacement at each vertex. A comparison
in the direction of the negative Laplacian controls its weighted ℓ₁ norm. -/

noncomputable section
open Finset
open scoped RealInnerProductSpace
namespace L1DR

/-- Test small positive scalar steps without differentiating. -/
theorem first_variation {a b : ℝ} (h : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ t*a + t^2*b) :
    0 ≤ a := by
  by_contra! ha
  let t := min 1 (-a / (2*(|b|+1)))
  have hp : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have ht := h t hp (min_le_left _ _)
  have hi := (le_div_iff₀ (by positivity : 0 < 2*(|b|+1))).mp
    (show t ≤ -a / (2*(|b|+1)) from min_le_right _ _)
  have hneg : a+t*b < 0 := by
    linarith only [ha, hp, hi, mul_le_mul_of_nonneg_left (le_abs_self b) hp.le]
  linarith only [ht, mul_neg_of_pos_of_neg hp hneg]

variable {X H : Type} [Fintype X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace Graph
variable (G : Graph X)

def lap (v : X → H) (i : X) := ∑ j, G.b i j • (v i - v j)

def density (v : X → H) (i : X) := ∑ j, G.b i j * ‖v i - v j‖^2

def dirichlet (v : X → H) := ∑ i, G.density v i

omit [InnerProductSpace ℝ H] in
theorem density_nonneg (v : X → H) (i : X) : 0 ≤ G.density v i :=
  sum_nonneg fun j _ => mul_nonneg (G.nonneg i j) (sq_nonneg _)

omit [InnerProductSpace ℝ H] in
theorem dirichlet_nonneg (v : X → H) : 0 ≤ G.dirichlet v :=
  sum_nonneg fun i _ => G.density_nonneg v i

theorem parts (v w : X → H) :
    2 * ∑ i, ⟪G.lap v i, w i⟫ =
      ∑ i, ∑ j, G.b i j * ⟪v i - v j, w i - w j⟫ := by
  have h : ∑ i, ∑ j, G.b i j * ⟪v i - v j, w j⟫ =
      -(∑ i, ∑ j, G.b i j * ⟪v i - v j, w i⟫) := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [G.symm, ← neg_sub (v i), inner_neg_left]
    ring
  simp only [lap, sum_inner, real_inner_smul_left, inner_sub_right, mul_sub, sum_sub_distrib]
  rw [h]
  ring

theorem dirichlet_step (v w : X → H) (t : ℝ) :
    G.dirichlet (v + t • w) =
      G.dirichlet v + t * (4 * ∑ i, ⟪G.lap v i, w i⟫) + t^2 * G.dirichlet w := by
  rw [show (4:ℝ) = 2*2 by norm_num, mul_assoc 2 2, G.parts]
  simp only [dirichlet, density, Pi.add_apply, Pi.smul_apply, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [add_sub_add_comm, ← smul_sub, norm_add_sq_real, real_inner_smul_right, norm_smul,
    mul_pow ‖t‖, Real.norm_eq_abs, sq_abs]
  ring

theorem local_identity (v : X → H) (y : H) (i : X) :
    (∑ j, G.b i j * (‖v i - y‖^2 - ‖v j - y‖^2)) =
      2 * ⟪G.lap v i, v i - y⟫ - G.density v i := by
  rw [lap, sum_inner, density, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left]
  have he := norm_sub_sq_real (v i - v j) (v i - y)
  rw [sub_sub_sub_cancel_left, norm_sub_rev] at he
  linarith only [congrArg (fun a => G.b i j * a) he]

end Graph

private def unitDir (x : H) := (‖x‖ : ℝ)⁻¹ • x

private theorem unitDir_norm (x : H) : ‖unitDir x‖ ≤ 1 := by
  by_cases h : x = 0
  · simp [h, unitDir]
  rw [unitDir, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

private theorem unitDir_inner (x : H) : ⟪x, unitDir x⟫ = ‖x‖ := by
  by_cases h : x = 0
  · simp [h]
  rw [unitDir, real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
    inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr h)]

theorem segment_ball (x y h : H) {r t : ℝ} (hx : ‖x-h‖ ≤ r) (hy : ‖y-h‖ ≤ r)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : ‖x + t • (y-x) - h‖ ≤ r := by
  rw [show x + t • (y-x) - h = (1-t) • (x-h) + t • (y-h) by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht'), Real.norm_of_nonneg ht]
  linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht'), mul_le_mul_of_nonneg_left hy ht]

namespace Graph
variable (G : Graph X)

/-- The perturbation in Lemma 4.3 controls both energy and the weighted
sum of Laplacian norms needed for the stopping weights (4.7). -/
theorem minimizing [FiniteDimensional ℝ H] (h : X → H) (r : X → ℝ)
    (hr : ∀ i, 0 < r i) :
    ∃ v : X → H, (∀ i, ‖v i-h i‖ ≤ r i / 50) ∧ G.dirichlet v ≤ G.dirichlet h ∧
      (∑ i, r i * ‖G.lap v i‖) ≤ 25 * G.dirichlet h := by
  let B := Set.univ.pi (fun i => Metric.closedBall (h i) (r i/50))
  have hb (v : X → H) : v ∈ B ↔ ∀ i, ‖v i-h i‖ ≤ r i / 50 := by
    simp [B, Metric.mem_closedBall, dist_eq_norm]
  have hc : IsCompact B := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hh : h ∈ B := (hb h).mpr fun i => by simp; exact div_nonneg (hr i).le (by norm_num)
  have hcon : Continuous (G.dirichlet (H := H)) := by unfold dirichlet density; fun_prop
  obtain ⟨v,hv,hmin⟩ := hc.exists_isMinOn ⟨h,hh⟩ hcon.continuousOn
  refine ⟨v,(hb v).mp hv,hmin hh,?_⟩
  let w : X → H := fun i => h i - (r i/50) • unitDir (G.lap v i)
  have hw : w ∈ B := by
    refine (hb w).mpr fun i => ?_
    have hp := hr i
    dsimp [w]
    rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (unitDir_norm _)
  have hder : 0 ≤ 4 * ∑ i, ⟪G.lap v i, (w-v) i⟫ := by
    apply first_variation (b := G.dirichlet (w-v))
    intro t ht ht'
    have htB : v + t • (w-v) ∈ B := (hb _).mpr (fun i =>
      segment_ball _ _ _ ((hb _).mp hv i) ((hb _).mp hw i) ht.le ht')
    have htmin : G.dirichlet v ≤ G.dirichlet (v + t • (w-v)) := hmin htB
    rw [dirichlet_step] at htmin
    linarith
  have hsub : (∑ i, ⟪G.lap v i, (w-v) i⟫) =
      (∑ i, ⟪G.lap v i, (h-v) i⟫) - (∑ i, r i * ‖G.lap v i‖)/50 := by
    rw [sum_div, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [Pi.sub_apply, w, inner_sub_right, real_inner_smul_right, unitDir_inner]
    ring
  have he := G.dirichlet_step v (h-v) 1
  rw [one_smul, add_sub_cancel] at he
  linarith only [he, hder, hsub, G.dirichlet_nonneg v, G.dirichlet_nonneg (h-v),
    G.dirichlet_nonneg h]

end Graph
end L1DR
