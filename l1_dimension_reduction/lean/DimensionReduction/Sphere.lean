import DimensionReduction.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A bounded Hilbert realization of a cut metric at one scale.
Tensoring two-dimensional vectors realizes the kernel exp(-d/t). -/

noncomputable section
open Finset Real
namespace L1DR

variable {X I : Type} [MetricSpace X] [Fintype I]

structure SphereMap (X I : Type) [MetricSpace X] [Fintype I] (t : ℝ) where
  v : X → I → ℝ
  dot : ∀ x y, ∑ i, v x i * v y i = exp (-(dist x y / t))

namespace SphereMap
variable {t : ℝ} (S : SphereMap X I t)

theorem unit (x : X) : ∑ i, S.v x i ^ 2 = 1 := by
  simpa [sq] using S.dot x x

theorem formula (x y : X) (a : ℝ) :
    (∑ i, (S.v x i - a * S.v y i)^2) = 1 - (2 * a) * exp (-(dist x y / t)) + a^2 := by
  calc
    _ = (∑ i, S.v x i ^ 2) - (2 * a) * (∑ i, S.v x i * S.v y i) +
        a^2 * ∑ i, S.v y i ^ 2 := by
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [S.unit, S.dot, S.unit, mul_one]

theorem close (x y : X) : sqDist (S.v x) (S.v y) ≤ 2 * (dist x y / t) := by
  have h := S.formula x y 1
  simp only [one_mul] at h
  unfold sqDist
  linarith only [h, add_one_le_exp (-(dist x y / t))]

theorem far {x y : X} (ht : 0 < t) (hd : t ≤ dist x y) {a : ℝ} (ha : 0 ≤ a) :
    3/4 ≤ ∑ i, (S.v x i - a * S.v y i)^2 := by
  have h : exp (-(dist x y / t)) ≤ 1/2 :=
    (exp_le_exp.mpr (neg_le_neg ((one_le_div ht).mpr hd))).trans
      (by linarith [exp_neg_one_lt_d9])
  rw [S.formula]
  nlinarith only [mul_le_mul_of_nonneg_left h ha, sq_nonneg (a-1/2)]

end SphereMap

namespace Cuts

private def factor (w a : ℝ) (b : Bool) : ℝ :=
  if a = 0 then (if b then 1 else 0)
  else (if b then exp (-w) else √(1 - exp (-w)^2))

private theorem factor_dot {a b w : ℝ} (hw : 0 ≤ w) (ha : a = 0 ∨ a = 1)
    (hb : b = 0 ∨ b = 1) :
    (∑ i, factor w a i * factor w b i) = exp (-(w * |a-b|)) := by
  have h : exp (-w)^2 ≤ 1 := pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr (by linarith))
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    simp [factor, ← sq, Real.sq_sqrt (sub_nonneg.mpr h)]

variable [DecidableEq I]

def sphere (C : Cuts X I) {t : ℝ} (ht : 0 < t) : SphereMap X (I → Bool) t where
  v x p := ∏ i, factor (C.w i / t) (C.bit x i) (p i)
  dot x y := by
    let F := fun i j =>
      factor (C.w i / t) (C.bit x i) j * factor (C.w i / t) (C.bit y i) j
    calc
      _ = ∑ p : I → Bool, ∏ i, F i (p i) := by simp [F, prod_mul_distrib]
      _ = ∏ i, ∑ j, F i j := (Fintype.prod_sum F).symm
      _ = ∏ i, exp (-(C.w i / t * |C.bit x i - C.bit y i|)) := by
        exact prod_congr rfl fun i _ =>
          factor_dot (div_nonneg (C.nonneg i) ht.le) (C.binary x i) (C.binary y i)
      _ = _ := by
        rw [← exp_sum, C.dist_eq, sum_div, ← sum_neg_distrib]
        congr 1
        exact sum_congr rfl fun _ _ => by ring

end Cuts
end L1DR
