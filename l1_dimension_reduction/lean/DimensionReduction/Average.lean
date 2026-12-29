import Mathlib.Analysis.Complex.ExponentialBounds

/-! Uniform averages used for both finite random projections. -/

noncomputable section
open scoped BigOperators
open Fintype (balance balance_apply)
open Finset
namespace L1DR

variable {α : Type} [Fintype α] [Nonempty α]

theorem avg_balance_sq (f : α → ℝ) :
    (𝔼 i, balance f i ^ 2) = (𝔼 i, f i ^ 2) - univ.expect f ^ 2 := by
  simp only [balance_apply, sub_sq, expect_add_distrib, expect_sub_distrib,
    ← expect_mul, ← mul_expect, Fintype.expect_const]
  ring

theorem sq_avg_le (f : α → ℝ) : univ.expect f ^ 2 ≤ (𝔼 i, f i ^ 2) := by
  rw [← sub_nonneg, ← avg_balance_sq]
  exact expect_nonneg fun _ _ => sq_nonneg _

theorem sq_add_le (a b : ℝ) : (a + b)^2 ≤ 2 * a^2 + 2 * b^2 := by
  nlinarith [sq_nonneg (a-b)]

theorem sq_sub_le (a b : ℝ) : (a - b)^2 ≤ 2 * a^2 + 2 * b^2 := by
  nlinarith [sq_nonneg (a+b)]

theorem log_half_le {n : ℕ} (hn : 2 ≤ n) : (1:ℝ)/2 ≤ Real.log n := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  exact le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) h)

end L1DR
