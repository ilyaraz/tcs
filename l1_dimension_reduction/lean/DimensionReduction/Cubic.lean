import DimensionReduction.Average

/-! The one-step estimate for cubic smoothing of bits, following Lemma 3.1
of OpenAI, “Metric Markov Cotype Two of ℓ₁”.
All coordinates in this file are temporary threshold coordinates. -/

noncomputable section
open Finset Real
namespace L1DR

def cubic (p : ℝ) : ℝ := 3*p^2 - 2*p^3

theorem cubic_bit {p : ℝ} (h : p = 0 ∨ p = 1) : cubic p = p := by
  rcases h with rfl|rfl <;> norm_num [cubic]

theorem cubic_compl (p : ℝ) : cubic (1-p) = 1 - cubic p := by unfold cubic; ring

private theorem cubic_near_zero {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) :
    |cubic y - cubic x| ≤ 6 * |x| * |y-x| + 3 * (y-x)^2 := by
  obtain ⟨hx₁,hx₂⟩ := hx
  obtain ⟨hy₁,hy₂⟩ := hy
  have hp : 0 ≤ 3*(x+y)-2*(x^2+x*y+y^2) := by
    nlinarith [sq_nonneg (x-y)]
  have hl : 3*(x+y)-2*(x^2+x*y+y^2) ≤ 6*x + 3*|y-x| := by
    linarith only [le_abs_self (y-x), sq_nonneg x, sq_nonneg y, mul_nonneg hx₁ hy₁]
  rw [show cubic y - cubic x = (3*(x+y)-2*(x^2+x*y+y^2)) * (y-x) by unfold cubic; ring,
    abs_mul, abs_of_nonneg hp, abs_of_nonneg hx₁]
  exact (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans_eq
    (by linarith only [sq_abs (y-x)])

theorem cubic_estimate {e x y : ℝ} (he : e = 0 ∨ e = 1)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    |cubic y - cubic x| ≤ 6 * |x-e| * |y-x| + 3 * (y-x)^2 := by
  rcases he with rfl|rfl
  · simpa using cubic_near_zero hx hy
  · have hc {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) : 1-u ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h := cubic_near_zero (hc hx) (hc hy)
    rw [cubic_compl, cubic_compl, sub_sub_sub_cancel_left,
      sub_sub_sub_cancel_left, abs_sub_comm (cubic x), abs_sub_comm 1,
      abs_sub_comm x y, sub_sq_comm x] at h
    exact h

structure Weights (I : Type) where
  w : I → ℝ
  nonneg : ∀ i, 0 ≤ w i

namespace Weights
variable {I : Type} [Fintype I] (W : Weights I)

def one (v u : I → ℝ) : ℝ := ∑ i, W.w i * |v i - u i|
def two (v u : I → ℝ) : ℝ := ∑ i, W.w i * (v i - u i)^2
def cross (e v u : I → ℝ) : ℝ := ∑ i, W.w i * (v i - e i) * (u i - v i)
def potential (e v : I → ℝ) : ℝ := W.two v e ^ 2
def slope (e v u : I → ℝ) : ℝ := 4 * W.two v e * W.cross e v u

theorem one_nonneg (v u : I → ℝ) : 0 ≤ W.one v u :=
  sum_nonneg fun i _ => mul_nonneg (W.nonneg i) (abs_nonneg _)

theorem cauchy (a b : I → ℝ) :
    (∑ i, W.w i * a i * b i)^2 ≤
      (∑ i, W.w i * a i ^ 2) * ∑ i, W.w i * b i ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => √(W.w i) * a i)
    (fun i => √(W.w i) * b i)
  have e (i : I) : √(W.w i) * a i * (√(W.w i) * b i) = W.w i * a i * b i := by
    rw [mul_mul_mul_comm, ← sq, sq_sqrt (W.nonneg _), mul_assoc]
  simpa only [e, mul_pow, sq_sqrt (W.nonneg _)] using h

theorem expand (e v u : I → ℝ) :
    W.two u e = W.two v e + 2 * W.cross e v u + W.two u v := by
  simp only [two, cross, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

private theorem cubic_sum {e v u : I → ℝ} (he : ∀ i, e i = 0 ∨ e i = 1)
    (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1) :
    W.one (fun i => cubic (u i)) (fun i => cubic (v i)) ^ 2 ≤
      72 * W.two v e * W.two u v + 18 * W.two u v ^ 2 := by
  let A := ∑ i, W.w i * |v i - e i| * |u i - v i|
  have hcs : A^2 ≤ W.two v e * W.two u v := by
    simpa only [A, two, sq_abs] using W.cauchy (fun i => |v i-e i|) (fun i => |u i-v i|)
  have hl : W.one (fun i => cubic (u i)) (fun i => cubic (v i)) ≤ 6*A + 3 * W.two u v := by
    unfold A two one
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ =>
      (mul_le_mul_of_nonneg_left (cubic_estimate (he i) (hv i) (hu i)) (W.nonneg i)).trans_eq ?_
    ring
  refine (pow_le_pow_left₀ (W.one_nonneg _ _) hl 2).trans ?_
  linarith only [sq_add_le (6*A) (3*W.two u v), hcs]

private theorem remainder_bound {s t p : ℝ} (hp : p^2 ≤ s*t) :
    72*s*t + 18*t^2 ≤ 108 * ((s+2*p+t)^2 - s^2 - 4*s*p) := by
  have h₁ : 2*s*t ≤ (s+2*p+t)^2 - s^2 - 4*s*p := by
    linarith only [sq_nonneg (2*p+t)]
  have h₂ : t^2 ≤ 4 * ((s+2*p+t)^2 - s^2 - 4*s*p) := by
    linarith only [sq_sub_le (2*p+t) (2*p), hp, sq_nonneg (2*p+t)]
  linarith only [h₁,h₂]

/-- The deterministic fourth-power remainder bound, with constant 108. -/
theorem remainder {e v u : I → ℝ} (he : ∀ i, e i = 0 ∨ e i = 1)
    (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1) :
    W.one (fun i => cubic (u i)) (fun i => cubic (v i)) ^ 2 ≤
      108 * (W.potential e u - W.potential e v - W.slope e v u) := by
  rw [potential, potential, W.expand e v u, slope]
  exact (W.cubic_sum he hv hu).trans (remainder_bound
    (W.cauchy (fun i => v i-e i) (fun i => u i-v i)))

end Weights
end L1DR
