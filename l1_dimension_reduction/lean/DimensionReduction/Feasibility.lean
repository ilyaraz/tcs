import DimensionReduction.Energy

/-! From weighted inequalities to a single point satisfying all constraints.
Minimize the squared positive residuals. A positive minimum would give
separating weights by testing segments from the minimizer. -/

noncomputable section
open Finset
namespace L1DR

variable {P : Type} {Y : Type*} [Fintype P]

def loss (f : Y → P → ℝ) (u : Y) : ℝ := ∑ p, max (f u p) 0 ^ 2

theorem residual_le (f : Y → P → ℝ) (u : Y) (p : P) :
    f u p ≤ 1 + loss f u := by
  have h : max (f u p) 0 ^ 2 ≤ loss f u :=
    single_le_sum (f := fun q => max (f u q) 0 ^ 2) (fun _ _ => sq_nonneg _) (mem_univ p)
  linarith only [h, le_max_left (f u p) 0, sq_nonneg (max (f u p) 0 - 1/2)]

private theorem max_square {a b c t : ℝ} (h : c ≤ a + t * (b-a)) :
    max c 0 ^ 2 ≤ max a 0 ^ 2 + t * (2 * max a 0 * (b-a)) + t^2 * (b-a)^2 := by
  rcases le_total a 0 with ha|ha
  · have hh : max c 0 ≤ |t * (b-a)| :=
      max_le (le_trans (by linarith only [h,ha]) (le_abs_self _)) (abs_nonneg _)
    have he := pow_le_pow_left₀ (le_max_right _ _) hh 2
    rw [sq_abs] at he
    rw [max_eq_right ha]
    linarith only [he]
  · rw [max_eq_left ha]
    have hh : max c 0 ≤ |a+t*(b-a)| := max_le (h.trans (le_abs_self _)) (abs_nonneg _)
    have he := pow_le_pow_left₀ (le_max_right _ _) hh 2
    rw [sq_abs] at he
    linarith only [he]

private theorem separating (f : Y → P → ℝ) (u v : Y)
    (hu : ∀ w, loss f u ≤ loss f w)
    (hc : ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ w, ∀ p, f w p ≤ f u p + t * (f v p - f u p)) :
    loss f u ≤ ∑ p, max (f u p) 0 * f v p := by
  let a := ∑ p, 2 * max (f u p) 0 * (f v p - f u p)
  let b := ∑ p, (f v p - f u p)^2
  have hd : 0 ≤ a := by
    apply first_variation (b := b)
    intro t ht ht'
    obtain ⟨w,hw⟩ := hc t ht ht'
    have hle : loss f w ≤ loss f u + t*a + t^2*b := by
      simp only [loss, a, b, mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun p _ => max_square (hw p)
    linarith only [hle, hu w]
  have he : a = 2 * ((∑ p, max (f u p) 0 * f v p) - loss f u) := by
    rw [loss, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rcases le_total (f u p) 0 with h|h
    · rw [max_eq_right h]; ring
    · rw [max_eq_left h]; ring
  linarith only [he,hd]

/-- Abstract finite constraint lemma. The strictly positive weights on all
coordinates can be used even if some separating weights vanish. -/
theorem feasible (f : Y → P → ℝ) (b : P → ℝ) (hb : ∀ p, 0 ≤ b p)
    (hlo : ∀ u p, -b p ≤ f u p)
    (hmin : ∃ u, ∀ w, loss f u ≤ loss f w)
    (hc : ∀ u v, ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ w, ∀ p, f w p ≤ f u p + t * (f v p - f u p))
    (hw : ∀ a : P → ℝ, (∀ i, 0 < a i) → ∃ u, (∑ i, a i * f u i) ≤ 0) :
    ∃ u, ∀ p, f u p ≤ 0 := by
  obtain ⟨u, hu⟩ := hmin
  refine ⟨u, fun p => ?_⟩
  by_contra! hp
  have h : 0 < loss f u :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨p,mem_univ p, by rw [max_eq_left hp.le]; positivity⟩
  let ε := loss f u / (1 + ∑ i, b i)
  have hsum : 0 ≤ ∑ i, b i := sum_nonneg fun i _ => hb i
  have he : 0 < ε := div_pos h (by linarith)
  have hε : ε * (1 + ∑ i, b i) = loss f u := div_mul_cancel₀ _ (by linarith)
  obtain ⟨v,hv⟩ := hw (fun i => max (f u i) 0 + ε)
    (fun i => add_pos_of_nonneg_of_pos (le_max_right _ _) he)
  have hlo' := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hlo v i) he.le
  simp only [add_mul, sum_add_distrib, mul_neg, sum_neg_distrib, ← mul_sum] at hv hlo'
  linarith only [hlo',hv,he,hε,separating f u v hu (hc u v)]

end L1DR
