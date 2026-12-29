import DimensionReduction.Average
import DimensionReduction.Basic
import DimensionReduction.Signs

/-! A finite-sign proof of the Hilbert-to-ℓ₁ projection estimate.
Each output coordinate is linear. We take independent rows and sum two
exponential potentials over the nonzero differences. -/

noncomputable section
open scoped BigOperators
open Finset Real
namespace L1DR
open Signs

namespace Projection
variable {I : Type} [Fintype I] [DecidableEq I]

private theorem abs_moments (v : I → ℝ) (hv : ∑ i, v i ^ 2 = 1) :
    9/16 ≤ (𝔼 ω, |proj v ω|) ∧ (𝔼 ω, |proj v ω|) ≤ 1 := by
  have h₁ : (𝔼 ω, proj v ω ^ 2) = 1 := (avg_proj_sq v).trans hv
  have h₂ := avg_proj_fourth v
  rw [hv] at h₂
  have h (x : ℝ) : 12 * x^2 ≤ x^4 + 16 * |x| := by
    have := mul_nonneg (mul_nonneg (abs_nonneg x) (sq_nonneg (|x| - 2)))
      (show 0 ≤ |x| + 4 by positivity)
    have hsq : |x| ^ 4 = x^4 := by rw [show 4 = 2*2 by rfl, pow_mul, sq_abs, pow_mul]
    linarith only [this, hsq, sq_abs x]
  have hs := expect_le_expect (s := univ) fun ω _ => h (proj v ω)
  rw [← mul_expect, expect_add_distrib, ← mul_expect] at hs
  have ht := sq_avg_le (fun ω => |proj v ω|)
  simp only [sq_abs] at ht
  constructor
  · linarith
  · nlinarith

private theorem exp_rows (v : I → ℝ) (hv : ∑ i, v i ^ 2 = 1) :
    (𝔼 ω, exp (|proj v ω| / 16 - 3/40)) ≤ exp (-1/256) ∧
    (𝔼 ω, exp (1/40 - |proj v ω| / 16)) ≤ exp (-1/256) := by
  let X := fun ω => |proj v ω| / 16
  have hc (ω) : exp (X ω) + exp (-(X ω)) =
      exp (1/16 * proj v ω) + exp (-1/16 * proj v ω) := by
    unfold X
    rcases le_total 0 (proj v ω) with h|h
    · rw [abs_of_nonneg h]
      ring_nf
    · rw [abs_of_nonpos h, add_comm]
      ring_nf
  have he (t : ℝ) (ht : t^2 = 1/256) :
      (𝔼 ω, exp (t * proj v ω)) ≤ 512/511 := by
    refine (avg_exp_proj v t).trans ?_
    rw [hv, ht]
    exact (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have hcosh := expect_congr (s := univ) rfl (fun ω _ => hc ω)
  rw [expect_add_distrib, expect_add_distrib] at hcosh
  have hplus := expect_le_expect (s := univ) fun ω _ => add_one_le_exp (X ω)
  have hminus := expect_le_expect (s := univ) fun ω _ => add_one_le_exp (-X ω)
  rw [expect_add_distrib, Fintype.expect_const] at hplus hminus
  have hn : (𝔼 ω, -X ω) = -univ.expect X := expect_neg_distrib _ _
  rw [hn] at hminus
  have hX : univ.expect X = (𝔼 ω, |proj v ω|) / 16 := (expect_div univ _ _).symm
  obtain ⟨h₁,h₂⟩ := abs_moments v hv
  have hx := he (1/16) (by norm_num)
  have hy := he (-1/16) (by norm_num)
  constructor
  · change (𝔼 ω, exp (X ω - 3/40)) ≤ _
    simp only [exp_sub, ← expect_div]
    rw [div_le_iff₀ (exp_pos _), ← exp_add]
    exact le_trans (by linarith only [hx,hy,hcosh,hminus,hX,h₂]) (add_one_le_exp _)
  · change (𝔼 ω, exp (1/40 - X ω)) ≤ _
    simp only [sub_eq_add_neg, add_comm (1/40 : ℝ), exp_add, ← expect_mul]
    rw [← le_div_iff₀ (exp_pos _), ← exp_sub]
    exact le_trans (by linarith only [hx,hy,hcosh,hplus,hX,h₁]) (add_one_le_exp _)

private def score (v : I → ℝ) {p : ℕ} (w : Fin p → Signs I) : ℝ :=
  (∏ i, exp (|proj v (w i)| / 16 - 3/40)) +
    ∏ i, exp (1/40 - |proj v (w i)| / 16)

private theorem avg_score (v : I → ℝ) (hv : ∑ i, v i ^ 2 = 1) (p : ℕ) :
    (𝔼 w : Fin p → Signs I, score v w) ≤ 2 * exp (-(p:ℝ) / 256) := by
  obtain ⟨h₁,h₂⟩ := exp_rows v hv
  have h := add_le_add (pow_le_pow_left₀ (expect_nonneg fun _ _ => (exp_pos _).le) h₁ p)
    (pow_le_pow_left₀ (expect_nonneg fun _ _ => (exp_pos _).le) h₂ p)
  rw [expect_pow, expect_pow, ← two_mul, ← exp_nat_mul] at h
  simpa [score, expect_add_distrib, ← mul_div_assoc] using h

omit [DecidableEq I] in
private theorem score_good (v : I → ℝ) {p : ℕ} (w : Fin p → Signs I)
    (h : score v w < 1) :
    2/5 * p ≤ ∑ i, |proj v (w i)| ∧ ∑ i, |proj v (w i)| ≤ 6/5 * (p:ℝ) := by
  unfold score at h
  rw [← exp_sum, ← exp_sum] at h
  have helper (a b : ℝ) (ha : exp a + exp b < 1) : a < 0 ∧ b < 0 :=
    ⟨exp_lt_one_iff.mp (by linarith [exp_pos b]), exp_lt_one_iff.mp (by linarith [exp_pos a])⟩
  have ht := helper _ _ h
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_div] at ht
  constructor <;> linarith only [ht.1, ht.2]

/-- The number of independent rows. -/
def rows (n : ℕ) := ⌈1024 * log n⌉₊

theorem rows_pos {n : ℕ} (hn : 2 ≤ n) : 0 < rows n := by
  exact Nat.ceil_pos.mpr (by linarith [log_half_le hn])

theorem rows_le {n : ℕ} (hn : 2 ≤ n) : (rows n : ℝ) ≤ 1026 * log n := by
  have h := log_half_le hn
  unfold rows
  linarith [Nat.ceil_lt_add_one (show 0 ≤ 1024 * log n by linarith)]

private theorem sufficient {n : ℕ} (hn : 2 ≤ n) :
    (n:ℝ)^2 * (2 * exp (-(rows n : ℝ) / 256)) < 1 := by
  have h : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hrow : 1024 * log n ≤ rows n := Nat.le_ceil _
  have he : exp (-(rows n : ℝ) / 256) ≤ ((n:ℝ)^4)⁻¹ := by
    rw [← exp_log (show 0 < (n:ℝ)^4 by positivity), ← exp_neg, log_pow, exp_le_exp]
    push_cast
    linarith
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg _)) ?_
  field_simp
  nlinarith

omit [DecidableEq I] in
theorem sq_pos {x y : I → ℝ} (h : x ≠ y) : 0 < sqDist x y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, mem_univ i, sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩

def direction (x y : I → ℝ) (i : I) := (√(sqDist x y))⁻¹ * (x i - y i)

omit [DecidableEq I] in
theorem direction_unit {x y : I → ℝ} (h : x ≠ y) : ∑ i, direction x y i ^ 2 = 1 := by
  have hp := sq_pos h
  simp only [direction, mul_pow, ← mul_sum, inv_pow, sq_sqrt hp.le]
  exact inv_mul_cancel₀ hp.ne'

variable {X : Type} [Fintype X]

private theorem choose_rows (hn : 2 ≤ Fintype.card X) (h : X → I → ℝ) :
    ∃ w : Fin (rows (Fintype.card X)) → Signs I,
      ∀ x y, h x ≠ h y → score (direction (h x) (h y)) w < 1 := by
  classical
  let n := Fintype.card X
  let p := rows n
  let s := univ.filter (fun xy : X × X => h xy.1 ≠ h xy.2)
  let F := fun (w : Fin p → Signs I) (xy : X × X) =>
    score (direction (h xy.1) (h xy.2)) w
  have hav : (𝔼 w, ∑ xy ∈ s, F w xy) < 1 := by
    rw [expect_sum_comm]
    calc
      _ ≤ ∑ _ ∈ s, 2 * exp (-(p:ℝ)/256) :=
        sum_le_sum fun _ hmem => avg_score _ (direction_unit (mem_filter.mp hmem).2) _
      _ ≤ (n:ℝ)^2 * (2 * exp (-(p:ℝ)/256)) := by
        rw [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have ht := s.card_le_univ
        rw [Fintype.card_prod] at ht
        exact_mod_cast (show s.card ≤ n^2 by simpa [sq,n] using ht)
      _ < _ := sufficient hn
  obtain ⟨w, -, hw⟩ := exists_lt_of_expect_lt univ_nonempty hav
  refine ⟨w, fun x y hne => ?_⟩
  have hpos (xy) : 0 ≤ F w xy := by unfold F score; positivity
  exact (single_le_sum (f := F w) (fun xy _ => hpos xy)
    (show (x,y) ∈ s from mem_filter.mpr ⟨mem_univ _,hne⟩)).trans_lt hw

private def project {p : ℕ} (w : Fin p → Signs I) (x : I → ℝ) (i : Fin p) :=
  5 / (2 * (p:ℝ)) * proj x (w i)

omit [DecidableEq I] in
private theorem realized {p : ℕ} (hp : 0 < p) (w : Fin p → Signs I)
    {x y : I → ℝ} (hne : x ≠ y) (hs : score (direction x y) w < 1) :
    √(sqDist x y) ≤ taxi (project w x) (project w y) ∧
      taxi (project w x) (project w y) ≤ 3 * √(sqDist x y) := by
  have hd := sqrt_pos.mpr (sq_pos hne)
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have he :
      taxi (project w x) (project w y) =
      (5 / (2*(p:ℝ)) * √(sqDist x y)) * ∑ i, |proj (direction x y) (w i)| := by
    rw [taxi, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    change |5 / (2*(p:ℝ)) * proj x (w i) - 5 / (2*(p:ℝ)) * proj y (w i)| = _
    unfold direction
    rw [proj_scale,proj_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hd),
      abs_of_pos (show 0 < 5/(2*(p:ℝ)) by positivity)]
    field_simp
  rw [he]
  obtain ⟨hl,hu⟩ := score_good _ w hs
  have hpos : 0 ≤ 5 / (2 * (p:ℝ)) * √(sqDist x y) := by positivity
  constructor
  · exact le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left hl hpos)
  · exact le_trans (mul_le_mul_of_nonneg_left hu hpos) (le_of_eq (by field_simp; norm_num))

/-- The projection estimate (2.8) for any finite Hilbert coordinate array. -/
theorem hilbert_to_l1 (hn : 2 ≤ Fintype.card X) (h : X → I → ℝ) :
    ∃ J : (I → ℝ) → Fin (rows (Fintype.card X)) → ℝ, ∀ x y,
      √(sqDist (h x) (h y)) ≤ taxi (J (h x)) (J (h y)) ∧
      taxi (J (h x)) (J (h y)) ≤ 3 * √(sqDist (h x) (h y)) := by
  obtain ⟨w,hw⟩ := choose_rows hn h
  refine ⟨project w, fun x y => ?_⟩
  by_cases he : h x = h y
  · simp [he]
  exact realized (rows_pos hn) w he (hw x y he)

end Projection
end L1DR
