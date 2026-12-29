import DimensionReduction.Barrier
import Mathlib.Algebra.BigOperators.Field

/-! Moving each barrier and adding a single measurement.
The lower potential estimate uses completion of a square in the old form. -/

noncomputable section
open Finset Module
namespace L1DR.BSS.Frame

variable {E I : Type*} [AddCommGroup E] [Module ℝ E] [Fintype I]
  {F : Frame E I} {w v : I → ℝ}

theorem shift_form (F : Frame E I) {δ : ℝ} (h : ∀ i, v i = w i + δ) (x : E) :
    F.form v x x = F.form w x x + δ * F.size x := by
  simp only [form_sq, size, h, add_mul, sum_add_distrib, mul_sum]

variable [FiniteDimensional ℝ E]

/-- A single identity for both directions of motion. -/
theorem shift (hw : F.Pos w) (hv : F.Pos v)
    {δ : ℝ} (h : ∀ i, v i = w i + δ) (t : ℝ) :
    δ * (∑ i, F.size (F.col v i)) ≤ (1-2*t) * F.phi v + t^2 * F.phi w := by
  simp only [phi, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have he := hw.nonneg (F.col v i - t • F.col w i)
  have h₁ : F.form w (F.col v i) (F.col w i) = F.diag v i := by
    rw [F.comm, hw.solve]; rfl
  have h₂ := F.shift_form h (F.col v i)
  rw [hv.solve] at h₂
  simp only [map_sub, map_smul, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
    hw.solve, h₁, diag] at he ⊢
  linarith only [he,h₂]

variable [Nontrivial E]

theorem shift_lt (hw : F.Pos w) (hv : F.Pos v)
    {δ : ℝ} (hδ : 0 < δ) (h : ∀ i, v i = w i + δ) :
    F.phi v < F.phi w := by
  linarith only [shift hw hv h 1, mul_pos hδ hv.positive_sum]

/-- The two inequalities defining an admissible inverse step size. -/
def upperScore (F : Frame E I) (w v : I → ℝ) (i : I) :=
  F.size (F.col v i) / (F.phi w - F.phi v) + F.diag v i

def lowerScore (F : Frame E I) (w v : I → ℝ) (i : I) :=
  F.size (F.col v i) / (F.phi v - F.phi w) - F.diag v i

theorem upper_sum (hw : F.Pos w) (hv : F.Pos v)
    {δ b : ℝ} (hδ : 0 < δ) (h : ∀ i, v i = w i + δ) (hb : F.phi w ≤ b) :
    ∑ i, F.upperScore w v i < δ⁻¹ + b := by
  have he := shift_lt hw hv hδ h
  have hi : (∑ i, F.size (F.col v i)) / (F.phi w - F.phi v) ≤ δ⁻¹ := by
    rw [div_le_iff₀ (sub_pos.mpr he), inv_mul_eq_div, le_div_iff₀ hδ]
    linarith only [shift hw hv h 1]
  simp only [upperScore, sum_add_distrib, ← sum_div]
  change _ + F.phi v < _
  linarith

theorem lower_sum (hw : F.Pos w) (hv : F.Pos v)
    {b : ℝ} (h : ∀ i, v i = w i + -1) (hb : F.phi w ≤ b) (h₀ : b ≤ 1) :
    1 - b ≤ ∑ i, F.lowerScore w v i := by
  have he : F.phi w < F.phi v :=
    shift_lt hv hw (by norm_num : (0:ℝ) < 1) (fun i => by linarith [h i])
  let D := F.phi v - F.phi w
  have hd : 0 < D := sub_pos.mpr he
  have heq := shift hw hv h (1+D)
  have hx : (∑ i, F.size (F.col v i)) ≥ D + D^2 := by
    rw [show F.phi v = D + F.phi w by unfold D; ring] at heq
    linarith only [heq, mul_le_mul_of_nonneg_left (show F.phi w ≤ 1 by linarith) (sq_nonneg D)]
  have hi : 1 + D ≤ (∑ i, F.size (F.col v i)) / D := by
    rw [le_div_iff₀ hd]
    linarith only [hx]
  simp only [lowerScore, sum_sub_distrib, ← sum_div]
  change _ / D - F.phi v ≥ _
  unfold D at *
  linarith only [hi, hb]

section Update
variable [DecidableEq I]
omit [Nontrivial E]

/-- Change just one coefficient. -/
def bump (w : I → ℝ) (i : I) (t : ℝ) : I → ℝ :=
  fun j => w j + if i = j then t else 0

omit [FiniteDimensional ℝ E] in
theorem bump_form (F : Frame E I) (w : I → ℝ) (i : I) (t : ℝ) (x y : E) :
    F.form (bump w i t) x y = F.form w x y + t * (F.c i x * F.c i y) := by
  simp [form_eq, bump, add_mul, sum_add_distrib, ite_mul]

theorem bump_pos (hw : F.Pos w) (i : I) {t : ℝ} (ht : 0 < 1 + t * F.diag w i) :
    F.Pos (bump w i t) := by
  intro x hx
  rw [bump_form, ← sq]
  rcases le_total 0 t with h|h
  · exact add_pos_of_pos_of_nonneg (hw x hx) (mul_nonneg h (sq_nonneg _))
  · linarith only [mul_pos ht (hw x hx), mul_le_mul_of_nonpos_left (hw.coord i x) h]

theorem bump_col (hw : F.Pos w) (i j : I) {t : ℝ} (ht : 0 < 1 + t * F.diag w i) :
    F.col (bump w i t) j = F.col w j -
      (t / (1 + t * F.diag w i) * F.c i (F.col w j)) • F.col w i := by
  have hp := bump_pos hw i ht
  apply hp.injective
  rw [hp.solve]
  ext y
  rw [bump_form]
  simp only [map_sub, map_smul, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
    hw.solve]
  unfold diag at *
  field_simp
  ring

theorem bump_phi (hw : F.Pos w) (i : I) {t : ℝ} (ht : 0 < 1 + t * F.diag w i) :
    F.phi (bump w i t) = F.phi w - t / (1 + t * F.diag w i) * F.size (F.col w i) := by
  rw [phi, phi, size, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [diag, bump_col hw i j ht, map_sub, map_smul, hw.symm i j, smul_eq_mul]
  unfold diag
  ring

end Update
end L1DR.BSS.Frame
