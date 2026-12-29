import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Rademacher projections on an arbitrary finite coordinate set. -/

noncomputable section
open scoped BigOperators
open Finset Real
namespace L1DR

abbrev Signs (ι : Type) := ι → Bool

namespace Signs

variable {ι : Type} [DecidableEq ι]

def flip (i : ι) (ω : Signs ι) : Signs ι := fun j => if j = i then !(ω j) else ω j

@[simp] theorem flip_flip (i : ι) (ω : Signs ι) : flip i (flip i ω) = ω := by
  ext j
  by_cases h : j = i <;> simp [flip, h]

theorem flip_comm (i j : ι) (ω : Signs ι) :
    flip i (flip j ω) = flip j (flip i ω) := by
  ext k
  simp only [flip]
  split_ifs <;> rfl

def coeff (ω : Signs ι) (i : ι) : ℝ := if ω i then 1 else -1

omit [DecidableEq ι] in
@[simp] theorem coeff_sq (ω : Signs ι) (i : ι) : coeff ω i ^ 2 = 1 := by
  unfold coeff
  split <;> norm_num

theorem coeff_flip (ω : Signs ι) (i : ι) : coeff (flip i ω) i = -coeff ω i := by
  cases he : ω i <;> simp [coeff, flip, he]

theorem coeff_flip_of_ne (ω : Signs ι) {i j : ι} (hne : j ≠ i) :
    coeff (flip i ω) j = coeff ω j := by
  simp [coeff, flip, hne]

variable [Fintype ι]

theorem avg_flip (i : ι) (f : Signs ι → ℝ) : (𝔼 ω, f (flip i ω)) = univ.expect f :=
  Fintype.expect_equiv (Function.Involutive.toPerm _ (flip_flip i)) _ f (fun _ => rfl)

theorem avg_split (i : ι) (f : Signs ι → ℝ) :
    univ.expect f = (𝔼 ω, (f ω + f (flip i ω)) / 2) := by
  rw [← expect_div, expect_add_distrib, avg_flip]
  ring

def proj (v : ι → ℝ) (ω : Signs ι) : ℝ := ∑ i, coeff ω i * v i

omit [DecidableEq ι] in
theorem proj_sub (v w : ι → ℝ) (ω : Signs ι) :
    proj (fun i => v i - w i) ω = proj v ω - proj w ω := by
  simp [proj, mul_sub, sum_sub_distrib]

omit [DecidableEq ι] in
theorem proj_scale (t : ℝ) (v : ι → ℝ) (ω : Signs ι) :
    proj (fun i => t * v i) ω = t * proj v ω := by
  simp only [proj, mul_sum, mul_left_comm t]

omit [Fintype ι] in
private theorem flip_rest {s : Finset ι} {i : ι} (hi : i ∉ s) (v : ι → ℝ) (ω : Signs ι) :
    ∑ j ∈ s, coeff (flip i ω) j * v j = ∑ j ∈ s, coeff ω j * v j := by
  refine sum_congr rfl fun j hj => ?_
  rw [coeff_flip_of_ne ω (show j ≠ i by rintro rfl; contradiction)]

theorem proj_flip (i : ι) (v : ι → ℝ) (ω : Signs ι) :
    proj v ω - proj v (flip i ω) = 2 * coeff ω i * v i := by
  unfold proj
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => coeff (flip i ω) j * v j)
    (mem_univ i), coeff_flip, flip_rest (notMem_erase _ _)]
  ring

theorem avg_proj (v : ι → ℝ) : univ.expect (proj v) = 0 := by
  unfold proj
  rw [expect_sum_comm]
  apply sum_eq_zero
  intro i _
  rw [avg_split i]
  simp only [coeff_flip, neg_mul, add_neg_cancel, zero_div, Fintype.expect_const]

private theorem moments_aux (v : ι → ℝ) (s : Finset ι) :
    (𝔼 ω, (∑ j ∈ s, coeff ω j * v j)^2) = ∑ j ∈ s, v j ^ 2 ∧
    (𝔼 ω, (∑ j ∈ s, coeff ω j * v j)^4) ≤ 3 * (∑ j ∈ s, v j ^ 2)^2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let Z := fun ω : Signs ι => ∑ j ∈ s, coeff ω j * v j
    simp only [sum_insert hi]
    constructor
    · rw [avg_split i]
      have h2 (ω : Signs ι) :
          ((coeff ω i * v i + Z ω)^2 + (coeff (flip i ω) i * v i + Z (flip i ω))^2) / 2 =
            v i^2 + Z ω ^ 2 := by
        rw [coeff_flip, show Z (flip i ω) = Z ω from flip_rest hi v ω]
        linear_combination v i ^ 2 * coeff_sq ω i
      rw [expect_congr (s := univ) rfl (fun ω _ => h2 ω), expect_add_distrib, Fintype.expect_const, ih.1]
    · rw [avg_split i]
      have h4 (ω : Signs ι) :
          ((coeff ω i * v i + Z ω)^4 + (coeff (flip i ω) i * v i + Z (flip i ω))^4) / 2 =
            v i^4 + (6 * v i ^ 2) * Z ω ^ 2 + Z ω ^ 4 := by
        rw [coeff_flip, show Z (flip i ω) = Z ω from flip_rest hi v ω]
        linear_combination ((coeff ω i ^ 2 + 1) * v i ^ 4 + 6 * v i ^ 2 * Z ω ^ 2) * coeff_sq ω i
      rw [expect_congr (s := univ) rfl (fun ω _ => h4 ω), expect_add_distrib,
        expect_add_distrib, Fintype.expect_const, ← mul_expect, ih.1]
      have hz : (𝔼 ω, Z ω ^ 4) ≤ 3 * (∑ j ∈ s, v j ^ 2)^2 := ih.2
      nlinarith [sq_nonneg (v i ^ 2)]

theorem avg_proj_sq (v : ι → ℝ) : (𝔼 ω, proj v ω ^ 2) = ∑ i, v i ^ 2 :=
  (moments_aux v univ).1

theorem avg_proj_fourth (v : ι → ℝ) :
    (𝔼 ω, proj v ω ^ 4) ≤ 3 * (∑ i, v i ^ 2)^2 :=
  (moments_aux v univ).2

theorem avg_exp_proj (v : ι → ℝ) (t : ℝ) :
    (𝔼 ω, exp (t * proj v ω)) ≤ exp ((t^2 / 2) * ∑ i, v i ^ 2) := by
  suffices ∀ s : Finset ι, (𝔼 ω, exp (t * ∑ j ∈ s, coeff ω j * v j)) ≤
      exp ((t^2 / 2) * ∑ j ∈ s, v j ^ 2) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [avg_split i, sum_insert hi, mul_add, exp_add]
    let Z := fun ω : Signs ι => ∑ j ∈ s, coeff ω j * v j
    have h (ω : Signs ι) :
        (exp (t * (coeff ω i * v i + Z ω)) +
          exp (t * (coeff (flip i ω) i * v i + Z (flip i ω)))) / 2 =
            cosh (t * v i) * exp (t * Z ω) := by
      rw [coeff_flip, show Z (flip i ω) = Z ω from flip_rest hi v ω, cosh_eq,
        mul_add, mul_add, exp_add, exp_add]
      cases he : ω i <;> simp [coeff, he] <;> ring
    simp only [sum_insert hi]
    rw [expect_congr (s := univ) rfl (fun ω _ => h ω), ← mul_expect]
    refine mul_le_mul ?_ ih (expect_nonneg fun _ _ => (exp_pos _).le) (exp_pos _).le
    exact (cosh_le_exp_half_sq _).trans_eq (by congr 1; ring)

end Signs
end L1DR
