import DimensionReduction.Average
import DimensionReduction.Signs

/-! The cube Poincaré inequality and an application to maxima of linear forms.
The variance bound for the maximum is independent of the number of forms. -/

noncomputable section
open scoped BigOperators
open Fintype (balance balance_apply)
open Finset
namespace L1DR.Signs
variable {ι : Type} [DecidableEq ι] [Fintype ι]

private theorem flip_constant (f : Signs ι → ℝ) (h : ∀ i ω, f (flip i ω) = f ω)
    (ω η : Signs ι) : f ω = f η := by
  let mix (s : Finset ι) : Signs ι := fun j => if j ∈ s then η j else ω j
  suffices ∀ s, f (mix s) = f ω by simpa [mix] using (this univ).symm
  intro s
  induction s using Finset.induction_on with
  | empty => simp [mix]
  | @insert i s hi ih =>
    have step : mix (insert i s) = if η i = ω i then mix s else flip i (mix s) := by
      funext j
      by_cases hj : j = i
      · subst j
        cases hl : η i <;> cases hr : ω i <;> simp [mix, flip, hi, hl, hr]
      · split <;> simp [mix, flip, hj]
    rw [step]
    split <;> simp only [h, ih]

private def edge (f : Signs ι → ℝ) (i : ι) :=
  (𝔼 ω, (f ω - f (flip i ω))^2)

private theorem edge_symm_le (f : Signs ι → ℝ) (i j : ι) :
    edge (fun ω => (f ω + f (flip i ω)) / 2) j ≤ edge f j := by
  unfold edge
  conv_rhs => rw [avg_split i]
  refine expect_le_expect (s := univ) fun ω _ => ?_
  rw [flip_comm j i]
  linarith only [sq_nonneg (f ω - f (flip j ω) - (f (flip i ω) - f (flip i (flip j ω))))]

/-- The Poincaré inequality on a finite product of independent signs. -/
theorem cube_variance (f : Signs ι → ℝ) :
    4 * (𝔼 ω, balance f ω ^ 2) ≤ ∑ i, (𝔼 ω, (f ω - f (flip i ω))^2) := by
  suffices ∀ s : Finset ι, ∀ g : Signs ι → ℝ, (∀ i ∉ s, ∀ ω, g (flip i ω) = g ω) →
      4 * (𝔼 ω, balance g ω ^ 2) ≤ ∑ i ∈ s, edge g i from
    this univ f (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro g hg
    have h := flip_constant g (by simpa using hg)
    have he : g = fun _ => g (fun _ => false) := funext fun ω => h ω _
    rw [he]
    simp [balance_apply]
  | @insert i s hi ih =>
    intro g hg
    let u := fun ω => (g ω + g (flip i ω)) / 2
    have hu : ∀ j ∉ s, ∀ ω, u (flip j ω) = u ω := by
      intro j hj ω
      by_cases he : j = i
      · subst j
        simp [u, add_comm]
      · have hj' := hg j (by simp [hj, he])
        simp only [u, flip_comm i j, hj']
    have havg : univ.expect u = univ.expect g := (avg_split i g).symm
    have hvar :
        4 * (𝔼 ω, balance g ω ^ 2) =
          edge g i + 4 * (𝔼 ω, balance u ω ^ 2) := by
      rw [avg_balance_sq, avg_balance_sq, havg]
      have hs : 4 * (𝔼 ω, g ω ^ 2) = edge g i + 4 * (𝔼 ω, u ω ^ 2) := by
        rw [avg_split i (fun ω => g ω ^ 2), edge, mul_expect, mul_expect, ← expect_add_distrib]
        exact expect_congr rfl fun ω _ => by dsimp [u]; ring
      linarith only [hs]
    rw [sum_insert hi, hvar]
    exact add_le_add le_rfl ((ih u hu).trans (sum_le_sum fun j _ => edge_symm_le g i j))

/-- Only positive changes need to be charged, which allows the maximizing
index at the original sign vector to be used for every coordinate. -/
theorem cube_variance_le {f : Signs ι → ℝ} {B : ℝ}
    (h : ∀ ω, ∑ i, (max (f ω - f (flip i ω)) 0)^2 ≤ B) :
    2 * (𝔼 ω, balance f ω ^ 2) ≤ B := by
  have ht := cube_variance f
  have he (i : ι) : (𝔼 ω, (f ω - f (flip i ω))^2) =
      2 * (𝔼 ω, (max (f ω - f (flip i ω)) 0)^2) := by
    conv_rhs => rw [avg_split i]
    rw [mul_expect]
    apply expect_congr rfl
    intro ω _
    rw [flip_flip]
    rcases le_total (f ω) (f (flip i ω)) with h'|h'
    · rw [max_eq_right (sub_nonpos.mpr h'), max_eq_left (sub_nonneg.mpr h')]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h'), max_eq_right (sub_nonpos.mpr h')]
      ring
  simp_rw [he] at ht
  rw [← mul_sum, ← expect_sum_comm] at ht
  linarith only [ht, expect_le univ_nonempty (fun ω _ => h ω)]

/-- A maximum of linear forms whose coefficient vectors have squared length
at most D has variance at most 2D. -/
theorem variance_max {X : Type} {s : Finset X} (hs : s.Nonempty)
    (v : X → ι → ℝ) {D : ℝ} (hD : ∀ x ∈ s, ∑ i, v x i ^ 2 ≤ D) :
    (𝔼 ω, balance (fun η => s.sup' hs (fun x => proj (v x) η)) ω ^ 2) ≤ 2 * D := by
  let f := fun η => s.sup' hs (fun x => proj (v x) η)
  have h (ω : Signs ι) : ∑ i, max (f ω - f (flip i ω)) 0 ^ 2 ≤ 4 * D := by
    obtain ⟨x, hx, he⟩ := exists_mem_eq_sup' hs (fun x => proj (v x) ω)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hD x hx) (by norm_num : (0:ℝ) ≤ 4))
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have hi : f ω - f (flip i ω) ≤ 2 * coeff ω i * v x i := by
      rw [← proj_flip, show f ω = _ from he]
      exact sub_le_sub_left (le_sup' (fun z => proj (v z) (flip i ω)) hx) _
    calc
      _ ≤ |2 * coeff ω i * v x i| ^ 2 :=
        pow_le_pow_left₀ (le_max_right _ _) (max_le (hi.trans (le_abs_self _)) (abs_nonneg _)) 2
      _ = _ := by rw [sq_abs, mul_pow, mul_pow, coeff_sq]; ring
  linarith only [cube_variance_le h]

end L1DR.Signs
