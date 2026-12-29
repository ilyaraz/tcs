import DimensionReduction.Basic

/-! Local averaging of maxima. A sufficiently fine *finite* grid of radii
suffices on a finite space. Shifting the grid costs only its two ends. -/

noncomputable section
open scoped BigOperators
open Finset
namespace L1DR
variable {X : Type} [MetricSpace X] [Fintype X]

def Fine (X : Type) [MetricSpace X] (s : ℝ) (m : ℕ) : Prop :=
  ∀ x y : X, x ≠ y → s ≤ m * dist x y

theorem fine_exists (X : Type) [MetricSpace X] [Fintype X] (s : ℝ) :
    ∃ m : ℕ, 0 < m ∧ Fine X s m := by
  obtain ⟨m,hm⟩ := exists_nat_ge (∑ p : X × X, |s / dist p.1 p.2|)
  refine ⟨m+1, Nat.succ_pos _, fun x y hxy => ?_⟩
  rw [← div_le_iff₀ (dist_pos.mpr hxy)]
  calc
    _ ≤ _ := le_abs_self _
    _ ≤ _ := single_le_sum (f := fun p : X × X => |s / dist p.1 p.2|)
      (fun _ _ => abs_nonneg _) (mem_univ (x,y))
    _ ≤ _ := hm.trans (by norm_cast; omega)

namespace MaxAverage
variable {s : ℝ} {m : ℕ}

def rad (s : ℝ) (m i : ℕ) : ℝ := i * s / m

theorem rad_nonneg (hs : 0 ≤ s) (m i : ℕ) : 0 ≤ rad s m i := by
  unfold rad
  positivity

/-- Average of maxima over radii i s/m for i = 0,...,m-1. -/
def window (hs : 0 < s) (m : ℕ) (f : X → ℝ) (x : X) (i : ℕ) : ℝ :=
  (ball x (rad s m i)).sup' (ball_nonempty _ (rad_nonneg hs.le _ _)) f

def smooth (hs : 0 < s) (m : ℕ) (f : X → ℝ) (x : X) : ℝ :=
  𝔼 i : Fin m, window hs m f x i

theorem rad_le (hs : 0 < s) (hm : 0 < m) {i : ℕ} (hi : i ≤ m) : rad s m i ≤ s := by
  unfold rad
  rw [div_le_iff₀ (by positivity), mul_comm s]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hs.le

private theorem shifted {f g : ℕ → ℝ} {lo hi : ℝ} {p m : ℕ}
    (hup : ∀ i < p, f (m + i) ≤ hi) (hlo : ∀ i < p, lo ≤ f i)
    (h : ∀ i, g i ≤ f (p + i)) :
    ∑ i ∈ range m, g i - ∑ i ∈ range m, f i ≤ p * (hi - lo) := by
  have h₁ := sum_le_sum (s := range p) fun i hi' => hup i (mem_range.mp hi')
  have h₂ := sum_le_sum (s := range p) fun i hi' => hlo i (mem_range.mp hi')
  have h₃ := sum_le_sum (s := range m) fun i _ => h i
  have h₄ := sum_range_add f m p
  rw [add_comm m p, sum_range_add f] at h₄
  simp only [sum_const, card_range, nsmul_eq_mul] at h₁ h₂
  linarith only [h₁, h₂, h₃, h₄]

private theorem compare (hs : 0 < s) (hm : 0 < m) (f : X → ℝ)
    {x y : X} {p : ℕ} (hp : p ≤ m) (hd : dist x y ≤ rad s m p)
    {lo hi : ℝ} (hlo : lo ≤ f x) (hhi : ∀ z, dist x z ≤ 2*s → f z ≤ hi) :
    smooth hs m f y - smooth hs m f x ≤ p * (hi - lo) / m := by
  simp only [smooth, Fintype.expect_eq_sum_div_card]
  rw [Fintype.card_fin, ← sub_div, Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
  refine div_le_div_of_nonneg_right (shifted ?_ ?_ ?_) (by positivity)
  · intro i hi'
    apply sup'_le
    intro z hz
    apply hhi
    refine (mem_ball.mp hz).trans ?_
    have hi'' := rad_le hs hm (hi'.le.trans hp)
    unfold rad at *
    push_cast
    rw [add_mul, add_div, mul_div_cancel_left₀ s (by positivity : (m:ℝ) ≠ 0)]
    linarith
  · intro i _
    exact hlo.trans (le_sup' f (mem_ball.mpr (by simpa using rad_nonneg hs.le m i)))
  · intro i
    apply sup'_le
    intro z hz
    refine le_sup' f (mem_ball.mpr ((dist_triangle x y z).trans ?_))
    have hrad : rad s m (p+i) = rad s m p + rad s m i := by simp [rad, add_mul, add_div]
    rw [hrad]
    exact add_le_add hd (mem_ball.mp hz)

/-- The pointwise bound is uniform in y in the whole s-ball at x. -/
theorem local_bound (hs : 0 < s) (hm : 0 < m) (hf : Fine X s m) (f : X → ℝ)
    {x y : X} (hd : dist x y ≤ s) {lo hi : ℝ}
    (h : ∀ z, dist x z ≤ 3*s → lo ≤ f z ∧ f z ≤ hi) :
    |smooth hs m f x - smooth hs m f y| ≤ (2 * dist x y / s) * (hi - lo) := by
  have hx := h x (by rw [dist_self]; positivity)
  have hnn : 0 ≤ hi-lo := sub_nonneg.mpr (hx.1.trans hx.2)
  by_cases he : x = y
  · simp [he]
  have hy := h y (by linarith)
  let a := (m:ℝ) * dist x y / s
  let p := ⌈a⌉₊
  have ha : 1 ≤ a := (one_le_div hs).mpr (hf x y he)
  have hp : p ≤ m := Nat.ceil_le.mpr ((div_le_iff₀ hs).mpr
    (mul_le_mul_of_nonneg_left hd (by positivity)))
  have hpm : dist x y ≤ rad s m p := by
    unfold rad
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (div_le_iff₀ hs).mp (Nat.le_ceil a)
  have hxy := compare hs hm f hp hpm hx.1 (fun z hz => (h z (by linarith)).2)
  have hyx := compare hs hm f hp (x := y) (y := x) (by rwa [dist_comm]) hy.1
    (fun z hz => (h z (by linarith [dist_triangle x y z])).2)
  refine (abs_sub_le_iff.mpr ⟨hyx,hxy⟩).trans ?_
  have hpa : (p : ℝ) ≤ 2*a := by
    have := Nat.ceil_lt_add_one (show 0 ≤ a by linarith)
    dsimp [p]
    linarith
  calc
    _ ≤ (2*a) * (hi-lo) / m :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpa hnn) (by positivity)
    _ = _ := by unfold a; field_simp

end MaxAverage
end L1DR
