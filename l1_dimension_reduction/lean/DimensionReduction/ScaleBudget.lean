import DimensionReduction.Scale

/-! Rank truncation. Use a telescoping potential for the Lipschitz bound,
with one term for small radii and one for local growth. Doubling the mass at
rank k pays for the variation of the cutoff itself. -/

noncomputable section
open scoped BigOperators
open Finset Real
namespace L1DR.Rank

variable {X I : Type} [MetricSpace X] [Fintype X] [Fintype I] [DecidableEq I]
    {k : ℕ} (R : Rank X k)

def mass (x : X) (s : ℝ) : ℝ :=
  if R.r x ≤ s then 2 * (k:ℝ) else (ball x s).card

theorem mass_upper (x : X) (s : ℝ) : R.mass x s ≤ 2 * k := by
  unfold mass
  split
  · exact le_rfl
  · rename_i h
    have : (ball x s).card < k := lt_of_not_ge (mt (R.count x _).mp h)
    exact_mod_cast (by omega : (ball x s).card ≤ 2 * k)

theorem mass_lower (hk : 2 ≤ k) (x : X) {s : ℝ} (hs : 0 ≤ s) : 1 ≤ R.mass x s := by
  unfold mass
  split
  · exact_mod_cast (by omega : 1 ≤ 2 * k)
  · exact_mod_cast (card_pos.mpr (ball_nonempty x hs))

theorem mass_mono (x : X) : Monotone (R.mass x) := by
  intro s t h
  by_cases hrt : R.r x ≤ t
  · rw [show R.mass x t = 2*k from by simp [mass, hrt]]
    exact R.mass_upper x s
  · have hrs : ¬ R.r x ≤ s := fun he => hrt (he.trans h)
    simp only [mass, ite_eq_right hrt, ite_eq_right hrs]
    exact_mod_cast card_le_card (ball_mono x h)

theorem mass_gain (x : X) {s : ℝ} (hs : 0 < s) (h : 9*s < R.r x) :
    growth x s ≤ log (R.mass x (64*s)) - log (R.mass x s) := by
  have h₁ : 0 < (ball x s).card := card_pos.mpr (ball_nonempty x hs.le)
  have h₂ : 0 < (ball x (9*s)).card := card_pos.mpr (ball_nonempty x (by positivity))
  have hx : R.mass x s = (ball x s).card := by simp [mass, show ¬ R.r x ≤ s by linarith]
  have hy : R.mass x (9*s) = (ball x (9*s)).card := by simp [mass, not_le.mpr h]
  rw [growth, log_div (by positivity) (by positivity), hx, ← hy]
  refine sub_le_sub ?_ le_rfl
  exact log_le_log (hy.symm ▸ by positivity) (R.mass_mono x (by linarith))

def amp (x : X) (s : ℝ) : ℝ := max (min s (R.r x - 16*s)) 0

theorem amp_nonneg (x : X) (s : ℝ) : 0 ≤ R.amp x s := le_max_right _ _

theorem amp_le (x : X) {s : ℝ} (hs : 0 ≤ s) : R.amp x s ≤ s :=
  max_le (min_le_left _ _) hs

theorem amp_zero (x : X) {s : ℝ} (h : R.r x ≤ 16*s) : R.amp x s = 0 :=
  max_eq_right ((min_le_right _ _).trans (sub_nonpos.mpr h))

theorem amp_full (x : X) {s : ℝ} (hs : 0 ≤ s) (h : 17*s ≤ R.r x) : R.amp x s = s := by
  rw [amp, min_eq_left (by linarith), max_eq_left hs]

theorem amp_change (x y : X) (s : ℝ) : |R.amp x s - R.amp y s| ≤ dist x y := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self, abs_zero, sub_sub_sub_cancel_right]
  have h := R.lip y x
  rw [dist_comm y] at h
  exact max_le dist_nonneg (abs_sub_le_iff.mpr (by constructor <;> linarith [R.lip x y]))

def account (x : X) (d s : ℝ) : ℝ :=
  24 * min d (s/2) ^ 2 + 800 * d^2 * log (R.mass x s)

theorem account_mono (hk : 2 ≤ k) (x : X) {d s t : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s) (hst : s ≤ t) :
    R.account x d s ≤ R.account x d t := by
  unfold account
  have hp := R.mass_lower hk x hs
  gcongr
  · exact R.mass_mono x hst

theorem account_nonneg (hk : 2 ≤ k) (x : X) {d s : ℝ} (hs : 0 ≤ s) :
    0 ≤ R.account x d s :=
  add_nonneg (by positivity) (mul_nonneg (by positivity) (log_nonneg (R.mass_lower hk x hs)))

theorem account_upper (hk : 2 ≤ k) (x : X) {d s : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s) :
    R.account x d s ≤ 1648 * log k * d^2 := by
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hlog := log_le_log (by linarith [R.mass_lower hk x hs]) (R.mass_upper x s)
  rw [log_mul (by norm_num) hk'.ne'] at hlog
  have h2 := log_le_log (show (0:ℝ) < 2 by norm_num) (show (2:ℝ) ≤ k by exact_mod_cast hk)
  have hmin : min d (s/2)^2 ≤ d^2 :=
    pow_le_pow_left₀ (by positivity) (min_le_left _ _) 2
  unfold account
  linarith only [hmin, mul_le_mul_of_nonneg_left hlog (sq_nonneg d),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg d),
    mul_le_mul_of_nonneg_left (log_half_le hk) (sq_nonneg d)]

variable {s : ℝ}

def piece (A : FixedScale X I s) (x : X) (ω : Signs I) := R.amp x s * A.val x ω

theorem piece_size (A : FixedScale X I s) (hs : 0 < s) (x : X) :
    (𝔼 ω, R.piece A x ω ^ 2) ≤ s^2 * 3 := by
  simp only [piece, mul_pow, ← mul_expect]
  exact mul_le_mul (pow_le_pow_left₀ (R.amp_nonneg _ _) (R.amp_le x hs.le) 2)
    (A.size x) (expect_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

theorem piece_far (A : FixedScale X I s) (hs : 0 < s) (x y : X) (hr : 17*s ≤ R.r x)
    (hd : scaleFactor*s ≤ dist x y) :
    s^2/4 ≤ (𝔼 ω, (R.piece A x ω - R.piece A y ω)^2) := by
  have he (ω) : R.piece A x ω - R.piece A y ω =
      s * (A.val x ω - (R.amp y s / s) * A.val y ω) := by
    rw [piece, piece, R.amp_full x hs.le hr]
    field_simp
  simp only [he, mul_pow, ← mul_expect]
  have hsep := A.separate hs hd (div_nonneg (R.amp_nonneg y s) hs.le)
    ((div_le_one hs).mpr (R.amp_le y hs.le))
  linarith only [mul_le_mul_of_nonneg_left hsep (sq_nonneg s)]

private theorem amp_cost (hk : 2 ≤ k) (hs : 0 < s) (x y : X)
    (hd : dist x y ≤ s) (hr : 9*s < R.r x) :
    (R.amp x s - R.amp y s)^2 ≤
      2 * dist x y ^ 2 * (log (R.mass x (64*s)) - log (R.mass x s)) := by
  have hl : log (R.mass x s) ≤ log (R.mass x (64*s)) :=
    log_le_log (by linarith [R.mass_lower hk x hs.le]) (R.mass_mono x (by linarith))
  by_cases hh : R.r x ≤ 64*s
  · have hcard : (ball x s).card < k :=
      lt_of_not_ge (mt (R.count x _).mp (by linarith))
    have hg : 2 * R.mass x s ≤ R.mass x (64*s) := by
      simp only [mass, ite_eq_left hh, ite_eq_right (show ¬R.r x ≤ s by linarith)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard.le) (by norm_num)
    have hp : 0 < R.mass x s := by linarith [R.mass_lower hk x hs.le]
    have he := log_le_log (by positivity) hg
    rw [log_mul (by norm_num) hp.ne'] at he
    have ht : 1/2 ≤ log (R.mass x (64*s)) - log (R.mass x s) := by
      linarith only [he, log_two_gt_d9]
    have hb := pow_le_pow_left₀ (abs_nonneg _) (R.amp_change x y s) 2
    rw [sq_abs] at hb
    linarith only [hb, mul_le_mul_of_nonneg_left ht (sq_nonneg (dist x y))]
  · have hy : 17*s ≤ R.r y := by linarith [R.lip x y]
    rw [R.amp_full x hs.le (by linarith), R.amp_full y hs.le hy, sub_self,
      zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hl)

private theorem piece_change (A : FixedScale X I s) (hs : 0 < s) (x y : X)
    (hd : dist x y ≤ s) (ω : Signs I) :
    (R.piece A x ω - R.piece A y ω)^2 ≤
      (2 * dist x y ^ 2) * A.speed x ω ^ 2 +
      (2 * (R.amp x s - R.amp y s)^2) * A.val y ω ^ 2 := by
  have hb := mul_le_mul (R.amp_le x hs.le) (A.change x y hd ω)
    (abs_nonneg _) hs.le
  rw [← mul_assoc s, mul_div_cancel₀ _ hs.ne', ← abs_of_nonneg (R.amp_nonneg x s),
    ← abs_mul] at hb
  have ht := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs, mul_pow (dist x y)] at ht
  rw [show R.piece A x ω - R.piece A y ω =
      R.amp x s * (A.val x ω - A.val y ω) + (R.amp x s - R.amp y s) * A.val y ω by
    unfold piece; ring]
  refine (sq_add_le _ _).trans ?_
  rw [mul_pow (R.amp x s - R.amp y s)]
  linarith only [ht]

theorem piece_cost (hk : 2 ≤ k) (A : FixedScale X I s) (hs : 0 < s) (x y : X) :
    (𝔼 ω, (R.piece A x ω - R.piece A y ω)^2) ≤
      R.account x (dist x y) (64*s) - R.account x (dist x y) s := by
  have hd : 0 ≤ dist x y := dist_nonneg
  have hlog : 0 ≤ log (R.mass x (64*s)) - log (R.mass x s) :=
    sub_nonneg.mpr (log_le_log (by linarith [R.mass_lower hk x hs.le])
      (R.mass_mono x (by linarith)))
  have hmin : min (dist x y) (s/2)^2 ≤ min (dist x y) (64*s/2)^2 :=
    pow_le_pow_left₀ (by positivity) (min_le_min_left _ (by linarith)) _
  rcases le_total s (dist x y) with h|h
  · have h₁ := expect_le_expect (s := univ) fun ω _ => sq_sub_le (R.piece A x ω) (R.piece A y ω)
    rw [expect_add_distrib, ← mul_expect, ← mul_expect] at h₁
    have h₂ : s^2 ≤ min (dist x y) (64*s/2)^2 :=
      pow_le_pow_left₀ hs.le (le_min h (by linarith)) _
    rw [account, account, min_eq_right (show s/2 ≤ dist x y by linarith)]
    linarith only [h₁, h₂, R.piece_size A hs x, R.piece_size A hs y,
      mul_nonneg (sq_nonneg (dist x y)) hlog, sq_nonneg s]
  · by_cases hr : 9*s < R.r x
    · have h₁ := expect_le_expect (s := univ) fun ω _ => R.piece_change A hs x y h ω
      rw [expect_add_distrib, ← mul_expect, ← mul_expect] at h₁
      have h₂ := (A.cost x).trans (mul_le_mul_of_nonneg_left (R.mass_gain x hs hr) (by norm_num))
      unfold account
      linarith only [h₁, hmin, R.amp_cost hk hs x y h hr,
        mul_le_mul_of_nonneg_left h₂ (sq_nonneg (dist x y)),
        mul_le_mul_of_nonneg_left (A.size y) (sq_nonneg (R.amp x s - R.amp y s)),
        mul_nonneg (sq_nonneg (dist x y)) hlog]
    · have hyr := R.lip y x
      rw [dist_comm y] at hyr
      have hz := R.amp_zero x (show R.r x ≤ 16*s by linarith)
      have hz' := R.amp_zero y (show R.r y ≤ 16*s by linarith)
      simp only [piece, hz, hz', zero_mul, sub_self, zero_pow (by decide : 2 ≠ 0), Fintype.expect_const]
      exact sub_nonneg.mpr (R.account_mono hk x hd hs.le (by linarith))

end L1DR.Rank
