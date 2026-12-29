import DimensionReduction.MaxAverage
import DimensionReduction.Net
import DimensionReduction.Oscillation
import DimensionReduction.Sphere

/-! A projection at one scale. Center the average of the projected maxima.
Taking a maximum suppresses changes of the representative map. The cube
variance bound shows that centering removes almost all the resulting error. -/

noncomputable section
open scoped BigOperators
open Fintype (balance balance_apply)
open Finset Real
namespace L1DR
open Signs MaxAverage

def scaleFactor : ℝ := 4194304

theorem scaleFactor_pos : 0 < scaleFactor := by norm_num [scaleFactor]

variable {X I : Type} [MetricSpace X] [Fintype X] [Fintype I] [DecidableEq I]

def growth (x : X) (s : ℝ) : ℝ :=
  log ((ball x (9*s)).card / ((ball x s).card : ℝ))

/-- A single scale after compressing nearby points and smoothing the sign projections. -/
structure FixedScale (X I : Type) [MetricSpace X] [Fintype X] [Fintype I] [DecidableEq I]
    (s : ℝ) where
  S : SphereMap X I (scaleFactor*s)
  val : X → Signs I → ℝ
  speed : X → Signs I → ℝ
  error : ∀ x, (𝔼 ω, (val x ω - proj (S.v x) ω)^2) ≤ 1/100000
  change : ∀ x y, dist x y ≤ s → ∀ ω,
    |val x ω - val y ω| ≤ (dist x y / s) * speed x ω
  cost : ∀ x, (𝔼 ω, speed x ω ^ 2) ≤ 384 * growth x s

namespace FixedScale
variable {s : ℝ}

private theorem window_error (hs : 0 < s) (S : SphereMap X I (scaleFactor*s))
    {q : X → X} (hq : ∀ z, dist z (q z) ≤ 5*s)
    {m : ℕ} (hm : 0 < m) (x : X) (i : Fin m) :
    (𝔼 ω, (balance (fun η => window hs m (fun z => proj (S.v (q z)) η) x i) ω -
      proj (S.v x) ω)^2) ≤ 1/100000 := by
  let W := fun η => window hs m (fun z => proj (S.v (q z)) η) x i
  let v := fun z j => S.v (q z) j - S.v x j
  let U := ball x (rad s m i)
  have hu : U.Nonempty := ball_nonempty _ (rad_nonneg hs.le _ _)
  have hv (z) (hz : z ∈ U) : ∑ j, v z j ^ 2 ≤ 1/200000 := by
    have h1 : dist x z ≤ s := (mem_ball.mp hz).trans (rad_le hs hm i.isLt.le)
    have h2 : dist (q z) x ≤ 6*s := by
      rw [dist_comm]
      linarith only [h1, hq z, dist_triangle x z (q z)]
    refine (S.close (q z) x).trans ?_
    have h : dist (q z) x / (scaleFactor*s) ≤ 1/400000 := by
      rw [div_le_iff₀ (mul_pos scaleFactor_pos hs)]
      unfold scaleFactor
      linarith
    linarith
  have he : W - proj (S.v x) = fun ω => U.sup' hu (fun z => proj (v z) ω) := by
    ext ω
    rw [Pi.sub_apply]
    unfold W window v
    simp only [proj_sub]
    simp only [sub_eq_add_neg, sup'_add, U]
  have hvar := variance_max hu v hv
  rw [← he, Fintype.balance_sub] at hvar
  have hcen : balance (proj (S.v x)) = proj (S.v x) := by ext; simp [balance_apply, avg_proj]
  rw [hcen] at hvar
  exact hvar.trans (by norm_num)

private theorem smooth_error (hs : 0 < s) (S : SphereMap X I (scaleFactor*s))
    {q : X → X} (hq : ∀ z, dist z (q z) ≤ 5*s)
    {m : ℕ} (hm : 0 < m) (x : X) :
    (𝔼 ω, (balance (fun η => smooth hs m (fun z => proj (S.v (q z)) η) x) ω -
      proj (S.v x) ω)^2) ≤ 1/100000 := by
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let W := fun (i : Fin m) η => window hs m (fun z => proj (S.v (q z)) η) x i
  let E := fun i ω => balance (W i) ω - proj (S.v x) ω
  have h (ω : Signs I) :
      balance (fun η => smooth hs m (fun z => proj (S.v (q z)) η) x) ω - proj (S.v x) ω =
        (𝔼 i, E i ω) := by
    change (𝔼 i, W i ω) - (𝔼 η, (𝔼 i, W i η)) - _ = _
    simp only [E, balance_apply, expect_sub_distrib, Fintype.expect_const]
    rw [expect_comm univ univ W]
  simp_rw [h]
  refine (expect_le_expect (s := univ) fun ω _ => sq_avg_le (fun i => E i ω)).trans ?_
  rw [expect_comm univ univ (fun ω i => E i ω ^ 2)]
  exact expect_le univ_nonempty fun i _ => window_error hs S hq hm x i

private theorem smooth_change (hs : 0 < s) (S : SphereMap X I (scaleFactor*s))
    (q : X → X) {m : ℕ} (hm : 0 < m) (hf : Fine X s m)
    [DecidableEq X] (x y : X) (hd : dist x y ≤ s) (ω : Signs I) :
    let W := fun z η => smooth hs m (fun a => proj (S.v (q a)) η) z
    let O := osc ((ball_nonempty x (show 0 ≤ 3*s by positivity)).image q) S.v
    |balance (W x) ω - balance (W y) ω| ≤ dist x y / s * (2 * (O ω + univ.expect O)) := by
  intro W O
  have he (η : Signs I) : |W x η - W y η| ≤ (2 * dist x y / s) * O η := by
    unfold O osc
    rw [← sub_neg_eq_add]
    refine local_bound hs hm hf _ hd fun z hz => ?_
    have hz' := mem_image_of_mem q (mem_ball.mpr hz)
    exact ⟨neg_le.mp (neg_proj_le hz' S.v η), proj_le hz' S.v η⟩
  have hav := (abs_expect_le univ (fun η => W x η - W y η)).trans
    (expect_le_expect (s := univ) fun η _ => he η)
  rw [← mul_expect] at hav
  rw [← Pi.sub_apply, ← Fintype.balance_sub]
  exact (abs_sub _ _).trans ((add_le_add (he ω) hav).trans_eq (by ring))

/-- At a given scale the number of visible representatives is bounded by
the local growth ratio, so its logarithm controls the squared variation. -/
theorem of_sphere (hs : 0 < s) (S : SphereMap X I (scaleFactor*s)) :
    Nonempty (FixedScale X I s) := by
  classical
  obtain ⟨q,hq,hc⟩ := compress (X := X) hs
  obtain ⟨m,hm,hf⟩ := fine_exists X s
  let W := fun x η => smooth hs m (fun z => proj (S.v (q z)) η) x
  let U x := (ball x (3*s)).image q
  have hu (x : X) : (U x).Nonempty := (ball_nonempty x (by positivity)).image q
  let O := fun x => osc (hu x) S.v
  refine ⟨⟨S, fun x => balance (W x), fun x ω => 2 * (O x ω + univ.expect (O x)),
    smooth_error hs S hq hm, fun x y hd ω => smooth_change hs S q hm hf x y hd ω, ?_⟩⟩
  intro x
  have hb : (0:ℝ) < (ball x s).card := by exact_mod_cast card_pos.mpr (ball_nonempty x hs.le)
  have hg : log (U x).card ≤ growth x s :=
    log_le_log (by exact_mod_cast card_pos.mpr (hu x))
      ((le_div_iff₀ hb).mpr (by exact_mod_cast hc x))
  have h1 : (𝔼 ω, O x ω ^ 2) ≤ 24 * growth x s :=
    (osc_second (hu x) S.v (fun z _ => (S.unit z).le)).trans
      (mul_le_mul_of_nonneg_left hg (by norm_num))
  have h2 := expect_le_expect (s := univ) fun ω _ => sq_add_le (O x ω) (univ.expect (O x))
  rw [expect_add_distrib, ← mul_expect, Fintype.expect_const] at h2
  simp only [mul_pow, ← mul_expect]
  linarith only [h1, h2, sq_avg_le (O x)]

variable (A : FixedScale X I s)

theorem size (x : X) : (𝔼 ω, A.val x ω ^ 2) ≤ 3 := by
  have h := expect_le_expect (s := univ) fun ω _ => sq_add_le (A.val x ω - proj (A.S.v x) ω) (proj (A.S.v x) ω)
  simp only [sub_add_cancel, expect_add_distrib, ← mul_expect, avg_proj_sq, A.S.unit] at h
  linarith only [h, A.error x]

theorem separate (hs : 0 < s) {x y : X} (hd : scaleFactor*s ≤ dist x y)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    1/4 ≤ (𝔼 ω, (A.val x ω - a * A.val y ω)^2) := by
  let E := fun x ω => A.val x ω - proj (A.S.v x) ω
  have he (ω : Signs I) :
      proj (fun i => A.S.v x i - a * A.S.v y i) ω ^ 2 ≤
      2 * (A.val x ω - a * A.val y ω)^2 + (4 * E x ω ^ 2 + 4 * E y ω ^ 2) := by
    rw [proj_sub, proj_scale]
    have h := sq_sub_le (A.val x ω - a * A.val y ω) (E x ω - a * E y ω)
    have ht := sq_sub_le (E x ω) (a * E y ω)
    rw [mul_pow] at ht
    have hb := mul_le_mul_of_nonneg_right (pow_le_one₀ ha ha' (n := 2)) (sq_nonneg (E y ω))
    rw [show A.val x ω - a * A.val y ω - (E x ω - a * E y ω) =
      proj (A.S.v x) ω - a * proj (A.S.v y) ω by unfold E; ring] at h
    linarith only [h, ht, hb]
  have h := expect_le_expect (s := univ) fun η _ => he η
  simp only [avg_proj_sq, expect_add_distrib, ← mul_expect, E] at h
  linarith only [h, A.error x, A.error y, A.S.far (mul_pos scaleFactor_pos hs) hd ha]

end FixedScale
end L1DR
