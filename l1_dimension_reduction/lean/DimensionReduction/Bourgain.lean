import DimensionReduction.Net
import DimensionReduction.Sampling
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Construction I, short distances. A distance-to-a-random-subset argument
on all finite metric spaces. Integrating separation over radii deals with
ties without perturbing the metric. -/

noncomputable section
open Real Finset MeasureTheory
namespace L1DR.CMM

variable {X : Type} [Fintype X] [DecidableEq X] [MetricSpace X] {k : ℕ}

def gap (ω : Signs X) (x : X) :=
  if h : (sample ω).Nonempty then (sample ω).inf' h (dist x) else 0

omit [DecidableEq X] in
theorem gap_le (ω : Signs X) (x y : X) : gap ω x ≤ dist x y + gap ω y := by
  unfold gap
  split
  · rename_i h
    obtain ⟨z,hz,he⟩ := exists_mem_eq_inf' h (dist y)
    rw [he]
    exact (inf'_le (dist x) hz).trans (dist_triangle _ _ _)
  · simp

omit [DecidableEq X] in
theorem gap_lip (ω : Signs X) (x y : X) : |gap ω x - gap ω y| ≤ dist x y := by
  rw [abs_sub_le_iff]
  constructor <;> linarith only [gap_le ω x y, gap_le ω y x, dist_comm x y]

def sep (a b : ℝ) := (Set.Ico (min a b) (max a b)).indicator (fun _ => (1:ℝ))

theorem sep_nonneg (a b t : ℝ) : 0 ≤ sep a b t :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem sep_comm (a b : ℝ) : sep a b = sep b a := by
  simp only [sep, min_comm a b, max_comm a b]

theorem sep_bounds (ω : Signs X) (x y : X) (t : ℝ) :
    miss (ball x t) ω - miss (ball x t ∪ ball y t) ω ≤ sep (gap ω x) (gap ω y) t := by
  have hn := sep_nonneg (gap ω x) (gap ω y) t
  unfold miss
  split
  · rename_i hx
    split
    · simpa using hn
    · rename_i h
      push Not at h
      obtain ⟨z,hz,ht⟩ := h
      have hy := (mem_union.mp hz).resolve_left (fun he => ht (hx _ he))
      have hs : z ∈ sample ω := by simp [sample, ht]
      have h' : (sample ω).Nonempty := ⟨z,hs⟩
      have h₁ : t < gap ω x := by
        rw [gap, dite_eq_left h', lt_inf'_iff]
        intro a ha
        have he := (mem_filter.mp ha).2
        exact lt_of_not_ge (fun hd => by simp [hx a (mem_ball.mpr hd)] at he)
      have h₂ : gap ω y ≤ t := by
        rw [gap, dite_eq_left h']
        exact (inf'_le (dist y) hs).trans (mem_ball.mp hy)
      have hm : t ∈ Set.Ico (min (gap ω x) (gap ω y)) (max (gap ω x) (gap ω y)) :=
        ⟨min_le_of_right_le h₂, lt_max_of_lt_left h₁⟩
      rw [sep, Set.indicator_of_mem hm, sub_zero]
  · split <;> linarith

theorem sep_lower (hk : 2 ≤ k) (x y : X) {t : ℝ} (ht : 0 ≤ t)
    (hsm : (ball x t).card ≤ (ball y t).card) (hc : (ball x t).card ≤ k)
    (hd : Disjoint (ball x t) (ball y t)) :
    1/10 ≤ ∑ j : Fin (levels k), ∑ ω, prob j ω * sep (gap ω x) (gap ω y) t := by
  obtain ⟨j,hj⟩ := miss_hit hk (ball_nonempty x ht) hsm hc hd
  refine (hj.trans (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (sep_bounds ω x y t)
    (prob_nonneg j ω))).trans ?_
  exact single_le_sum (f := fun i : Fin (levels k) =>
    ∑ ω, prob i ω * sep (gap ω x) (gap ω y) t)
    (fun _ _ => sum_nonneg fun _ _ => mul_nonneg (prob_nonneg _ _) (sep_nonneg _ _ _))
    (mem_univ j)

abbrev Trials (k : ℕ) (X : Type) := Fin (levels k) × Signs X

def mass (i : Trials k X) := prob i.1 i.2

omit [DecidableEq X] [MetricSpace X] in
theorem mass_nonneg (i : Trials k X) : 0 ≤ mass i := prob_nonneg _ _

theorem mass_sum (k : ℕ) (X : Type) [Fintype X] [DecidableEq X] :
    ∑ i : Trials k X, mass i = levels k := by
  rw [Fintype.sum_prod_type]
  simp [mass, prob_sum]

theorem sep_pointwise (R : Rank X k) (hk : 2 ≤ k) (x y : X) (t : ℝ) :
    (Set.Ico 0 (trunc R.r x y / 2)).indicator (fun _ => (1:ℝ)/10) t ≤
      ∑ i : Trials k X, mass i * sep (gap i.2 x) (gap i.2 y) t := by
  by_cases ht : t ∈ Set.Ico 0 (trunc R.r x y / 2)
  · rw [Set.indicator_of_mem ht, Fintype.sum_prod_type]
    have h₁ := ht.2
    rw [trunc, lt_div_iff₀ (by norm_num), lt_min_iff] at h₁
    have hd : Disjoint (ball x t) (ball y t) := by
      rw [disjoint_left]
      intro z hx hy
      linarith only [mem_ball.mp hx, mem_ball.mp hy, h₁.1, dist_triangle_right x y z]
    have h₀ : ¬(k ≤ (ball x t).card ∧ k ≤ (ball y t).card) := by
      rw [R.count, R.count]
      exact fun h => by linarith only [h.1, h.2, h₁.2]
    rcases le_total (ball x t).card (ball y t).card with h|h
    · exact sep_lower hk x y ht.1 h (by omega) hd
    · simp_rw [sep_comm (gap _ x)]
      exact sep_lower hk y x ht.1 h (by omega) hd.symm
  · rw [Set.indicator_of_notMem ht]
    exact sum_nonneg fun i _ => mul_nonneg (mass_nonneg _) (sep_nonneg _ _ _)

private theorem indicator_int (a b c : ℝ) :
    Integrable ((Set.Ico a b).indicator (fun _ => c)) volume := by
  rw [integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const measure_Ico_lt_top.ne

theorem integral_sep (a b : ℝ) : ∫ t, sep a b t = |a-b| := by
  rw [sep, integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico_of_le min_le_max,
    smul_eq_mul, mul_one, max_sub_min_eq_abs, abs_sub_comm]

/-- The sum of the mean separations over all densities. -/
theorem gap_lower (R : Rank X k) (hk : 2 ≤ k) (x y : X) :
    trunc R.r x y / 20 ≤ ∑ i : Trials k X, mass i * |gap i.2 x - gap i.2 y| := by
  have h₀ : 0 ≤ trunc R.r x y :=
    le_min dist_nonneg (add_nonneg (R.pos x).le (R.pos y).le)
  have hi (i : Trials k X) : Integrable
      (fun t => mass i * sep (gap i.2 x) (gap i.2 y) t) volume :=
    (indicator_int _ _ _).const_mul _
  have h := integral_mono (indicator_int 0 (trunc R.r x y / 2) (1/10))
    (integrable_finsetSum univ (fun i _ => hi i)) (sep_pointwise R hk x y)
  rw [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico, sub_zero,
    max_eq_left (by positivity), smul_eq_mul,
    integral_finsetSum _ (fun i _ => hi i)] at h
  simp_rw [integral_const_mul, integral_sep] at h
  linarith only [h]

/-- The short-distance input (2.6) in §2.3. We prove the rescaled conclusion
of [CMM10, Lemma 2.9] for p = 2, allowing ties. -/
theorem short (R : Rank X k) (hk : 2 ≤ k) :
    ∃ h : X → Trials k X → ℝ, LocalMap R.r h (20 * levels k) := by
  let h (x : X) (i : Trials k X) := 20 * √(levels k) * (√(mass i) * gap i.2 x)
  refine ⟨h, fun x y => ?_⟩
  let a (i : Trials k X) := |gap i.2 x - gap i.2 y|
  have hl := gap_lower R hk x y
  have hn : 0 ≤ trunc R.r x y :=
    le_min dist_nonneg (add_nonneg (R.pos x).le (R.pos y).le)
  have he : sqDist (h x) (h y) =
      20^2 * (levels k : ℝ) * ∑ i : Trials k X, mass i * a i ^ 2 := by
    simp only [sqDist, h, a, ← mul_sub, mul_pow, sq_sqrt (Nat.cast_nonneg _),
      sq_sqrt (mass_nonneg _), sq_abs, mul_sum]
  rw [he]
  constructor
  · have hc := sum_mul_sq_le_sq_mul_sq univ (fun i : Trials k X => √(mass i))
      (fun i => √(mass i) * a i)
    simp only [← mul_assoc, ← sq, mul_pow, sq_sqrt (mass_nonneg _), mass_sum] at hc
    have hh : trunc R.r x y ≤ 20 * ∑ i : Trials k X, mass i * a i := by
      unfold a
      linarith only [hl]
    refine (pow_le_pow_left₀ hn hh 2).trans ?_
    rw [mul_pow, mul_assoc (20^2) (levels k : ℝ)]
    exact mul_le_mul_of_nonneg_left hc (by norm_num)
  · have ht : ∑ i : Trials k X, mass i * a i ^ 2 ≤ levels k * dist x y ^ 2 := by
      calc
        _ ≤ ∑ i : Trials k X, mass i * dist x y ^ 2 := sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (gap_lip i.2 x y) 2)
              (mass_nonneg i)
        _ = _ := by rw [← sum_mul, mass_sum]
    exact (mul_le_mul_of_nonneg_left ht (by positivity :
      (0:ℝ) ≤ 20^2 * (levels k : ℝ))).trans_eq (by ring)

end L1DR.CMM
