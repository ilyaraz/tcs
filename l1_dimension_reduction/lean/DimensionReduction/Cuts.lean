import DimensionReduction.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Threshold cuts in real L¹. The signed identity also reconstructs the
original labels after the stopped walk has smoothed their threshold bits. -/

noncomputable section
open Finset MeasureTheory
namespace L1DR

namespace Threshold
variable {X : Type} [Fintype X] [DecidableEq X]

def bit (x : X) (s : Finset X) : ℝ := if x ∈ s then 1 else 0

omit [Fintype X] in
theorem binary (x : X) (s : Finset X) : bit x s = 0 ∨ bit x s = 1 := by
  unfold bit
  split <;> simp

/-- All thresholds inducing this particular cut. Constant cuts have no weight. -/
def interval (f : X → ℝ) (s : Finset X) : Set ℝ :=
  if h : s.Nonempty ∧ sᶜ.Nonempty then Set.Ico (sᶜ.sup' h.2 f) (s.inf' h.1 f) else ∅

def width (f : X → ℝ) (s : Finset X) : ℝ := volume.real (interval f s)

theorem width_nonneg (f : X → ℝ) (s : Finset X) : 0 ≤ width f s := measureReal_nonneg

theorem measurable_interval (f : X → ℝ) (s : Finset X) : MeasurableSet (interval f s) := by
  unfold interval
  split
  · exact measurableSet_Ico
  · exact MeasurableSet.empty

private def side (f : X → ℝ) (t : ℝ) := univ.filter (fun x => t < f x)

private theorem mem_interval (f : X → ℝ) (s : Finset X) (t : ℝ) :
    t ∈ interval f s ↔ s.Nonempty ∧ sᶜ.Nonempty ∧ s = side f t := by
  unfold interval
  split
  · rename_i h
    simp only [Set.mem_Ico, sup'_le_iff, lt_inf'_iff, mem_compl]
    refine ⟨fun ⟨ha,hb⟩ => ⟨h.1,h.2,?_⟩, ?_⟩
    · ext x
      simp only [side, mem_filter, mem_univ, true_and]
      exact ⟨hb x, fun ht => by_contra fun hx => (ha x hx).not_gt ht⟩
    · rintro ⟨_,_,rfl⟩
      simp [side]
  · rename_i h
    simp only [Set.notMem_empty, false_iff]
    exact fun he => h ⟨he.1,he.2.1⟩

private def up (x y : X) (s : Finset X) : ℝ := bit x s * (1 - bit y s)

private theorem pointwise (f : X → ℝ) (x y : X) (t : ℝ) :
    (Set.Ico (f y) (f x)).indicator (fun _ => (1:ℝ)) t =
      ∑ s : Finset X, (interval f s).indicator (fun _ => up x y s) t := by
  rw [sum_eq_single (side f t)]
  · by_cases he : t ∈ Set.Ico (f y) (f x)
    · have hx : x ∈ side f t := by simpa [side] using he.2
      have hy : y ∉ side f t := by simpa [side] using he.1
      have hm : t ∈ interval f (side f t) :=
        (mem_interval _ _ _).mpr ⟨⟨x,hx⟩,⟨y,mem_compl.mpr hy⟩,rfl⟩
      simp [Set.indicator_of_mem he, Set.indicator_of_mem hm, up, bit, hx, hy]
    · rw [Set.indicator_of_notMem he]
      have hz : up x y (side f t) = 0 := by
        simp only [Set.mem_Ico, not_and] at he
        by_cases hx : t < f x
        · have hy : t < f y := lt_of_not_ge (fun h => he h hx)
          simp [up, bit, side, hx, hy]
        · simp [up, bit, side, hx]
      simp [hz]
  · intro s _ hs
    exact Set.indicator_of_notMem (fun h => hs ((mem_interval f s t).mp h).2.2) _
  · simp

private theorem pos_eq (f : X → ℝ) (x y : X) :
    (f x - f y)⁺ = ∑ s, width f s * up x y s := by
  have hint (s : Finset X) :
      Integrable ((interval f s).indicator (fun _ => up x y s)) volume := by
    rw [integrable_indicator_iff (measurable_interval f s)]
    refine integrableOn_const ?_
    unfold interval
    split
    · exact measure_Ico_lt_top.ne
    · simp
  calc
    _ = ∫ t : ℝ, (Set.Ico (f y) (f x)).indicator (fun _ => (1:ℝ)) t := by
      rw [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico, smul_eq_mul, mul_one]
      rfl
    _ = ∫ t : ℝ, ∑ s : Finset X, (interval f s).indicator (fun _ => up x y s) t :=
      integral_congr_ae (Filter.Eventually.of_forall (pointwise f x y))
    _ = _ := by
      rw [integral_finsetSum _ (fun s _ => hint s)]
      exact sum_congr rfl fun s _ => by
        rw [integral_indicator_const _ (measurable_interval _ _), smul_eq_mul, width]

theorem diff_eq (f : X → ℝ) (x y : X) :
    f x - f y = ∑ s, width f s * (bit x s - bit y s) := by
  rw [← posPart_sub_negPart (f x - f y), ← posPart_neg, neg_sub, pos_eq, pos_eq, ← sum_sub_distrib]
  exact sum_congr rfl fun s _ => by unfold up; ring

theorem abs_eq (f : X → ℝ) (x y : X) :
    |f x - f y| = ∑ s, width f s * |bit x s - bit y s| := by
  rw [← posPart_add_negPart, ← posPart_neg, neg_sub, pos_eq, pos_eq, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  unfold up
  rcases binary x s with hx|hx <;> rcases binary y s with hy|hy <;> simp [hx, hy]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

omit [Fintype X] in
private theorem extrema_integrable (f : X → Ω → ℝ) (hf : ∀ x, Integrable (f x) μ)
    {s : Finset X} (hs : s.Nonempty) :
    Integrable (fun ω => s.sup' hs (fun x => f x ω)) μ ∧
    Integrable (fun ω => s.inf' hs (fun x => f x ω)) μ := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert x s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl|ht
    · simpa using hf x
    · simp only [sup'_insert ht, inf'_insert ht]
      exact ⟨(hf x).sup (ih ht).1, (hf x).inf (ih ht).2⟩

theorem width_integrable (f : X → Ω → ℝ) (hf : ∀ x, Integrable (f x) μ)
    (s : Finset X) : Integrable (fun ω => width (fun x => f x ω) s) μ := by
  by_cases h : s.Nonempty ∧ sᶜ.Nonempty
  · simp only [width, interval, dite_eq_left h, Real.volume_real_Ico]
    exact ((extrema_integrable f hf h.1).2.sub (extrema_integrable f hf h.2).1).sup
      (integrable_zero _ _ _)
  · simp [width, interval, h]

end Threshold

open Threshold

/-- Cut representation (2.3) for an isometric copy in a real L¹ space. The measure
need not be finite or σ-finite. -/
def cutsOfL1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Type} [MetricSpace X] [Fintype X] [DecidableEq X]
    (f : X → Lp ℝ 1 μ) (hf : Isometry f) : Cuts X (Finset X) where
  w s := ∫ ω, width (fun x => f x ω) s ∂μ
  nonneg s := integral_nonneg fun _ => width_nonneg _ _
  bit := bit
  binary := binary
  dist_eq x y := by
    rw [← hf.dist_eq, MeasureTheory.L1.dist_eq_integral_dist]
    simp_rw [Real.dist_eq]
    rw [integral_congr_ae (Filter.Eventually.of_forall
      (fun ω => Threshold.abs_eq (fun z => f z ω) x y))]
    have hint := width_integrable (μ := μ) (fun z ω => f z ω)
      (fun z => memLp_one_iff_integrable.mp (Lp.memLp (f z)))
    rw [integral_finsetSum _ (fun s _ => (hint s).mul_const |bit x s - bit y s|)]
    exact sum_congr rfl fun _ _ => integral_mul_const _ _

end L1DR
