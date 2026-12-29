import DimensionReduction.Constraints
import DimensionReduction.Combine

/-! Smoothing without increasing the target dimension. -/

noncomputable section
namespace L1DR
variable {X I J : Type} [MetricSpace X] [Fintype X] [Fintype I] [Fintype J]
    {r : X → ℝ} {K L : ℝ}

omit [Fintype X] in
theorem Radii.other (hr : Radii r) {x y : X} (h : ¬Short r x y) :
    r x + r y ≤ 21 * dist x y := by
  unfold Short at h
  have hx := hr.lip x y
  have hy := hr.lip y x
  rw [dist_comm y] at hy
  rcases le_total (r x) (r y) with he|he
  · rw [min_eq_left he] at h
    linarith
  · rw [min_eq_right he] at h
    linarith

/-- Lemma 2.3. The displacement in (2.10) is independent of L. -/
theorem Target.smoothing
    (hr : Radii r) (hK : 0 < K) {g : X → L1 J}
    (hg : ∀ i j, dist (g i) (g j) ≤ K * (dist i j + (r i + r j)))
    {h : X → I → ℝ} (hL : 1 ≤ L) (hh : LocalMap r h L) :
    ∃ u : X → L1 J, (∀ i, dist (u i) (g i) ≤ 5000 * K * r i) ∧
      ∀ i j, dist (u i) (u j) ≤ 110000 * K * L * dist i j := by
  obtain ⟨u, he, he'⟩ := Constraints.simultaneous hr hK hg hh
  have hL' : 0 < L := by linarith
  have hu (i) : dist (u i) (g i) ≤ 5000 * K * r i := by
    have hp := hr.pos i
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact he i
  refine ⟨u, hu, fun i j => ?_⟩
  have hd : 0 ≤ dist i j := dist_nonneg
  by_cases h : Short r i j
  · have hb : dist (u i) (u j) ≤ 5000 * K * L * dist i j := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, mul_pow]
      exact he' i j h
    linarith only [hb,dist_nonneg (x:=u i) (y:=u j)]
  · have ht := dist_triangle4_right (u i) (u j) (g i) (g j)
    have hn := mul_le_mul_of_nonneg_left (hr.other h) hK.le
    have hb := mul_le_mul_of_nonneg_left hL (mul_nonneg hK.le hd)
    linarith only [ht,hn,hb,hu i,hu j,hg i j, mul_nonneg hK.le hd]

open Projection
variable {T : ℝ}

/-- The last step of §2.4 for arbitrary net distortion T. Smooth the labels
in their original coordinates, then apply Lemma 2.1. -/
theorem extend_net (hn : 2 ≤ Fintype.card X) (hr : Radii r) (hL : 1 ≤ L)
    {h : X → I → ℝ} (hh : LocalMap r h L) {S : Finset X}
    (rep : X → S) (hrep : ∀ x, dist x (rep x : X) ≤ 2 * r x)
    (hT : 1 ≤ T) (f : S → Target.L1 J)
    (hf : ∀ i j, dist i j ≤ dist (f i) (f j) ∧ dist (f i) (f j) ≤ T * dist i j) :
    ∃ F : X → Fin (Fintype.card J + rows (Fintype.card X)) → ℝ,
      EmbedsWith F (250006 * T * L) := by
  let g := fun x => f (rep x)
  have hg (x y) : dist (g x) (g y) ≤ 2*T * (dist x y + (r x + r y)) := by
    refine (net_metric rep hrep f hf hT x y).2.trans ?_
    linarith only [mul_nonneg (show 0 ≤ T by linarith) (dist_nonneg (x:=x) (y:=y))]
  obtain ⟨u,he,hu⟩ := Target.smoothing (K := 2*T) (g := g) hr (by linarith) hg hL hh
  have ha : 1 ≤ 2 + 10000*T := by linarith
  have hl (x y) : dist x y - (2+10000*T)*(r x+r y) ≤ dist (u x) (u y) := by
    have h₁ : dist x y - 2*(r x+r y) ≤ dist (g x) (g y) :=
      (net_metric rep hrep f hf hT x y).1
    linarith only [h₁,he x,he y,dist_triangle4_left (u x) (u y) (g x) (g y)]
  obtain ⟨F,hF⟩ := combine hn r u h ha (by linarith : 0 ≤ L) (fun x y => ⟨hl x y,hu x y⟩) hh
  exact ⟨F,hF.weaken (by linarith only [mul_le_mul_of_nonneg_right hT (by linarith : 0 ≤ L)])⟩

end L1DR
