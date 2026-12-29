import DimensionReduction.Projection

/-! Combining a net map and a local Hilbert map. -/

noncomputable section
open Real
namespace L1DR
open Projection

variable {X I J : Type} [MetricSpace X] [Fintype X] [Fintype I] [Fintype J]

omit [Fintype X] in
theorem EmbedsWith.weaken {F : X → J → ℝ} {D D' : ℝ} (h : EmbedsWith F D)
    (hD : D ≤ D') : EmbedsWith F D' :=
  fun x y => ⟨(h x y).1, (h x y).2.trans (mul_le_mul_of_nonneg_right hD dist_nonneg)⟩

omit [Fintype X] in
theorem EmbedsWith.pad_to {F : X → J → ℝ} {D : ℝ} (h : EmbedsWith F D)
    {m : ℕ} (hm : Fintype.card J ≤ m) :
    ∃ F' : X → Fin m → ℝ, EmbedsWith F' D := by
  obtain ⟨P,hP⟩ := pad hm
  exact ⟨fun x => P (F x), fun x y => by rw [hP]; exact h x y⟩

/-- Lemma 2.1. Add the projected map from (2.6) to the map from (2.7)
in separate coordinates, following Charikar, Makarychev and Makarychev [CMM10, §2.5]. -/
theorem combine (hn : 2 ≤ Fintype.card X) (r : X → ℝ)
    (u : X → Target.L1 J) (h : X → I → ℝ) {A B L : ℝ} (hA : 1 ≤ A) (hL : 0 ≤ L)
    (hu : ∀ x y, dist x y - A*(r x + r y) ≤ dist (u x) (u y) ∧
      dist (u x) (u y) ≤ B * dist x y) (hh : LocalMap r h L) :
    ∃ F : X → Fin (Fintype.card J + rows (Fintype.card X)) → ℝ,
      EmbedsWith F (B + 3*A*L) := by
  classical
  obtain ⟨P,hP⟩ := hilbert_to_l1 hn h
  let F (x : X) := Sum.elim (u x).ofLp (fun i => A * P (h x) i)
  suffices H : EmbedsWith F (B + 3*A*L) from H.pad_to (by simp)
  intro x y
  have hA' : 0 ≤ A := by linarith
  have hd : 0 ≤ dist x y := dist_nonneg
  have hl : trunc r x y ≤ taxi (P (h x)) (P (h y)) :=
    (le_of_sq_le_sq ((hh x y).1.trans_eq (sq_sqrt (sqDist_nonneg _ _)).symm)
      (sqrt_nonneg _)).trans (hP x y).1
  have hh' : √(sqDist (h x) (h y)) ≤ L * dist x y :=
    sqrt_le_iff.mpr ⟨mul_nonneg hL hd, by rw [mul_pow]; exact (hh x y).2⟩
  have hh'' := (hP x y).2.trans (mul_le_mul_of_nonneg_left hh' (by norm_num))
  have huv := hu x y
  rw [Target.dist_l1] at huv
  unfold F
  rw [taxi_pair, taxi_scale _ _ hA']
  constructor
  · have hx := mul_le_mul_of_nonneg_left hl hA'
    rcases le_total (dist x y) (r x+r y) with he|he
    · rw [trunc, min_eq_left he] at hx
      linarith only [hx, taxi_nonneg (u x).ofLp (u y).ofLp, mul_le_mul_of_nonneg_right hA hd]
    · rw [trunc, min_eq_right he] at hx
      linarith only [hx, huv.1]
  · linarith only [huv.2, mul_le_mul_of_nonneg_left hh'' hA']

variable {r : X → ℝ} {T : ℝ}

omit [Fintype X] in
/-- The representative estimate (2.5) for general net distortion T. -/
theorem net_metric {V : Type*} [MetricSpace V] {S : Finset X} (rep : X → S)
    (hrep : ∀ x, dist x (rep x : X) ≤ 2 * r x)
    (f : S → V) (hf : ∀ i j, dist i j ≤ dist (f i) (f j) ∧ dist (f i) (f j) ≤ T * dist i j)
    (hT : 1 ≤ T) (x y : X) :
    dist x y - 2 * (r x + r y) ≤ dist (f (rep x)) (f (rep y)) ∧
      dist (f (rep x)) (f (rep y)) ≤ T * (dist x y + 2*(r x + r y)) := by
  have h₁ : dist (rep x : X) (rep y : X) ≤ dist x y + 2*(r x + r y) := by
    linarith only [dist_triangle4_left x y (rep x : X) (rep y : X), hrep x, hrep y]
  have h₂ : dist x y - 2 * (r x+r y) ≤ dist (rep x : X) (rep y : X) := by
    linarith only [dist_triangle4_right x y (rep x : X) (rep y : X), hrep x, hrep y]
  obtain ⟨hlo,hhi⟩ := hf (rep x) (rep y)
  refine ⟨h₂.trans hlo, hhi.trans ?_⟩
  exact mul_le_mul_of_nonneg_left h₁ (by linarith)

end L1DR
