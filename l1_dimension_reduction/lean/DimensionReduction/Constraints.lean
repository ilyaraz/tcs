import DimensionReduction.Feasibility
import DimensionReduction.Weighted

/-! The simultaneous vertex and short-edge inequalities. Vertex residuals
give compact sublevel sets even when there are no edges. -/

noncomputable section
open Finset
open scoped Classical
namespace L1DR

namespace Target
variable {X : Type} [MetricSpace X] [Fintype X]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def blend (t : ℝ) (a b : V) := (1-t) • a + t • b

theorem blend_self (t : ℝ) (a : V) : blend t a a = a := by
  rw [blend, ← add_smul, sub_add_cancel, one_smul]

theorem blend_convex {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (a b c d : V) :
    dist (blend t a b) (blend t c d)^2 ≤
      dist a c ^ 2 + t * (dist b d ^ 2 - dist a c ^ 2) := by
  have he : dist (blend t a b) (blend t c d) ≤ (1-t)*dist a c + t*dist b d := by
    simp only [blend, dist_eq_norm]
    rw [add_sub_add_comm, ← smul_sub, ← smul_sub]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht, Real.norm_of_nonneg (sub_nonneg.mpr ht')]
  refine (pow_le_pow_left₀ dist_nonneg he 2).trans ?_
  linarith only [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (sq_nonneg (dist a c - dist b d))]

namespace Constraints

abbrev Index (X : Type) := X ⊕ (X × X)

def limit (r : X → ℝ) (B L : ℝ) : Index X → ℝ
  | .inl i => B^2 * r i^2
  | .inr (i,j) => B^2 * L^2 * dist i j^2

def residual (r : X → ℝ) (g : X → V) (B L : ℝ) (u : X → V) : Index X → ℝ
  | .inl i => dist (u i) (g i)^2 - limit r B L (.inl i)
  | .inr (i,j) =>
    if Short r i j then dist (u i) (u j)^2 - limit r B L (.inr (i,j)) else 0

variable (r : X → ℝ) (g : X → V) (B L : ℝ)

omit [Fintype X] in
theorem limit_nonneg (p : Index X) : 0 ≤ limit r B L p := by
  rcases p with i|⟨i,j⟩ <;> simp only [limit] <;> positivity

omit [Fintype X] [NormedSpace ℝ V] in
theorem lower (u : X → V) (p : Index X) :
    -limit r B L p ≤ residual r g B L u p := by
  rcases p with i|⟨i,j⟩
  · simp only [residual]; linarith only [sq_nonneg (dist (u i) (g i))]
  · rw [residual]
    split
    · linarith only [sq_nonneg (dist (u i) (u j))]
    · exact neg_nonpos.mpr (limit_nonneg _ _ _ _)

omit [Fintype X] [NormedSpace ℝ V] in
private theorem continuous_entry (p : Index X) : Continuous (fun u => residual r g B L u p) := by
  rcases p with i|⟨i,j⟩
  · simp only [residual]; fun_prop
  · by_cases hs : Short r i j <;> simp only [residual, hs, ↓reduceIte] <;> fun_prop

theorem minimizer [FiniteDimensional ℝ V] :
    ∃ u, ∀ w, loss (residual r g B L) u ≤ loss (residual r g B L) w := by
  let f := residual r g B L
  let radius := fun i => 2 + loss f g + limit r B L (.inl i)
  let Bprod := Set.univ.pi (fun i => Metric.closedBall (g i) (radius i))
  let _ := FiniteDimensional.proper ℝ V
  have hc : IsCompact Bprod := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have sublevel (w) (hw : loss f w ≤ loss f g) : w ∈ Bprod := by
    apply Set.mem_univ_pi.mpr
    intro i
    have he : dist (w i) (g i)^2 - limit r B L (.inl i) ≤ 1 + loss f w :=
      residual_le f w (.inl i)
    have hb : dist (w i) (g i) ≤ radius i := by
      unfold radius
      linarith only [he, hw, sq_nonneg (dist (w i) (g i)-1/2)]
    exact Metric.mem_closedBall.mpr hb
  have ht : Continuous (loss f) := by
    apply continuous_finsetSum
    intro p _
    exact ((continuous_entry r g B L p).max continuous_const).pow 2
  obtain ⟨u, -, hu⟩ := hc.exists_isMinOn ⟨g,sublevel g le_rfl⟩ ht.continuousOn
  refine ⟨u, fun w => ?_⟩
  rcases le_total (loss f w) (loss f g) with hw|hw
  · exact hu (sublevel w hw)
  · exact (hu (sublevel g le_rfl)).trans hw

omit [Fintype X] in
theorem segment (u v : X → V) (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ w, ∀ p, residual r g B L w p ≤
      residual r g B L u p + t * (residual r g B L v p - residual r g B L u p) := by
  refine ⟨fun i => blend t (u i) (v i), ?_⟩
  rintro (i|⟨i,j⟩)
  · have h := blend_convex ht.le ht' (u i) (v i) (g i) (g i)
    rw [blend_self] at h
    simp only [residual]
    linarith only [h]
  · by_cases hs : Short r i j
    · simp only [residual, ite_eq_left hs]
      linarith only [blend_convex ht.le ht' (u i) (v i) (u j) (v j)]
    · simp [residual, hs]

private def edge (a : Index X → ℝ) (i j : X) :=
  if Short r i j then a (.inr (i,j)) else 0

private def graph (a : Index X → ℝ) (ha : ∀ p, 0 < a p) : Graph X where
  b i j := (edge r a i j + edge r a j i) / 2
  nonneg i j := by
    have h (x y) : 0 ≤ edge r a x y := by unfold edge; split; exact (ha _).le; exact le_rfl
    exact div_nonneg (add_nonneg (h i j) (h j i)) (by norm_num)
  symm i j := by rw [add_comm]

omit [Fintype X] in
private theorem short_graph (a : Index X → ℝ) (ha : ∀ p, 0 < a p) :
    (graph r a ha).ShortEdges r := by
  intro i j h
  by_contra hn
  have hn' : ¬Short r j i := by simpa [Short, dist_comm j i, min_comm] using hn
  simp [graph, edge, hn, hn'] at h

private theorem edge_sum (a : Index X → ℝ) (ha : ∀ p, 0 < a p)
    (f : X → X → ℝ) (hf : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, edge r a i j * f i j) =
      ∑ i, ∑ j, (graph r a ha).b i j * f i j := by
  have h : (∑ i, ∑ j, edge r a j i * f i j) = ∑ i, ∑ j, edge r a i j * f i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hf j i]
  simp only [graph, div_mul_eq_mul_div, add_mul, ← sum_div, sum_add_distrib]
  linarith only [h]

omit [NormedSpace ℝ V] in
private theorem weighted_sum (a : Index X → ℝ) (ha : ∀ p, 0 < a p) (u : X → V) :
    ∑ p, a p * residual r g B L u p =
      cost (fun i => a (.inl i)) (graph r a ha) g u - B^2 *
        ((∑ i, a (.inl i) * r i^2) + L^2 * (graph r a ha).energy dist) := by
  let f := fun i j => dist (u i) (u j)^2 - B^2 * L^2 * dist i j^2
  have hf : ∀ i j, f i j = f j i := by
    intro i j; unfold f; rw [dist_comm (u i), dist_comm i]
  have hx (i j) : a (.inr (i,j)) * residual r g B L u (.inr (i,j)) = edge r a i j * f i j := by
    simp [residual,limit,edge,f,mul_ite,ite_mul]
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp_rw [hx]
  rw [edge_sum r a ha f hf, cost, Graph.energy, Graph.energy]
  simp only [residual, limit, f, mul_add, mul_sub, sum_sub_distrib, mul_sum]
  have he (i) : a (.inl i) * (B^2 * r i^2) =
      B^2 * (a (.inl i) * r i^2) := by ring
  have he' (i j) : (graph r a ha).b i j * (B^2 * L^2 * dist i j^2) =
      B^2 * (L^2 * ((graph r a ha).b i j * dist i j^2)) := by ring
  simp only [he,he']
  ring

variable {r L} {K : ℝ} {J : Type} [Fintype J] {g : X → L1 J}
    {I : Type} [Fintype I]

/-- Lemma 4.1. Minimizing squared positive residuals gives simultaneous
bounds from the weighted inequality (4.2), with K retained throughout. -/
theorem simultaneous (hr : Radii r) (hK : 0 < K)
    (hg : ∀ i j, dist (g i) (g j) ≤ K * (dist i j + (r i + r j)))
    {h : X → I → ℝ} (hh : LocalMap r h L) :
    ∃ u : X → L1 J,
      (∀ i, dist (u i) (g i)^2 ≤ (5000*K)^2 * r i^2) ∧
      ∀ i j, Short r i j → dist (u i) (u j)^2 ≤ (5000*K)^2 * L^2 * dist i j^2 := by
  have hw (a : Index X → ℝ) (ha : ∀ p, 0 < a p) :
      ∃ u, (∑ i, a i * residual r g (5000*K) L u i) ≤ 0 := by
    obtain ⟨u,hu⟩ := weighted hr hK hg hh (fun i => a (.inl i)) (fun _ => ha _) _
      (short_graph r a ha)
    exact ⟨u, (weighted_sum r g (5000*K) L a ha u).trans_le (sub_nonpos.mpr hu)⟩
  obtain ⟨u,hu⟩ := feasible _ _ (limit_nonneg r (5000*K) L) (lower r g (5000*K) L)
    (minimizer r g (5000*K) L) (segment r g (5000*K) L) hw
  refine ⟨u,fun i => sub_nonpos.mp (hu (.inl i)), fun i j h => ?_⟩
  have he := hu (.inr (i,j))
  rw [residual, ite_eq_left h] at he
  exact sub_nonpos.mp he

end Constraints
end Target
end L1DR
