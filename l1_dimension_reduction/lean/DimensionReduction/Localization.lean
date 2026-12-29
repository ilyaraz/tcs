import DimensionReduction.Average
import DimensionReduction.Energy
import DimensionReduction.Net

/-! Local comparison for a stopped walk. On each inner ball the barrier is
a multiple of the squared displacement in the perturbed Hilbert map.
It suffices to compare the two functions on the outer vertex boundary. -/

noncomputable section
open Finset
open scoped RealInnerProductSpace
namespace L1DR

variable {X H : Type} [MetricSpace X] [Fintype X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Radii (r : X → ℝ) : Prop where
  pos : ∀ i, 0 < r i
  lip : ∀ i j, r i ≤ r j + dist i j

theorem Rank.radii {k : ℕ} (R : Rank X k) : Radii R.r := ⟨R.pos, R.lip⟩

def Short (r : X → ℝ) (i j : X) := dist i j ≤ min (r i) (r j) / 10

def Graph.ShortEdges (G : Graph X) (r : X → ℝ) := ∀ i j, 0 < G.b i j → Short r i j

namespace Walk
variable (W : Walk X)

omit [MetricSpace X] in
private theorem barrier_floor {r : X → ℝ} (v : X → H)
    (hl : ∀ j, 100 * ‖W.G.lap v j‖ ≤ W.a j * r j)
    (he : ∀ j, 1000 * W.G.density v j ≤ W.a j * r j ^ 2) (i j : X) :
    -(W.a j * r j ^ 2 / 500) ≤ W.op (fun x => ‖v x - v i‖^2) j := by
  rw [op_apply, W.G.local_identity v (v i)]
  have h₁ := neg_le_of_abs_le (abs_real_inner_le_norm (W.G.lap v j) (v j - v i))
  have h₂ := mul_le_mul_of_nonneg_right (hl j) (norm_nonneg (v j - v i))
  have h₃ := mul_nonneg (W.pos j).le (sq_nonneg (‖v j - v i‖ - r j / 100))
  linarith only [h₁,h₂,h₃,he j,mul_nonneg (W.pos j).le (sq_nonneg (r j))]

omit [Fintype X] in
theorem boundary {r : X → ℝ} (hr : Radii r)
    (hshort : W.G.ShortEdges r) {i x y : X} (hx : dist i x < r i / 3)
    (he : 0 < W.G.b x y) :
    dist i y ≤ r i / 2 ∧ r y ≤ 3 * r i / 2 := by
  have hrx := hr.lip x i
  have hry := hr.lip y i
  rw [dist_comm x] at hrx
  rw [dist_comm y] at hry
  have hxy := hshort x y he
  unfold Short at hxy
  constructor <;> linarith only [hrx,hry,hxy, hx, hr.pos i, dist_triangle i x y,
    min_le_left (r x) (r y)]

variable {W}
theorem boundary_expect {r : X → ℝ} (hr : Radii r)
    {U : ℝ} (hu : 0 ≤ U)
    (hm : ∀ y, W.expect (fun z => dist y z ^ 2) y ≤ U * r y ^ 2)
    {i y : X} (hd : dist i y ≤ r i / 2) (hy : r y ≤ 3 * r i / 2) :
    W.expect (fun z => dist i z ^ 2) y ≤ (1/2 + 9*U/2) * r i^2 := by
  have h (z : X) : dist i z^2 ≤ 2 * dist i y^2 + 2 * dist y z^2 :=
    (pow_le_pow_left₀ dist_nonneg (dist_triangle i y z) 2).trans (sq_add_le _ _)
  have ht := W.mono h y
  rw [expect_add, expect_const, expect_mul] at ht
  have h₁ := pow_le_pow_left₀ dist_nonneg hd 2
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr.pos y).le hy 2) hu
  linarith only [ht,h₁,h₂,hm y]

omit [Fintype X] [InnerProductSpace ℝ H] in
private theorem norm_boundary {r : X → ℝ} (hr : Radii r)
    {h v : X → H} (hh : ∀ i j, trunc r i j ≤ ‖h i - h j‖)
    (hv : ∀ i, ‖v i - h i‖ ≤ r i / 50)
    {i y : X} (hd : r i / 3 ≤ dist i y) (hy : r y ≤ 3 * r i / 2) :
    (r i / 4)^2 ≤ ‖v y - v i‖^2 := by
  have ht : r i / 3 ≤ trunc r i y :=
    le_min hd (by linarith [hr.pos i, hr.pos y])
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (h i) (v i) (h y)
  rw [norm_sub_rev (h i) (v i)] at h₁
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (v i) (v y) (h y)
  rw [norm_sub_rev (v i) (v y)] at h₂
  exact pow_le_pow_left₀ (by linarith [hr.pos i])
    (by linarith only [ht,h₁,h₂,hv i,hv y,hh i y,hy,hr.pos i]) 2

private theorem inner_expect {r : X → ℝ} (hr : Radii r)
    {h v : X → H} (hh : ∀ i j, trunc r i j ≤ ‖h i - h j‖)
    (hv : ∀ i, ‖v i - h i‖ ≤ r i / 50)
    (hshort : W.G.ShortEdges r)
    (hl : ∀ j, 100 * ‖W.G.lap v j‖ ≤ W.a j * r j)
    (he : ∀ j, 1000 * W.G.density v j ≤ W.a j * r j ^ 2)
    {U : ℝ} (hu : 0 ≤ U)
    (hm : ∀ y, W.expect (fun z => dist y z ^ 2) y ≤ U * r y ^ 2) (i : X) :
    W.expect (fun z => dist i z ^ 2) i ≤ r i^2 / 9 + (8+72*U) * (r i^2 / 250) := by
  let P := fun x => dist i x < r i / 3
  let D := fun z => dist i z ^ 2
  let f := fun x => ‖v x - v i‖^2
  let c := 8 + 72*U
  let g : X → ℝ := (fun _ => r i^2 / 9) + c • (f + (fun _ => r i^2 / 250))
  have hc : 0 ≤ c := by unfold c; positivity
  have hin (x : X) (hx : P x) : W.op (W.expect D) x ≤ W.op g x := by
    have hd : dist i x ≤ r i / 3 := le_of_lt hx
    have hrx := hr.lip x i
    rw [dist_comm x] at hrx
    have hx' : r x ≤ 4 * r i / 3 := by linarith
    have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr.pos x).le hx' 2) (W.pos x).le
    have hf : 0 ≤ W.op f x + W.a x * (r i^2 / 250) := by
      unfold f
      linarith only [W.barrier_floor v hl he i x, hsq,
        mul_nonneg (W.pos x).le (sq_nonneg (r i))]
    simp only [g, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, W.first, W.op_const]
    unfold D
    linarith only [mul_nonneg hc hf,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hd 2) (W.pos x).le]
  have hout (x y : X) (hx : P x) (hy : ¬ P y) (hb : 0 < W.G.b x y) :
      W.expect D y ≤ g y := by
    obtain ⟨hd,hry⟩ := W.boundary hr hshort hx hb
    have hf : (r i/4)^2 ≤ f y := norm_boundary hr hh hv (le_of_not_gt hy) hry
    have hu' := boundary_expect hr hu hm hd hry
    change W.expect (fun z => dist i z ^ 2) y ≤ r i^2 / 9 + c * (f y + r i^2 / 250)
    have ht := mul_le_mul_of_nonneg_left hf hc
    unfold c at *
    linarith only [ht,hu',sq_nonneg (r i),mul_nonneg hu (sq_nonneg (r i))]
  have hi : P i := by unfold P; rw [dist_self]; exact div_pos (hr.pos _) (by norm_num)
  have hle := W.compare_on P (W.expect D) g hin hout i hi
  simpa [g, c, f, D] using hle

/-- Localization from a pointwise Laplacian bound and a pointwise bound on
the incident energy. No path space or limiting stopping time is required. -/
theorem localize {r : X → ℝ} (hr : Radii r)
    {h v : X → H} (hh : ∀ i j, trunc r i j ≤ ‖h i - h j‖)
    (hv : ∀ i, ‖v i - h i‖ ≤ r i / 50)
    (hshort : W.G.ShortEdges r)
    (hl : ∀ j, 100 * ‖W.G.lap v j‖ ≤ W.a j * r j)
    (he : ∀ j, 1000 * W.G.density v j ≤ W.a j * r j ^ 2) (x : X) :
    W.expect (fun z => dist x z ^ 2) x ≤ r x ^ 2 := by
  let D := fun i => W.expect (fun z => dist i z ^ 2) i
  obtain ⟨i,-,hi⟩ := exists_max_image univ (fun y => D y / r y ^ 2) ⟨x,mem_univ x⟩
  let U := D i / r i ^ 2
  have hp (y) : 0 < r y ^ 2 := pow_pos (hr.pos y) 2
  have hu : 0 ≤ U := div_nonneg (W.nonneg (fun _ => sq_nonneg _) _) (hp _).le
  have hm (y) : D y ≤ U * r y ^ 2 := (div_le_iff₀ (hp y)).mp (hi y (mem_univ _))
  have ht : D i ≤ r i^2/9 + (8+72*U)*(r i^2/250) :=
    inner_expect hr hh hv hshort hl he hu hm i
  have heq : U * r i^2 = D i := div_mul_cancel₀ _ (hp i).ne'
  have hU : U ≤ 1 := le_of_mul_le_mul_right (by linarith only [ht,heq,hp i]) (hp i)
  exact (hm x).trans (mul_le_of_le_one_left (hp x).le hU)

end Walk
theorem toHilbert_sq {I : Type} [Fintype I] (x y : I → ℝ) :
    ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖^2 = sqDist x y := by
  simp [EuclideanSpace.norm_sq_eq, sqDist, Real.norm_eq_abs]

namespace Graph

/-- Lemma 4.3. One choice of stopping weights (4.7), independent of the
target labels, meets the budget (4.5) and the endpoint bound (4.6) at every start. -/
theorem stopped_walk {I : Type} [Fintype I] {h : X → I → ℝ} {r : X → ℝ} {L : ℝ}
    (hr : Radii r) (hh : LocalMap r h L) (G : Graph X) (hs : G.ShortEdges r)
    {α : X → ℝ} (ha : ∀ i, 0 < α i) :
    ∃ W : Walk X, W.G = G ∧ (∀ i, α i ≤ W.a i) ∧
      (∑ i, W.a i * r i ^ 2) ≤ (∑ i, α i * r i ^ 2) + 10000 * L^2 * G.energy dist ∧
      ∀ i, W.expect (fun j => dist i j ^ 2) i ≤ r i ^ 2 := by
  let H : X → EuclideanSpace ℝ I := fun i => WithLp.toLp 2 (h i)
  have h₁ (x y) : trunc r x y ≤ ‖H x - H y‖ := by
    have hx : trunc r x y ^ 2 ≤ ‖H x - H y‖^2 := (hh x y).1.trans_eq (toHilbert_sq _ _).symm
    exact le_of_sq_le_sq hx (norm_nonneg _)
  have h₂ : G.dirichlet H ≤ L^2 * G.energy dist := by
    unfold dirichlet density energy
    simp only [mul_sum]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    rw [mul_left_comm, show ‖H i - H j‖^2 = _ from toHilbert_sq (h i) (h j)]
    exact mul_le_mul_of_nonneg_left (hh i j).2 (G.nonneg i j)
  obtain ⟨v,hv,he,hl⟩ := G.minimizing H r hr.pos
  let l := fun i => 100 * ‖G.lap v i‖ / r i
  let e := fun i => 1000 * G.density v i / r i ^ 2
  let a := fun i => α i + l i + e i
  have hl0 (i) : 0 ≤ l i := div_nonneg (by positivity) (hr.pos i).le
  have he0 (i) : 0 ≤ e i :=
    div_nonneg (mul_nonneg (by norm_num) (G.density_nonneg _ _)) (sq_nonneg _)
  have ha' (i) : α i ≤ a i := by dsimp [a]; linarith [hl0 i, he0 i]
  let W : Walk X := ⟨G,a,fun i => (ha i).trans_le (ha' i)⟩
  refine ⟨W, rfl, ha', ?_, ?_⟩
  · have hid (i) : W.a i * r i^2 = α i * r i^2 + 100 * (r i * ‖G.lap v i‖) +
        1000 * G.density v i := by
      have hp := hr.pos i
      change a i * r i^2 = _
      unfold a l e
      field_simp
    simp only [hid, sum_add_distrib, ← mul_sum]
    unfold dirichlet at he
    have hz := G.dirichlet_nonneg H
    unfold dirichlet at hz h₂ hl
    linarith only [hl,he,h₂,hz]
  · apply Walk.localize hr h₁ hv hs
    · intro i
      change 100 * ‖G.lap v i‖ ≤ a i * r i
      rw [← div_le_iff₀ (hr.pos i)]
      change l i ≤ α i + l i + e i
      linarith only [ha i,he0 i]
    · intro i
      change 1000 * G.density v i ≤ a i * r i^2
      rw [← div_le_iff₀ (pow_pos (hr.pos i) 2)]
      change e i ≤ α i + l i + e i
      linarith only [ha i,hl0 i]

end Graph
end L1DR
