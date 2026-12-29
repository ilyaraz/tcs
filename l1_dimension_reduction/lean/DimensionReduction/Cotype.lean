import DimensionReduction.Walk
import DimensionReduction.Labels

/-! Geometric stopping as in §5.2 of OpenAI, “Metric Markov Cotype Two of ℓ₁”.
The inverse (A+L)⁻¹ sums the one-step bounds
including the final jump. Thus the entire calculation is finite. -/

noncomputable section
open Finset
namespace L1DR

variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]

namespace Target

def cost {X : Type} {V : Type*} [Fintype X] [MetricSpace V] (α : X → ℝ) (G : Graph X) (g u : X → V) :=
  (∑ i, α i * dist (u i) (g i)^2) + G.energy (fun i j => dist (u i) (u j))

end Target

namespace Walk
variable (W : Walk X) {g : X → J → ℝ} (C : Encoding g I)

/-- Conditional expectations of the terminal threshold bits. -/
def prediction (x : X) (i : I) := W.expect (fun y => C.z y i) x

theorem prediction_mem (x : X) : InCube (W.prediction C x) := by
  intro i
  have h := fun y => (C.binary y).inCube i
  exact ⟨W.nonneg (fun y => (h y).1) x,
    (W.mono (fun y => (h y).2) x).trans_eq (W.expect_const 1 x)⟩

def labels (x : X) := C.label (W.prediction C x)

def charge (g u : X → J → ℝ) (j : X) :=
  W.a j * taxi (u j) (g j)^2 + ∑ l, W.G.b j l * taxi (u j) (u l)^2

/-- The linear term of the potential vanishes at a live vertex by the
first-step equations, including the term for stopping. -/
private theorem cancel (e : I → ℝ) (j : X) :
    W.a j * C.W.slope e (W.prediction C j) (C.z j) +
      ∑ l, W.G.b j l * C.W.slope e (W.prediction C j) (W.prediction C l) = 0 := by
  let t := 4 * C.W.two (W.prediction C j) e
  let d := fun i => C.W.w i * (W.prediction C j i - e i)
  have hs (u : I → ℝ) : C.W.slope e (W.prediction C j) u =
      ∑ i, t * d i * (u i - W.prediction C j i) := by
    simp only [t,d,Weights.slope,Weights.cross,mul_sum,mul_assoc]
  simp only [hs, mul_sum]
  rw [sum_comm (s := univ (α := X)), ← sum_add_distrib]
  apply sum_eq_zero
  intro i _
  calc
    _ = (t*d i) * (W.a j * (C.z j i - W.prediction C j i) +
          ∑ l, W.G.b j l * (W.prediction C l i - W.prediction C j i)) := by
        rw [mul_add, mul_sum]
        congr 1
        · ring
        · exact sum_congr rfl fun _ _ => by ring
    _ = 0 := by
      unfold prediction
      rw [W.harmonic (fun y => C.z y i), mul_zero]

private def pot (i j : X) := C.W.potential (C.z i) (W.prediction C j)

private theorem live_step (i j : X) :
    W.charge g (W.labels C) j ≤
      108 * (W.a j * taxi (g i) (g j)^2 - W.op (W.pot C i) j) := by
  have h₁ := C.step i (W.prediction_mem C j) (C.binary j).inCube
  rw [C.endpoints, C.terminal] at h₁
  have h₂ (l : X) := C.step i (W.prediction_mem C j) (W.prediction_mem C l)
  have h := add_le_add (mul_le_mul_of_nonneg_left h₁ (W.pos j).le)
    (sum_le_sum (s := univ) fun l _ => mul_le_mul_of_nonneg_left (h₂ l) (W.G.nonneg j l))
  refine h.trans_eq ?_
  let V := W.pot C i
  let S := C.W.slope (C.z i) (W.prediction C j)
  change W.a j * (108 * (taxi (g i) (g j)^2 - V j - S (C.z j))) +
    ∑ l, W.G.b j l * (108 * (V l - V j - S (W.prediction C l))) =
      108 * (W.a j * taxi (g i) (g j)^2 - W.op V j)
  have he : W.a j * S (C.z j) + ∑ l, W.G.b j l * S (W.prediction C l) = 0 := W.cancel C _ j
  have hsum :
      ∑ l, W.G.b j l * (108 * (V l - V j - S (W.prediction C l))) =
        -108 * (∑ l, W.G.b j l * (V j - V l)) -
        108 * (∑ l, W.G.b j l * S (W.prediction C l)) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hsum, op_apply]
  linarith only [he]

/-- The per-start bound. Applying the positive inverse sums the accumulated
costs. The initial fourth-power potential can be discarded. -/
theorem path (i : X) :
    W.green (W.charge g (W.labels C)) i ≤
      108 * W.expect (fun j => taxi (g i) (g j)^2) i := by
  let t := fun j => W.a j * taxi (g i) (g j)^2
  let v := W.pot C i
  have h : W.charge g (W.labels C) ≤ (108:ℝ) • (t - W.op v) := W.live_step C i
  have hm := W.green_mono h i
  rw [map_smul, map_sub, W.greens, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hm
  have hv : 0 ≤ v i := sq_nonneg _
  change _ ≤ 108 * W.green t i
  linarith only [hm,hv]

/-- Lemma 4.2. The geometric stopping estimate (4.4) in the original finite target. -/
theorem cotype (g : X → Target.L1 J) :
    ∃ u : X → Target.L1 J, Target.cost W.a W.G g u ≤
      108 * ∑ i, W.a i * W.expect (fun j => dist (g i) (g j)^2) i := by
  classical
  rcases isEmpty_or_nonempty X with h|h
  · exact ⟨g, by simp [Target.cost, Graph.energy]⟩
  obtain ⟨x⟩ := h
  let f (i) := (g i).ofLp
  let E := Threshold.encode f x
  refine ⟨fun i => WithLp.toLp 1 (W.labels E i), ?_⟩
  have hsum : Target.cost W.a W.G g (fun i => WithLp.toLp 1 (W.labels E i)) =
      ∑ i, W.charge f (W.labels E) i := by
    simp only [Target.cost, Target.dist_l1, Graph.energy, charge, sum_add_distrib]
    rfl
  rw [hsum, ← W.sum_green, mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [Target.dist_l1]
  exact (mul_le_mul_of_nonneg_left (W.path E i) (W.pos i).le).trans_eq (by ring)

end Walk
end L1DR
