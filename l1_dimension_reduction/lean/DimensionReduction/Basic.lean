import Mathlib.Analysis.Normed.Lp.PiLp

/-! Concrete finite dimensional metrics. We use sums throughout, so that Lean's
default supremum norm on a function space cannot change the target metric. -/

noncomputable section
open Finset
namespace L1DR

variable {I J : Type} [Fintype I] [Fintype J]

/-- The distance in real ℓ₁ with coordinates indexed by I. -/
def taxi (v w : I → ℝ) : ℝ := ∑ i, |v i - w i|

namespace Target

abbrev L1 (J : Type) := PiLp 1 (fun _ : J => ℝ)

theorem dist_l1 (v w : L1 J) : dist v w = taxi v.ofLp w.ofLp := by
  simp only [PiLp.dist_eq_of_L1, Real.dist_eq, taxi]

end Target

/-- Squared Euclidean distance. -/
def sqDist (v w : I → ℝ) : ℝ := ∑ i, (v i - w i)^2

theorem taxi_nonneg (v w : I → ℝ) : 0 ≤ taxi v w := sum_nonneg fun _ _ => abs_nonneg _

@[simp] theorem taxi_self (v : I → ℝ) : taxi v v = 0 := by simp [taxi]

theorem taxi_comm (v w : I → ℝ) : taxi v w = taxi w v :=
  sum_congr rfl fun _ _ => abs_sub_comm _ _

theorem taxi_scale (v w : I → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    taxi (fun i => t * v i) (fun i => t * w i) = t * taxi v w := by
  simp [taxi, ← mul_sub, abs_mul, abs_of_nonneg ht, mul_sum]

theorem taxi_pair (v w : I → ℝ) (v' w' : J → ℝ) :
    taxi (Sum.elim v v') (Sum.elim w w') = taxi v w + taxi v' w' := by
  simp [taxi, Fintype.sum_sum_type]

theorem sqDist_nonneg (v w : I → ℝ) : 0 ≤ sqDist v w := sum_nonneg fun _ _ => sq_nonneg _

@[simp] theorem sqDist_self (v : I → ℝ) : sqDist v v = 0 := by simp [sqDist]

theorem pad {m : ℕ} (h : Fintype.card I ≤ m) :
    ∃ P : (I → ℝ) → Fin m → ℝ, ∀ v w, taxi (P v) (P w) = taxi v w := by
  let J := Fin (m - Fintype.card I)
  let e : Fin m ≃ I ⊕ J := Fintype.equivOfCardEq (by simp [J]; omega)
  let V (v : I → ℝ) := Sum.elim v (fun _ : J => (0:ℝ))
  refine ⟨fun v i => V v (e i), fun v w => ?_⟩
  exact (e.sum_comp (fun i => |V v i - V w i|)).trans (by simp [V, taxi])

variable {X : Type} [MetricSpace X]

/-- The truncated distance τ in (2.1). -/
def trunc (r : X → ℝ) (x y : X) := min (dist x y) (r x + r y)

/-- Equation (2.6), squared to avoid square roots until the final projection. -/
def LocalMap {I : Type} [Fintype I] (r : X → ℝ) (h : X → I → ℝ) (L : ℝ) : Prop :=
  ∀ x y, trunc r x y ^ 2 ≤ sqDist (h x) (h y) ∧
    sqDist (h x) (h y) ≤ L^2 * dist x y ^ 2

/-- A noncontracting map with expansion at most D. The common rescaling is
already incorporated in F. -/
def EmbedsWith (F : X → I → ℝ) (D : ℝ) : Prop :=
  ∀ x y, dist x y ≤ taxi (F x) (F y) ∧ taxi (F x) (F y) ≤ D * dist x y

/-- A finite weighted cut realization. Each scalar label is either zero or one. -/
structure Cuts (X I : Type) [MetricSpace X] [Fintype I] where
  w : I → ℝ
  nonneg : ∀ i, 0 ≤ w i
  bit : X → I → ℝ
  binary : ∀ x i, bit x i = 0 ∨ bit x i = 1
  dist_eq : ∀ x y, dist x y = ∑ i, w i * |bit x i - bit y i|

theorem bit_sq {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    (a-b)^2 = |a-b| := by rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num

namespace Cuts
variable (C : Cuts X I)

/-- Taking square roots of the weights realizes the square root metric. -/
def root (x : X) (i : I) := Real.sqrt (C.w i) * C.bit x i

theorem root_sq (x y : X) : sqDist (C.root x) (C.root y) = dist x y := by
  rw [C.dist_eq, sqDist]
  apply sum_congr rfl
  intro i _
  rw [root, root, ← mul_sub, mul_pow, Real.sq_sqrt (C.nonneg _),
    bit_sq (C.binary x _) (C.binary y _)]

def restrict (s : Finset X) : Cuts s I where
  w := C.w
  nonneg := C.nonneg
  bit x := C.bit x
  binary x := C.binary x
  dist_eq x y := C.dist_eq x y

end Cuts

/-- The closed rank balls include the center. -/
def ball [Fintype X] (x : X) (t : ℝ) : Finset X :=
  univ.filter (fun y => dist x y ≤ t)

@[simp] theorem mem_ball [Fintype X] {x y : X} {t : ℝ} :
    y ∈ ball x t ↔ dist x y ≤ t := by simp [ball]

theorem ball_nonempty [Fintype X] (x : X) {t : ℝ} (ht : 0 ≤ t) : (ball x t).Nonempty :=
  ⟨x, mem_ball.mpr (by simpa using ht)⟩

theorem ball_mono [Fintype X] (x : X) {s t : ℝ} (h : s ≤ t) : ball x s ⊆ ball x t :=
  fun _ hx => mem_ball.mpr ((mem_ball.mp hx).trans h)

end L1DR
