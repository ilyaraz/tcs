import DimensionReduction.Cubic
import DimensionReduction.Cuts

/-! Threshold coordinates and the contraction back to the original labels.
The output array has exactly the input coordinate type J. -/

noncomputable section
open Finset
namespace L1DR

variable {X I J : Type} [Fintype I] [Fintype J]

def IsBit (x : I → ℝ) : Prop := ∀ i, x i = 0 ∨ x i = 1
def InCube (x : I → ℝ) : Prop := ∀ i, x i ∈ Set.Icc (0:ℝ) 1

omit [Fintype I] in
theorem IsBit.inCube {x : I → ℝ} (h : IsBit x) : InCube x := by
  intro i
  rcases h i with hi|hi <;> simp [hi]

structure Encoding (g : X → J → ℝ) (I : Type) [Fintype I] where
  W : Weights I
  z : X → I → ℝ
  binary : ∀ x, IsBit (z x)
  back : (I → ℝ) → J → ℝ
  recover : ∀ x, back (z x) = g x
  contract : ∀ u v, taxi (back u) (back v) ≤ W.one u v
  exact_sq : ∀ x y, W.two (z x) (z y) = taxi (g x) (g y)

namespace Encoding
variable {g : X → J → ℝ} (C : Encoding g I)

/-- Apply majority independently at each threshold and reconstruct. -/
def label (v : I → ℝ) := C.back (fun i => cubic (v i))

theorem endpoints (x : X) : C.label (C.z x) = g x := by
  rw [label, show (fun i => cubic (C.z x i)) = C.z x by
    ext i; exact cubic_bit (C.binary x i), C.recover]

theorem terminal (x y : X) : C.W.potential (C.z x) (C.z y) = taxi (g x) (g y)^2 := by
  rw [Weights.potential, C.exact_sq, taxi_comm]

theorem step (x : X) {v u : I → ℝ} (hv : InCube v) (hu : InCube u) :
    taxi (C.label v) (C.label u)^2 ≤
      108 * (C.W.potential (C.z x) u - C.W.potential (C.z x) v - C.W.slope (C.z x) v u) := by
  rw [taxi_comm]
  exact (pow_le_pow_left₀ (taxi_nonneg _ _) (C.contract _ _) 2).trans
    (C.W.remainder (C.binary x) hv hu)

end Encoding

namespace Threshold

variable [Fintype X] [DecidableEq X] (g : X → J → ℝ)

abbrev Indices (X J : Type) := J × Finset X

def weights : Weights (Indices X J) where
  w b := width (fun x => g x b.1) b.2
  nonneg _ := width_nonneg _ _

def bits (x : X) (b : Indices X J) := bit x b.2

def liftSum (v : Indices X J → ℝ) (j : J) :=
  ∑ s, width (fun x => g x j) s * v (j,s)

def restore (x₀ : X) (v : Indices X J → ℝ) (j : J) :=
  g x₀ j + (liftSum g v j - liftSum g (bits x₀) j)

omit [Fintype J] in
theorem restore_bits (x₀ x : X) : restore g x₀ (bits x) = g x := by
  ext j
  unfold restore liftSum bits
  have h := diff_eq (fun y => g y j) x x₀
  simp only [mul_sub, sum_sub_distrib] at h
  linarith only [h]

theorem contraction (x₀ : X) (v u : Indices X J → ℝ) :
    taxi (restore g x₀ v) (restore g x₀ u) ≤ (weights g).one v u := by
  rw [taxi, Weights.one, Fintype.sum_prod_type]
  refine sum_le_sum fun j _ => ?_
  rw [restore, restore, add_sub_add_left_eq_sub, sub_sub_sub_cancel_right,
    liftSum, liftSum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  apply sum_congr rfl
  intro s _
  rw [← mul_sub, abs_mul, abs_of_nonneg (width_nonneg _ _)]
  rfl

theorem two_bits (x y : X) : (weights g).two (bits x) (bits y) = taxi (g x) (g y) := by
  rw [Weights.two, Fintype.sum_prod_type, taxi]
  apply sum_congr rfl
  intro j _
  rw [Threshold.abs_eq (fun z => g z j) x y]
  apply sum_congr rfl
  intro s _
  exact congrArg (width (fun z => g z j) s * ·) (bit_sq (binary x s) (binary y s))

def encode (x₀ : X) : Encoding g (Indices X J) where
  W := weights g
  z := bits
  binary x b := binary x b.2
  back := restore g x₀
  recover := restore_bits g x₀
  contract := contraction g x₀
  exact_sq := two_bits g

end Threshold
end L1DR
