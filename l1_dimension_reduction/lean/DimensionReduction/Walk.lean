import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Finite stopped walks. The resolvent is constructed by a
maximum principle. The first-step equations determine every endpoint
expectation uniquely. Both orientations of every edge are counted. -/

noncomputable section
open Finset
namespace L1DR

structure Graph (X : Type) where
  b : X → X → ℝ
  nonneg : ∀ x y, 0 ≤ b x y
  symm : ∀ x y, b x y = b y x

structure Walk (X : Type) where
  G : Graph X
  a : X → ℝ
  pos : ∀ x, 0 < a x

variable {X : Type} [Fintype X]

def Graph.energy (G : Graph X) (d : X → X → ℝ) : ℝ :=
  ∑ i, ∑ j, G.b i j * d i j ^ 2

theorem Graph.energy_nonneg (G : Graph X) (d : X → X → ℝ) : 0 ≤ G.energy d :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (G.nonneg i j) (sq_nonneg _)

namespace Walk
variable (W : Walk X)

/-- A + L, where A has diagonal a and L is the graph Laplacian. -/
def op : (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun f i := W.a i * f i + ∑ j, W.G.b i j * (f i - f j)
  map_add' f g := by
    ext i
    simp only [Pi.add_apply, add_sub_add_comm, mul_add, sum_add_distrib]
    ring
  map_smul' c f := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_sum]
    congr 1
    · ring
    · exact sum_congr rfl fun _ _ => by ring

theorem op_apply (f : X → ℝ) (i : X) :
    W.op f i = W.a i * f i + ∑ j, W.G.b i j * (f i - f j) := rfl

theorem op_const (c : ℝ) (i : X) : W.op (fun _ => c) i = W.a i * c := by
  simp [op_apply]

/-- The maximum principle in Lemma 4.3 uses only the external vertex boundary. -/
theorem compare_on (P : X → Prop) (f g : X → ℝ)
    (hin : ∀ x, P x → W.op f x ≤ W.op g x)
    (hout : ∀ x y, P x → ¬P y → 0 < W.G.b x y → f y ≤ g y) :
    ∀ x, P x → f x ≤ g x := by
  classical
  intro x hx
  by_contra! h
  obtain ⟨i,hi,hm⟩ := exists_max_image (univ.filter P) (f - g)
    ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have hpi := (mem_filter.mp hi).2
  have hpos : 0 < (f-g) i :=
    lt_of_lt_of_le (sub_pos.mpr h) (hm x (mem_filter.mpr ⟨mem_univ _,hx⟩))
  have hle : W.op (f-g) i ≤ 0 := by
    rw [map_sub, Pi.sub_apply]
    exact sub_nonpos.mpr (hin i hpi)
  have he : 0 ≤ ∑ j, W.G.b i j * ((f-g) i - (f-g) j) := by
    refine sum_nonneg fun j _ => ?_
    rcases (W.G.nonneg i j).eq_or_lt with he|he
    · rw [← he, zero_mul]
    refine mul_nonneg he.le (sub_nonneg.mpr ?_)
    by_cases hj : P j
    · exact hm j (mem_filter.mpr ⟨mem_univ _,hj⟩)
    · exact (sub_nonpos.mpr (hout i j hpi hj he)).trans hpos.le
  exact (add_pos_of_pos_of_nonneg (mul_pos (W.pos i) hpos) he).not_ge hle

theorem compare {f g : X → ℝ} (h : W.op f ≤ W.op g) : f ≤ g :=
  fun x => W.compare_on (fun _ => True) f g (fun i _ => h i)
    (fun _ _ _ h => (h trivial).elim) x trivial

theorem inj : Function.Injective W.op :=
  fun _ _ he => le_antisymm (W.compare he.le) (W.compare he.ge)

def operator : (X → ℝ) ≃ₗ[ℝ] (X → ℝ) :=
  LinearEquiv.ofBijective W.op ⟨W.inj,LinearMap.injective_iff_surjective.mp W.inj⟩

def green : (X → ℝ) →ₗ[ℝ] (X → ℝ) := W.operator.symm.toLinearMap

theorem solve (f : X → ℝ) : W.op (W.green f) = f := W.operator.apply_symm_apply f

theorem greens (f : X → ℝ) : W.green (W.op f) = f := W.operator.symm_apply_apply f

theorem green_mono {f g : X → ℝ} (h : f ≤ g) : W.green f ≤ W.green g :=
  W.compare (by rw [W.solve, W.solve]; exact h)

/-- The operator Q in (4.3) sends a terminal payoff to its expectation at each start. -/
def expect : (X → ℝ) →ₗ[ℝ] (X → ℝ) :=
  W.green.comp (LinearMap.mulLeft ℝ W.a)

theorem expect_def (f : X → ℝ) : W.expect f = W.green (fun i => W.a i * f i) := rfl

theorem first (f : X → ℝ) (i : X) :
    W.op (W.expect f) i = W.a i * f i := by rw [expect_def, solve]

theorem harmonic (f : X → ℝ) (i : X) :
    W.a i * (f i - W.expect f i) +
      ∑ j, W.G.b i j * (W.expect f j - W.expect f i) = 0 := by
  have h := W.first f i
  rw [op_apply] at h
  simp only [mul_sub, sum_sub_distrib] at h ⊢
  linarith

theorem expect_const (c : ℝ) (i : X) : W.expect (fun _ => c) i = c := by
  have he : W.expect (fun _ => c) = fun _ => c := W.inj (by ext; rw [first,op_const])
  rw [he]

theorem mono {f g : X → ℝ} (h : ∀ i, f i ≤ g i) (x : X) :
    W.expect f x ≤ W.expect g x :=
  W.green_mono (f := fun i => W.a i * f i) (g := fun i => W.a i * g i)
    (fun i => mul_le_mul_of_nonneg_left (h i) (W.pos i).le) x

theorem nonneg {f : X → ℝ} (h : ∀ i, 0 ≤ f i) (x : X) : 0 ≤ W.expect f x :=
  (W.expect_const 0 x).symm.trans_le (W.mono h x)

theorem expect_add (f g : X → ℝ) (i : X) :
    W.expect (fun j => f j + g j) i = W.expect f i + W.expect g i :=
  congrFun (map_add W.expect f g) i

theorem expect_mul (c : ℝ) (f : X → ℝ) (i : X) :
    W.expect (fun j => c * f j) i = c * W.expect f i :=
  congrFun (map_smul W.expect c f) i

theorem sum_op (f : X → ℝ) : ∑ i, W.op f i = ∑ i, W.a i * f i := by
  simp only [op_apply, mul_sub, sum_add_distrib, sum_sub_distrib]
  have he : ∑ i, ∑ j, W.G.b i j * f i = ∑ i, ∑ j, W.G.b i j * f j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [W.G.symm]
  rw [he, sub_self, add_zero]

theorem sum_green (f : X → ℝ) : ∑ i, W.a i * W.green f i = ∑ i, f i := by
  rw [← sum_op, W.solve]

end Walk
end L1DR
