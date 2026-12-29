import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Trace

/-! A coordinate-free proof of the barrier estimates in Batson–Spielman–
Srivastava. We work directly on a finite-dimensional space E with a separating
family of measurements. Thus no inverse square root or nonsingularity of an
ambient Gram matrix is needed. -/

noncomputable section
open Finset Module LinearMap

namespace L1DR.BSS

structure Frame (E I : Type*) [AddCommGroup E] [Module ℝ E] where
  c : I → E →ₗ[ℝ] ℝ
  separates : ∀ x, (∀ i, c i x = 0) → x = 0

namespace Frame

variable {E I : Type*} [AddCommGroup E] [Module ℝ E] [Fintype I]
    (F : Frame E I)

/-- The form with coefficients w, which may have either sign. -/
def form (w : I → ℝ) : E →ₗ[ℝ] Dual ℝ E :=
  ∑ i, w i • (F.c i).smulRight (F.c i)

def Pos (w : I → ℝ) : Prop := ∀ x : E, x ≠ 0 → 0 < F.form w x x

def size (x : E) := ∑ i, F.c i x ^ 2

theorem form_eq (w : I → ℝ) (x y : E) :
    F.form w x y = ∑ i, w i * (F.c i x * F.c i y) := by
  simp only [form, LinearMap.sum_apply, LinearMap.smul_apply, smulRight_apply, smul_eq_mul]

theorem comm (w : I → ℝ) (x y : E) : F.form w x y = F.form w y x := by
  simp only [form_eq, mul_comm (F.c _ x)]

theorem form_sq (w : I → ℝ) (x : E) :
    F.form w x x = ∑ i, w i * F.c i x ^ 2 := by simp [form_eq, sq]

theorem size_pos {x : E} (hx : x ≠ 0) : 0 < F.size x := by
  obtain ⟨i, hi⟩ := not_forall.mp (mt (F.separates x) hx)
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ i, sq_pos_of_ne_zero hi⟩

theorem size_nonneg (x : E) : 0 ≤ F.size x := sum_nonneg fun _ _ => sq_nonneg _

theorem const_form (a : ℝ) (x : E) : F.form (fun _ => a) x x = a * F.size x := by
  rw [form_sq, size, mul_sum]

theorem const_pos {a : ℝ} (ha : 0 < a) : F.Pos (fun _ => a) := by
  intro x hx
  rw [const_form]
  exact mul_pos ha (F.size_pos hx)

variable {F} {w : I → ℝ}

theorem Pos.nonneg (hw : F.Pos w) (x : E) : 0 ≤ F.form w x x := by
  by_cases h : x = 0
  · simp [h]
  · exact (hw x h).le

theorem Pos.injective (hw : F.Pos w) : Function.Injective (F.form w) := by
  rw [← ker_eq_bot, ker_eq_bot']
  intro x hx
  by_contra hn
  have := hw x hn
  rw [hx] at this
  exact lt_irrefl _ this

variable (F)

/-- Riesz representative of the i-th coordinate in the positive form.
All uses of this inverse carry a proof of positive definiteness. -/
def col (w : I → ℝ) (i : I) := Function.invFun (F.form w) (F.c i)

def diag (w : I → ℝ) (i : I) := F.c i (F.col w i)

def phi (w : I → ℝ) := ∑ i, F.diag w i

variable {F} [FiniteDimensional ℝ E]

theorem Pos.solve (hw : F.Pos w) (i : I) : F.form w (F.col w i) = F.c i := by
  have h : Function.Surjective (F.form w) :=
    (injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp hw.injective
  exact Function.rightInverse_invFun h _

theorem Pos.symm (hw : F.Pos w) (i j : I) :
    F.c i (F.col w j) = F.c j (F.col w i) := by
  rw [← hw.solve i, F.comm, hw.solve j]

theorem Pos.diag_nonneg (hw : F.Pos w) (i : I) : 0 ≤ F.diag w i := by
  simpa only [hw.solve, diag] using hw.nonneg (F.col w i)

theorem Pos.positive_sum [Nontrivial E] (hw : F.Pos w) : 0 < ∑ i, F.size (F.col w i) := by
  obtain ⟨x,hx⟩ := exists_ne (0:E)
  obtain ⟨i,hi⟩ := not_forall.mp (mt (F.separates x) hx)
  have hn : F.col w i ≠ 0 := by
    intro he
    apply hi
    rw [← hw.solve i, he, map_zero, LinearMap.zero_apply]
  exact sum_pos' (fun _ _ => F.size_nonneg _) ⟨i, mem_univ i, F.size_pos hn⟩

/-- Cauchy–Schwarz in the form w. -/
theorem Pos.coord (hw : F.Pos w) (i : I) (x : E) :
    F.c i x ^ 2 ≤ F.diag w i * F.form w x x := by
  by_cases hx : x = 0
  · simp [hx]
  have h := hw.nonneg (F.c i x • x - F.form w x x • F.col w i)
  have he : F.form w x (F.col w i) = F.c i x := by rw [F.comm, hw.solve]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    he, hw.solve] at h
  apply le_of_mul_le_mul_left _ (hw x hx)
  unfold diag
  linarith only [h]

theorem Pos.bound (hw : F.Pos w) (x : E) :
    F.size x ≤ F.phi w * F.form w x x := by
  rw [size, phi, sum_mul]
  exact sum_le_sum fun i _ => hw.coord i x

variable (F)

/-- The initial potential is dimension divided by the barrier distance. -/
theorem const_phi {a : ℝ} (ha : 0 < a) :
    F.phi (fun _ => a) = finrank ℝ E / a := by
  let w : I → ℝ := fun _ => a
  have hw : F.Pos w := F.const_pos ha
  have he : (∑ i, (F.c i).smulRight (F.col w i)) =
      a⁻¹ • (LinearMap.id : E →ₗ[ℝ] E) := by
    ext x
    apply hw.injective
    rw [LinearMap.sum_apply, map_sum]
    ext y
    simp only [smulRight_apply, map_smul, hw.solve, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, LinearMap.id_apply, form_eq, w]
    rw [← mul_sum, inv_mul_cancel_left₀ ha.ne']
  have ht := congrArg (LinearMap.trace ℝ E) he
  rw [map_sum, map_smul, trace_id, smul_eq_mul] at ht
  simp only [trace_smulRight, mul_comm a⁻¹, ← div_eq_mul_inv] at ht
  exact ht

end Frame
end L1DR.BSS
