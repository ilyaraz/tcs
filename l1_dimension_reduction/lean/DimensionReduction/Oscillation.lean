import DimensionReduction.Variance

/-! Control of the oscillation of a random linear functional on a finite set. -/

noncomputable section
open scoped BigOperators
open Fintype (balance)
open Finset Real

namespace L1DR

theorem exp_avg_le {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) :
    exp (univ.expect f) ≤ (𝔼 ω, exp (f ω)) := by
  have h := expect_le_expect (s := univ) fun i _ => Real.add_one_le_exp (f i - univ.expect f)
  simp only [expect_add_distrib, expect_sub_distrib, Fintype.expect_const,
    sub_self, zero_add, exp_sub, ← expect_div] at h
  exact (le_div_iff₀ (exp_pos _)).mp h |>.trans' (le_of_eq (one_mul _).symm)

namespace Signs
variable {ι X : Type} [DecidableEq ι] [Fintype ι] {s : Finset X}

def top (hs : s.Nonempty) (v : X → ι → ℝ) (ω : Signs ι) : ℝ :=
  s.sup' hs (fun x => proj (v x) ω)

theorem top_second (hs : s.Nonempty) (v : X → ι → ℝ)
    (hv : ∀ x ∈ s, ∑ i, v x i ^ 2 ≤ 1) :
    (𝔼 ω, top hs v ω ^ 2) ≤ 2 + 2 * log s.card := by
  let t := univ.expect (top hs v)
  have hex : exp (t * t) ≤ s.card * exp (t^2/2) := by
    calc
      exp (t * t) = exp ((𝔼 ω, t * top hs v ω)) := by rw [← mul_expect]
      _ ≤ _ := exp_avg_le _
      _ ≤ (𝔼 ω, ∑ x ∈ s, exp (t * proj (v x) ω)) := by
        apply expect_le_expect
        intro ω _
        obtain ⟨x, hx, he⟩ := exists_mem_eq_sup' hs (fun x => proj (v x) ω)
        rw [show top hs v ω = _ from he]
        exact single_le_sum (f := fun x => exp (t * proj (v x) ω))
          (fun _ _ => (exp_pos _).le) hx
      _ ≤ ∑ _ ∈ s, exp (t^2/2) := by
        rw [expect_sum_comm]
        refine sum_le_sum fun x hx => (avg_exp_proj (v x) t).trans ?_
        exact exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) (hv x hx))
      _ = _ := by simp
  have he : t*t ≤ log s.card + t^2/2 := by
    rw [← exp_le_exp, exp_add, exp_log (by exact_mod_cast card_pos.mpr hs)]
    exact hex
  have hvar : (𝔼 ω, balance (top hs v) ω ^ 2) ≤ 2 * 1 := variance_max hs v hv
  rw [avg_balance_sq] at hvar
  change univ.expect _ - t^2 ≤ _ at hvar
  linarith

def osc (hs : s.Nonempty) (v : X → ι → ℝ) (ω : Signs ι) : ℝ :=
  top hs v ω + top hs (fun x i => -v x i) ω

omit [DecidableEq ι] in
theorem neg_proj_le {x : X} (hx : x ∈ s) (v : X → ι → ℝ) (ω : Signs ι) :
    -proj (v x) ω ≤ top ⟨x,hx⟩ (fun y i => -v y i) ω := by
  have h := le_sup' (fun y => proj (fun i => -v y i) ω) hx
  exact le_trans (by simp [proj, sum_neg_distrib]) h

omit [DecidableEq ι] in
theorem proj_le {x : X} (hx : x ∈ s) (v : X → ι → ℝ) (ω : Signs ι) :
    proj (v x) ω ≤ top ⟨x,hx⟩ v ω := le_sup' (fun y => proj (v y) ω) hx

/-- No additive term is needed. For a single representative the range is zero. -/
theorem osc_second (hs : s.Nonempty) (v : X → ι → ℝ)
    (hv : ∀ x ∈ s, ∑ i, v x i ^ 2 ≤ 1) :
    (𝔼 ω, osc hs v ω ^ 2) ≤ 24 * log s.card := by
  by_cases h : s.card = 1
  · obtain ⟨x, rfl⟩ := card_eq_one.mp h
    simp [osc, top, proj, sum_neg_distrib]
  have hs2 : 2 ≤ s.card := by have := card_pos.mpr hs; omega
  let w := fun x i => -v x i
  have hw : ∀ x ∈ s, ∑ i, w x i ^ 2 ≤ 1 := by simpa [w] using hv
  have hle := expect_le_expect (s := univ) fun ω _ => sq_add_le (top hs v ω) (top hs w ω)
  rw [expect_add_distrib, ← mul_expect, ← mul_expect] at hle
  exact hle.trans (by linarith [top_second hs v hv, top_second hs w hw, log_half_le hs2])

end Signs
end L1DR
