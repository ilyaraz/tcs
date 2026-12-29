import DimensionReduction.Average
import DimensionReduction.Signs

/-! Independent samples at dyadic densities for Construction I. -/

noncomputable section
open Real Finset
namespace L1DR.CMM

/-- One more than a convenient upper bound on log₂ k. -/
def levels (k : ℕ) := ⌈2 * log k⌉₊ + 1

theorem levels_pos (k : ℕ) : 0 < levels k := Nat.succ_pos _

theorem levels_le {k : ℕ} (hk : 2 ≤ k) : (levels k : ℝ) ≤ 6 * log k := by
  have h := log_half_le hk
  unfold levels
  push_cast
  linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * log k by linarith)]

theorem levels_cover {k : ℕ} (hk : 2 ≤ k) : k ≤ 2 ^ ⌈2 * log k⌉₊ := by
  have hp := log_half_le hk
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have he := mul_le_mul_of_nonneg_left (show 1/2 ≤ log 2 by linarith [log_two_gt_d9])
    (Nat.cast_nonneg (α := ℝ) ⌈2 * log k⌉₊)
  have ht : (k:ℝ) ≤ 2 ^ ⌈2 * log k⌉₊ := by
    rw [← log_le_log_iff hk' (by positivity), log_pow]
    linarith [Nat.le_ceil (2 * log k)]
  exact_mod_cast ht

def rate (j : ℕ) : ℝ := (2 ^ (j+1) : ℝ)⁻¹

theorem rate_pos (j : ℕ) : 0 < rate j := by unfold rate; positivity

theorem rate_le (j : ℕ) : rate j ≤ 1 := by
  unfold rate
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem choose_rate {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) (hmk : m ≤ k) :
    ∃ j : Fin (levels k), 1/4 ≤ m * rate j ∧ m * rate j ≤ 1/2 := by
  have hex : ∃ i : ℕ, m ≤ 2^i := ⟨_,hmk.trans (levels_cover hk)⟩
  let i := Nat.find hex
  have hi : i < levels k := Nat.lt_succ_of_le (Nat.find_min' hex (hmk.trans (levels_cover hk)))
  have hlo : m ≤ 2^i := Nat.find_spec hex
  have hhi : 2^i ≤ 2*m := by
    by_cases he : i = 0
    · rw [he, pow_zero]; omega
    have ht : ¬ m ≤ 2^(i-1) := Nat.find_min hex (show i-1 < i by omega)
    rw [← Nat.sub_add_cancel (show 1 ≤ i by omega), pow_succ]
    omega
  have h₁ : (m:ℝ) ≤ 2^i := by exact_mod_cast hlo
  have h₂ : (2:ℝ)^i ≤ 2*m := by exact_mod_cast hhi
  refine ⟨⟨i,hi⟩, ?_⟩
  simp only [rate, pow_succ, ← div_eq_mul_inv]
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> linarith

variable {X : Type} [Fintype X] [DecidableEq X]

def trial (p : ℝ) (v : Bool) := if v then p else 1-p

def prob (j : ℕ) (ω : Signs X) : ℝ := ∏ x, trial (rate j) (ω x)

def sample (ω : Signs X) := univ.filter (fun x => ω x = true)

def miss (s : Finset X) (ω : Signs X) : ℝ := if ∀ x ∈ s, ω x = false then 1 else 0

omit [DecidableEq X] in
theorem prob_nonneg (j : ℕ) (ω : Signs X) : 0 ≤ prob j ω := by
  refine prod_nonneg fun i _ => ?_
  unfold trial
  split
  · exact (rate_pos j).le
  · exact sub_nonneg.mpr (rate_le j)

theorem prob_sum (X : Type) [Fintype X] [DecidableEq X] (j : ℕ) :
    ∑ ω : Signs X, prob j ω = 1 := by
  unfold prob
  rw [← Fintype.prod_sum (fun (_ : X) v => trial (rate j) v)]
  simp [trial]

theorem prob_miss (s : Finset X) (j : ℕ) :
    ∑ ω, prob j ω * miss s ω = (1 - rate j)^s.card := by
  let a (x : X) (v : Bool) := if x ∈ s then (if v = false then (1:ℝ) else 0) else 1
  have ha (ω : Signs X) : miss s ω = ∏ x, a x (ω x) := by
    simp only [a, prod_ite_mem, univ_inter, prod_boole, miss]
    congr 1
  let f := fun x v => trial (rate j) v * a x v
  have he (x) : ∑ v, f x v = if x ∈ s then 1 - rate j else 1 := by
    by_cases h : x ∈ s <;> simp [h, f, trial, a]
  calc
    _ = ∑ ω : Signs X, ∏ x, f x (ω x) := by
      apply sum_congr rfl
      intro ω _
      rw [ha]
      exact (prod_mul_distrib (s := univ)).symm
    _ = ∏ x, ∑ v, f x v := (Fintype.prod_sum f).symm
    _ = _ := by simp only [he, prod_ite_mem, univ_inter, prod_const]

/-- A sample at this density misses the smaller set and hits the other
one with probability at least one tenth. -/
theorem miss_hit {k : ℕ} (hk : 2 ≤ k) {A B : Finset X} (ha : A.Nonempty)
    (hle : A.card ≤ B.card) (hsize : A.card ≤ k) (hd : Disjoint A B) :
    ∃ j : Fin (levels k),
      1/10 ≤ ∑ ω, prob j ω * (miss A ω - miss (A ∪ B) ω) := by
  obtain ⟨j,h₁,h₂⟩ := choose_rate hk (card_pos.mpr ha) hsize
  have hp := rate_pos j
  have hq := sub_nonneg.mpr (rate_le j)
  refine ⟨j, ?_⟩
  simp only [mul_sub, sum_sub_distrib, prob_miss, card_union_of_disjoint hd, pow_add]
  have hu : (1-rate j)^A.card ≥ 1/2 := by
    have h := one_add_mul_le_pow (show -2 ≤ -rate j by linarith) A.card
    rw [← sub_eq_add_neg] at h
    linarith
  have h₃ := mul_le_mul_of_nonneg_right (show (A.card:ℝ) ≤ B.card by exact_mod_cast hle) hp.le
  have hl : 5/4 ≤ (1+rate j)^B.card :=
    le_trans (by linarith) (one_add_mul_le_pow (by linarith) _)
  have h₄ : (1+rate j)^B.card * (1-rate j)^B.card ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by positivity) hq) (by nlinarith)
  have ht : (1-rate j)^B.card ≤ 4/5 := by
    linarith only [h₄,mul_le_mul_of_nonneg_right hl (pow_nonneg hq B.card)]
  linarith only [hu,mul_le_mul_of_nonneg_left ht (pow_nonneg hq A.card)]

end L1DR.CMM
