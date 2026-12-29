import DimensionReduction.Dimension

/-! The two bounds at prescribed rank and prescribed distortion. All logarithms are natural. -/

noncomputable section
open Real
namespace L1DR
universe u

variable {n k m : ℕ} {D D' : ℝ}

/-- Increasing the permitted distortion never requires more coordinates. -/
theorem Fits.weaken (h : Fits.{u} n m D) (hD : D ≤ D') : Fits.{u} n m D' := by
  intro Ω _ μ S hs
  obtain ⟨F,hF⟩ := h Ω μ S hs
  exact ⟨F, fun x y => ⟨(hF x y).1, (hF x y).2.trans
    (mul_le_mul_of_nonneg_right hD (norm_nonneg _))⟩⟩

/-- A construction at rank k witnesses nonemptiness and bounds the minimum. -/
private theorem minimum_at_rank (hn : 2 ≤ n) (h : Fits.{u} n (dimension n k) D) :
    Fits.{u} n (m₁.{u} n D) D ∧
    (m₁.{u} n D : ℝ) ≤ 36 * ((n:ℝ) / k) + 1026 * log n :=
  ⟨Nat.sInf_mem (s := {m | Fits.{u} n m D}) ⟨_,h⟩,
    (Nat.cast_le.mpr (Nat.sInf_le (s := {m | Fits.{u} n m D}) h)).trans (dimension_le hn k)⟩

/-- Proposition 1.3 at prescribed rank (§2.3). -/
theorem rank_I (hk : 2 ≤ k) (hn : k ≤ n) :
    Fits.{u} n (m₁.{u} n (C₁ * log k)) (C₁ * log k) ∧
    (m₁.{u} n (C₁ * log k) : ℝ) ≤ 36 * ((n:ℝ) / k) + 1026 * log n :=
  minimum_at_rank (hk.trans hn) (construction_I hk hn)

/-- Theorem 1.1 (§2.4). -/
theorem rank_II (hk : 2 ≤ k) (hn : k ≤ n) :
    Fits.{u} n (m₁.{u} n (C₂ * √(log k))) (C₂ * √(log k)) ∧
    (m₁.{u} n (C₂ * √(log k)) : ℝ) ≤ 36 * ((n:ℝ) / k) + 1026 * log n :=
  minimum_at_rank (hk.trans hn) (construction_II hk hn)

/-- Rank choice in Corollary 1.2 and Proposition 1.3. The floor costs at
most a factor two, and saturating the rank at n costs at most 72 log n. -/
theorem convert_rank (hn : 2 ≤ n) {x : ℝ} (hx : 1 ≤ x)
    (h : ∀ k : ℕ, 2 ≤ k → k ≤ n → log k ≤ x → Fits.{u} n (dimension n k) D) :
    Fits.{u} n (m₁.{u} n D) D ∧
    (m₁.{u} n D : ℝ) ≤ 72 * n * exp (-x) + 1098 * log n := by
  let k := min n ⌊exp x⌋₊
  have hfloor : 2 ≤ ⌊exp x⌋₊ := Nat.le_floor (by push_cast; linarith [add_one_le_exp x])
  have hk : 2 ≤ k := le_min hn hfloor
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkx : (k:ℝ) ≤ exp x :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (exp_pos x).le)
  have hlog := (log_le_log hk' hkx).trans_eq (log_exp x)
  obtain ⟨hfit,hdim⟩ := minimum_at_rank hn (h k hk (min_le_left _ _) hlog)
  refine ⟨hfit, hdim.trans ?_⟩
  by_cases hkn : k = n
  · rw [← hkn, div_self hk'.ne']
    linarith only [log_half_le hk, show 0 ≤ 72 * (k:ℝ) * exp (-x) by positivity]
  · have heq : k = ⌊exp x⌋₊ := min_eq_right (by unfold k at *; omega)
    have hfl : exp x < (k:ℝ) + 1 := by rw [heq]; exact Nat.lt_floor_add_one _
    have hk₂ : (2:ℝ) ≤ k := by exact_mod_cast hk
    have hb : (n:ℝ)/k ≤ 2*n * exp (-x) := by
      rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ hk' (exp_pos x)]
      linarith only [mul_le_mul_of_nonneg_left (show exp x ≤ 2*k by linarith)
        (Nat.cast_nonneg (α := ℝ) n)]
    linarith only [hb, log_half_le hn]

def c₁ : ℝ := C₁⁻¹
def c₂ : ℝ := (C₂^2)⁻¹

/-- Proposition 1.3 at prescribed distortion, with c₁ = 1/C₁. -/
theorem bound_I (hn : 2 ≤ n) (hD : C₁ ≤ D) :
    Fits.{u} n (m₁.{u} n D) D ∧
    (m₁.{u} n D : ℝ) ≤ 72*n * exp (-(c₁*D)) + 1098 * log n := by
  rw [c₁, inv_mul_eq_div]
  refine convert_rank hn ((one_le_div C₁_pos).mpr hD) fun k hk hkn hlog =>
    (construction_I hk hkn).weaken ?_
  rw [mul_comm]
  exact (le_div_iff₀ C₁_pos).mp hlog

/-- Corollary 1.2, with C = C₂ and c = 1/C₂² in (1.2). -/
theorem bound_II (hn : 2 ≤ n) (hD : C₂ ≤ D) :
    Fits.{u} n (m₁.{u} n D) D ∧
    (m₁.{u} n D : ℝ) ≤ 72*n * exp (-(c₂*D^2)) + 1098 * log n := by
  rw [c₂, inv_mul_eq_div, ← div_pow]
  have hd := (one_le_div C₂_pos).mpr hD
  refine convert_rank hn (one_le_pow₀ hd) fun k hk hkn hlog =>
    (construction_II hk hkn).weaken ?_
  rw [mul_comm]
  exact (le_div_iff₀ C₂_pos).mp (sqrt_le_iff.mpr ⟨by linarith, hlog⟩)

end L1DR
