import DimensionReduction.Net
import DimensionReduction.Sampling

/-! A partition of unity for the long-distance part of Construction I.
The weights are powers of the distance remaining to the rank radius.
Only points of the open ball can contribute, even with ties. -/

noncomputable section
open Real Finset
namespace L1DR.CMM

private theorem pow_lip {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : |a-b| ≤ d) (n : ℕ) :
    |a^(n+1) - b^(n+1)| ≤ ↑(n+1) * d * (a^n + b^n) := by
  refine (abs_pow_sub_pow_le ..).trans ?_
  rw [abs_of_nonneg ha, abs_of_nonneg hb, Nat.add_sub_cancel, mul_comm |a-b|]
  have h : max a b ^ n ≤ a^n + b^n := by
    rcases le_total a b with h|h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  have := (abs_nonneg _).trans hd
  gcongr

variable {X : Type} [MetricSpace X] [Fintype X] {k : ℕ}

def inside (R : Rank X k) (x : X) := univ.filter (fun z => dist x z < R.r x)

theorem inside_card (R : Rank X k) (x : X) : (inside R x).card < k := by
  obtain ⟨z,hz,hm⟩ := exists_max_image (inside R x) (dist x)
    ⟨x, by simp [inside, R.pos]⟩
  have hs : inside R x ⊆ ball x (dist x z) := fun a ha => mem_ball.mpr (hm a ha)
  exact (card_le_card hs).trans_lt (lt_of_not_ge fun h =>
    ((mem_filter.mp hz).2).not_ge ((R.count _ _).mp h))

def base (R : Rank X k) (x z : X) := max (R.r x - dist x z) 0

theorem base_nonneg (R : Rank X k) (x z : X) : 0 ≤ base R x z := le_max_right _ _

theorem base_lip (R : Rank X k) (x y z : X) :
    |base R x z - base R y z| ≤ 2 * dist x y := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [abs_sub_le_iff]
  have h := abs_sub_le_iff.mp (abs_dist_sub_le x y z)
  constructor <;> linarith only [R.lip x y, R.lip y x, dist_comm x y, h.1, h.2]

def weight (R : Rank X k) (x z : X) := base R x z ^ levels k

def total (R : Rank X k) (x : X) := ∑ z, weight R x z

theorem weight_nonneg (R : Rank X k) (x z : X) : 0 ≤ weight R x z :=
  pow_nonneg (base_nonneg _ _ _) _

theorem total_ge (R : Rank X k) (x : X) : R.r x ^ levels k ≤ total R x := by
  have h := single_le_sum (f := weight R x) (fun _ _ => weight_nonneg _ _ _) (mem_univ x)
  simpa only [total, weight, base, dist_self, sub_zero, max_eq_left (R.pos x).le] using h

theorem total_pos (R : Rank X k) (x : X) : 0 < total R x :=
  (pow_pos (R.pos x) _).trans_le (total_ge R x)

theorem slope_bound (R : Rank X k) (hk : 2 ≤ k) (x : X) :
    R.r x * ∑ z, base R x z ^ ⌈2 * log k⌉₊ ≤ 3 * total R x := by
  let n := ⌈2 * log k⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr (by linarith [log_half_le hk])
  have hr := R.pos x
  have hnz (z : X) (_ : z ∈ univ) (h : base R x z ^ n ≠ 0) : dist x z < R.r x := by
    by_contra! he
    exact h (by rw [base, max_eq_right (sub_nonpos.mpr he), zero_pow hn.ne'])
  have hpoint (z : X) : R.r x * base R x z ^ n ≤
      2 * weight R x z + R.r x ^ (n+1) / 2^n := by
    have hb := base_nonneg R x z
    rcases le_total (R.r x) (2*base R x z) with h|h
    · apply le_add_of_le_of_nonneg _ (by positivity)
      unfold weight levels
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right h (pow_nonneg hb n)).trans_eq (by dsimp [n]; ring)
    · apply le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (weight_nonneg R x z))
      rw [le_div_iff₀ (by positivity), mul_assoc, ← mul_pow, pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hr.le
  have hcard : ((inside R x).card : ℝ) ≤ 2^n := by
    exact_mod_cast (inside_card R x).le.trans (levels_cover hk)
  change R.r x * ∑ z, base R x z ^ n ≤ _
  rw [← sum_filter_of_ne hnz, mul_sum]
  calc
    _ ≤ ∑ z ∈ inside R x, (2 * weight R x z + R.r x ^ (n+1) / 2^n) :=
      sum_le_sum fun _ _ => hpoint _
    _ = 2 * ∑ z ∈ inside R x, weight R x z +
          (inside R x).card * (R.r x ^ (n+1) / 2^n) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ 2 * total R x + 2^n * (R.r x ^ (n+1) / 2^n) :=
      add_le_add (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => weight_nonneg _ _ _))
        (by norm_num)) (mul_le_mul_of_nonneg_right hcard (by positivity))
    _ ≤ 3 * total R x := by
      rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)^n ≠ 0)]
      have he : R.r x ^ (n+1) ≤ total R x := total_ge R x
      linarith

def law (R : Rank X k) (x z : X) := weight R x z / total R x

theorem law_nonneg (R : Rank X k) (x z : X) : 0 ≤ law R x z :=
  div_nonneg (weight_nonneg _ _ _) (total_pos _ _).le

theorem law_sum (R : Rank X k) (x : X) : ∑ z, law R x z = 1 := by
  unfold law
  rw [← sum_div]
  exact div_self (total_pos R x).ne'

theorem law_supp (R : Rank X k) {x z : X} (h : law R x z ≠ 0) : dist x z < R.r x := by
  by_contra! he
  exact h (by rw [law, weight, base, max_eq_right (sub_nonpos.mpr he),
    zero_pow (levels_pos _).ne', zero_div])

private theorem normalized (R : Rank X k) (x y : X) :
    total R x * taxi (law R x) (law R y) ≤ 2 * taxi (weight R x) (weight R y) := by
  have h₀ := total_pos R x
  have he (a z : X) : total R a * law R a z = weight R a z := by
    rw [law, mul_div_cancel₀ _ (total_pos R a).ne']
  have h (z : X) : total R x * |law R x z - law R y z| ≤
      |weight R x z - weight R y z| + |total R y - total R x| * law R y z := by
    rw [← abs_of_pos h₀, ← abs_mul, mul_sub, he, ← abs_of_nonneg (law_nonneg R y z),
      ← abs_mul, sub_mul, he]
    simp only [abs_of_nonneg (law_nonneg R y z), abs_of_pos h₀]
    exact abs_sub_le _ _ _
  have ht : |total R y - total R x| ≤ taxi (weight R x) (weight R y) := by
    rw [abs_sub_comm, total, total, ← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  rw [taxi, mul_sum]
  refine (sum_le_sum fun z _ => h z).trans ?_
  rw [sum_add_distrib, ← mul_sum, law_sum, mul_one, two_mul]
  exact add_le_add le_rfl ht

/-- Adjacent probability vectors have small ℓ₁ distance. -/
theorem law_lip (R : Rank X k) (hk : 2 ≤ k) (x y : X)
    (hd : 4 * dist x y ≤ R.r x + R.r y) :
    (R.r x + R.r y) * taxi (law R x) (law R y) ≤ 96 * levels k * dist x y := by
  let n := ⌈2 * log k⌉₊
  have hdist : 0 ≤ dist x y := dist_nonneg
  have h₁ := R.lip x y
  have h₂ := R.lip y x
  rw [dist_comm] at h₂
  have h₃ (a : X) (ha : R.r x + R.r y ≤ 4 * R.r a) :
      (R.r x + R.r y) * ∑ z, base R a z ^ n ≤ 12 * total R a := by
    have h₄ : 0 ≤ ∑ z, base R a z ^ n := sum_nonneg fun z _ =>
      pow_nonneg (base_nonneg _ _ _) _
    have h₅ : R.r a * ∑ z, base R a z ^ n ≤ 3 * total R a := slope_bound R hk a
    linarith only [mul_le_mul_of_nonneg_right ha h₄, h₅]
  have hx := h₃ x (by linarith)
  have hy := h₃ y (by linarith)
  have ht : taxi (weight R x) (weight R y) ≤
      ↑(levels k) * (2 * dist x y) * ((∑ z, base R x z ^ n) + ∑ z, base R y z ^ n) := by
    rw [← sum_add_distrib, mul_sum]
    exact sum_le_sum fun z _ => pow_lip (base_nonneg _ _ _) (base_nonneg _ _ _)
      (base_lip R x y z) n
  have hh := normalized R y x
  rw [taxi_comm (law R y), taxi_comm (weight R y)] at hh
  have ht' : (total R x + total R y) * taxi (law R x) (law R y) ≤
      4 * taxi (weight R x) (weight R y) := by linarith only [normalized R x y,hh]
  apply (mul_le_mul_iff_right₀ (add_pos (total_pos R x) (total_pos R y))).mp
  have hr : 0 ≤ R.r x + R.r y := add_nonneg (R.pos x).le (R.pos y).le
  linarith only [mul_le_mul_of_nonneg_left ht' hr, mul_le_mul_of_nonneg_left ht hr,
    mul_le_mul_of_nonneg_left (add_le_add hx hy) (show 0 ≤ (levels k : ℝ) * dist x y by positivity)]

end L1DR.CMM
