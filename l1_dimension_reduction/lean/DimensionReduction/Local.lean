import DimensionReduction.ScaleBudget

/-! A separated finite family of scales suffices. The estimate for
a single scale is summed directly, using a cutoff at the k-th rank radius. -/

noncomputable section
open scoped BigOperators
open Real Finset
namespace L1DR

variable {X : Type} [MetricSpace X]

def localConstant : ℝ := 16384 * scaleFactor

theorem one_le_local {k : ℕ} (hk : 2 ≤ k) : 1 ≤ localConstant * √(log k) := by
  have h : 1/2 ≤ √(log k) := by
    nlinarith only [log_half_le hk, sq_sqrt (show 0 ≤ log k by linarith [log_half_le hk]),
      sqrt_nonneg (log k)]
  unfold localConstant scaleFactor
  linarith

variable [Fintype X]

omit [MetricSpace X] in
/-- Choose a multiplicative net from the finitely many requested scales.
Only positive demands need to be covered. -/
theorem scales (f : X → X → ℝ) :
    ∃ t : Finset ℝ, (∀ a : t, 0 < (a:ℝ)) ∧
      (∀ a b : t, a < b → 64 * (a:ℝ) ≤ (b:ℝ)) ∧
      ∀ x y, 0 < f x y → ∃ a : t, (a:ℝ) ≤ f x y ∧ f x y ≤ 64 * (a:ℝ) := by
  classical
  let d := (univ.image (fun p : X × X => f p.1 p.2)).filter (fun a => 0 < a)
  let R (a b : ℝ) := a = b ∨ a ≤ 64*b ∧ b ≤ 64*a
  obtain ⟨t, ht, hd, hc⟩ := greedy d id R (fun _ => Or.inl rfl)
    (fun _ _ h => h.imp Eq.symm And.symm)
  have hp (a : t) : 0 < (a:ℝ) := (mem_filter.mp (ht a.2)).2
  refine ⟨t, hp, ?_, ?_⟩
  · intro a b hab
    have h : ¬ R a b := hd a a.2 b b.2 (ne_of_lt (show (a:ℝ) < b from hab))
    have := hp a
    have := hp b
    have h' : (a:ℝ) < b := hab
    by_contra! he
    exact h (Or.inr ⟨by linarith, he.le⟩)
  · intro x y h
    have hm : f x y ∈ d := mem_filter.mpr
      ⟨mem_image.mpr ⟨(x,y), mem_univ _, rfl⟩, h⟩
    obtain ⟨a, ha, har, hap⟩ := hc _ hm
    exact ⟨⟨a,ha⟩,hap,har.elim (fun he => by simp only; linarith) And.left⟩

private theorem telescope {t : Finset ℝ} (hp : ∀ i : t, 0 < (i:ℝ))
    (hgap : ∀ i j : t, i < j → 64 * (i:ℝ) ≤ (j:ℝ))
    (P : ℝ → ℝ) (M : ℝ) (hzero : 0 ≤ M)
    (hlo : ∀ a, 0 ≤ a → 0 ≤ P a) (hhi : ∀ a, 0 ≤ a → P a ≤ M)
    (hmono : ∀ a b, 0 ≤ a → a ≤ b → P a ≤ P b)
    (g : t → ℝ) (h : ∀ i, g i ≤ P (64*i) - P i) :
    ∑ i, g i ≤ M := by
  classical
  have hs (u : Finset t) : ∀ b, 0 ≤ b → (∀ i ∈ u, 64 * (i:ℝ) ≤ b) → ∑ i ∈ u, g i ≤ P b := by
    induction u using Finset.induction_on_max with
    | empty => exact fun b hb _ => by simpa using hlo b hb
    | insert i u hu ih =>
      intro b _ hb
      have hi : i ∉ u := fun he => (hu _ he).false
      have hj := ih i (hp i).le (fun j hj => hgap _ _ (hu j hj))
      have hx := hmono (64*i) b (mul_nonneg (by norm_num) (hp i).le)
        (hb i (mem_insert_self _ _))
      rw [sum_insert hi]
      linarith only [h i, hj, hx]
  rcases (univ : Finset t).eq_empty_or_nonempty with he|he
  · rw [he, sum_empty]; exact hzero
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i : t => 64*(i:ℝ)) he
  have hpos := mul_nonneg (by norm_num : (0:ℝ) ≤ 64) (hp i).le
  exact (hs univ _ hpos hi).trans (hhi _ hpos)

namespace Rank

variable {k : ℕ} (R : Rank X k)

private def demand (x y : X) := min (dist x y) (max (R.r x) (R.r y)) / scaleFactor

private theorem demand_bound {x y : X} {s : ℝ} (hs : 0 < s)
    (h : s ≤ R.demand x y) (h' : R.demand x y ≤ 64*s) :
    scaleFactor*s ≤ dist x y ∧ 17*s ≤ max (R.r x) (R.r y) ∧
      trunc R.r x y ≤ 128 * scaleFactor * s := by
  unfold demand at h h'
  have hl := le_min_iff.mp ((le_div_iff₀ scaleFactor_pos).mp h)
  have hh := (div_le_iff₀ scaleFactor_pos).mp h'
  refine ⟨by linarith only [hl.1], ?_, ?_⟩
  · unfold scaleFactor at hl
    linarith only [hl.2, hs]
  · unfold trunc
    rcases min_le_iff.mp hh with hd|hr
    · exact (min_le_left _ _).trans (by nlinarith only [hd, mul_pos scaleFactor_pos hs])
    · exact (min_le_right _ _).trans (by
        linarith only [hr, le_max_left (R.r x) (R.r y), le_max_right (R.r x) (R.r y)])

variable {I : Type} [Fintype I] [DecidableEq I] {t : Finset ℝ}

private def join (A : ∀ s : t, FixedScale X I s) (x : X) (i : t × Signs I) :=
  (256 * scaleFactor / √(Fintype.card (Signs I))) * R.piece (A i.1) x i.2

private theorem join_sq (A : ∀ s : t, FixedScale X I s) (x y : X) :
    sqDist (R.join A x) (R.join A y) =
      (256 * scaleFactor)^2 * ∑ s : t, (𝔼 ω,
        (R.piece (A s) x ω - R.piece (A s) y ω)^2) := by
  unfold join sqDist
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  simp only [← mul_sub, mul_pow, ← mul_sum, div_pow, sq_sqrt (Nat.cast_nonneg _),
    Fintype.expect_eq_sum_div_card]
  ring

private theorem join_lower (A : ∀ s : t, FixedScale X I s) (hp : ∀ a : t, 0 < (a:ℝ))
    (hc : ∀ x y, 0 < R.demand x y →
      ∃ a : t, (a:ℝ) ≤ R.demand x y ∧ R.demand x y ≤ 64 * (a:ℝ))
    (x y : X) : trunc R.r x y ^ 2 ≤ sqDist (R.join A x) (R.join A y) := by
  by_cases he : x = y
  · subst y
    have hx := R.pos x
    simp [trunc, min_eq_left (show 0 ≤ R.r x + R.r x by linarith)]
  have hx := R.pos x
  have hy := R.pos y
  have hd : 0 < R.demand x y := div_pos (lt_min (dist_pos.mpr he)
    (lt_max_of_lt_left hx)) scaleFactor_pos
  obtain ⟨a, ha, ha'⟩ := hc x y hd
  obtain ⟨hxy, hr, hu⟩ := R.demand_bound (hp a) ha ha'
  have hsep : (a:ℝ)^2/4 ≤ (𝔼 ω, (R.piece (A a) x ω - R.piece (A a) y ω)^2) := by
    rcases le_max_iff.mp hr with h|h
    · exact R.piece_far _ (hp a) x y h hxy
    · simp_rw [sub_sq_comm (R.piece (A a) x _)]
      exact R.piece_far _ (hp a) y x h (by rwa [dist_comm])
  rw [R.join_sq]
  have hl : 0 ≤ trunc R.r x y := le_min dist_nonneg (add_nonneg hx.le hy.le)
  calc
    _ ≤ _ := pow_le_pow_left₀ hl hu 2
    _ = (256*scaleFactor)^2 * ((a:ℝ)^2/4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hsep.trans (single_le_sum (f := fun b : t => 𝔼 ω,
        (R.piece (A b) x ω - R.piece (A b) y ω)^2)
        (fun _ _ => expect_nonneg fun _ _ => sq_nonneg _) (mem_univ a))) (sq_nonneg _)

private theorem join_upper (hk : 2 ≤ k) (A : ∀ s : t, FixedScale X I s)
    (hp : ∀ a : t, 0 < (a:ℝ)) (hgap : ∀ i j : t, i < j → 64 * (i:ℝ) ≤ (j:ℝ))
    (x y : X) :
    sqDist (R.join A x) (R.join A y) ≤ (localConstant * √(log k))^2 * dist x y ^ 2 := by
  have hd : 0 ≤ dist x y := dist_nonneg
  have hl : 0 ≤ log k := by linarith [log_half_le hk]
  rw [R.join_sq]
  have h := telescope hp hgap (R.account x (dist x y)) (1648 * log k * dist x y ^ 2)
    (by positivity) (fun _ => R.account_nonneg hk x)
    (fun _ => R.account_upper hk x hd) (fun _ _ => R.account_mono hk x hd)
    _ (fun i => R.piece_cost hk (A i) (hp i) x y)
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg (256*scaleFactor))).trans ?_
  rw [mul_pow localConstant, sq_sqrt hl, localConstant]
  linarith only [mul_nonneg (sq_nonneg scaleFactor) (mul_nonneg hl (sq_nonneg (dist x y)))]

/-- Lemma 2.2. We obtain the strong local distortion bound of §3 from
cuts and random signs, using finitely many scales. -/
theorem local_hilbert (hk : 2 ≤ k) (C : Cuts X I) :
    ∃ (m : ℕ) (h : X → Fin m → ℝ), LocalMap R.r h (localConstant * √(log k)) := by
  classical
  obtain ⟨t,hp,hgap,hc⟩ := scales R.demand
  let A : ∀ s : t, FixedScale X (I → Bool) s := fun s =>
    Classical.choice (FixedScale.of_sphere (hp s) (C.sphere (mul_pos scaleFactor_pos (hp s))))
  let e := (Fintype.equivFin (t × Signs (I → Bool))).symm
  refine ⟨_, fun x i => R.join A x (e i), fun x y => ?_⟩
  have he : sqDist (fun i => R.join A x (e i)) (fun i => R.join A y (e i)) =
      sqDist (R.join A x) (R.join A y) :=
    e.sum_comp (fun i => (R.join A x i - R.join A y i)^2)
  rw [he]
  exact ⟨R.join_lower A hp hc x y, R.join_upper hk A hp hgap x y⟩

end Rank
end L1DR
