import DimensionReduction.BarrierStep

/-! The Batson–Spielman–Srivastava iteration at sparsity 36. The two
barriers advance by 7/5 and 1 at each step. -/

noncomputable section
open Module Finset Real
namespace L1DR.BSS.Frame
variable {E I : Type*} [AddCommGroup E] [Module ℝ E] [Fintype I] [DecidableEq I]
  [FiniteDimensional ℝ E] {F : Frame E I}

private theorem update_upper [Nontrivial E] {u v : I → ℝ} (hu : F.Pos u) (hv : F.Pos v)
    {δ : ℝ} (hδ : 0 < δ) (he : ∀ i, v i = u i + δ) (i : I) {t : ℝ} (ht : 0 < t)
    (hs : F.upperScore u v i * t < 1) :
    F.Pos (bump v i (-t)) ∧ F.phi (bump v i (-t)) ≤ F.phi u := by
  have hg := sub_pos.mpr (shift_lt hu hv hδ he)
  unfold upperScore at hs
  rw [add_mul, div_mul_eq_mul_div] at hs
  have hn := div_nonneg (mul_nonneg (F.size_nonneg (F.col v i)) ht.le) hg.le
  have hp : 0 < 1 + -t * F.diag v i := by linarith
  refine ⟨bump_pos hv i hp, ?_⟩
  have hle := (div_lt_iff₀ hg).mp (lt_sub_iff_add_lt.mpr hs)
  rw [bump_phi hv i hp, div_mul_eq_mul_div, sub_le_iff_le_add', ← sub_le_iff_le_add, le_div_iff₀ hp]
  linarith only [hle]

private theorem update_lower [Nontrivial E] {u v : I → ℝ} (hu : F.Pos u) (hv : F.Pos v)
    (he : ∀ i, v i = u i + -1) (i : I) {t : ℝ} (ht : 0 < t)
    (hs : 1 < F.lowerScore u v i * t) :
    F.Pos (bump v i t) ∧ F.phi (bump v i t) ≤ F.phi u := by
  have hg := sub_pos.mpr (shift_lt hv hu (by norm_num : (0:ℝ) < 1) (fun j => by linarith [he j]))
  have hp : 0 < 1 + t * F.diag v i :=
    add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg ht.le (hv.diag_nonneg _))
  unfold lowerScore at hs
  rw [sub_mul, div_mul_eq_mul_div] at hs
  have hle := (lt_div_iff₀ hg).mp (lt_sub_iff_add_lt.mp hs)
  refine ⟨bump_pos hv i hp, ?_⟩
  rw [bump_phi hv i hp, div_mul_eq_mul_div, sub_le_iff_le_add',
    ← sub_le_iff_le_add, le_div_iff₀ hp]
  linarith only [hle]

private theorem step [Nontrivial E] {U U' L L' : I → ℝ}
    {δ q : ℝ} (hδ : 0 < δ) (hq : 1 < q) (hbal : δ⁻¹ + (δ*q)⁻¹ = 1 - q⁻¹)
    (hu : F.Pos U) (hl : F.Pos L) (hup : F.phi U ≤ (δ*q)⁻¹) (hlp : F.phi L ≤ q⁻¹)
    (eu : ∀ i, U' i = U i + δ) (el : ∀ i, L' i = L i + -1) :
    ∃ (i : I) (t : ℝ), 0 < t ∧
      (F.Pos (bump U' i (-t)) ∧ F.phi (bump U' i (-t)) ≤ (δ*q)⁻¹) ∧
      (F.Pos (bump L' i t) ∧ F.phi (bump L' i t) ≤ q⁻¹) := by
  have hu' : F.Pos U' := by
    intro x hx
    rw [shift_form F eu]
    exact add_pos_of_pos_of_nonneg (hu x hx) (mul_nonneg hδ.le (F.size_nonneg x))
  have hl' : F.Pos L' := by
    intro x hx
    rw [shift_form F el]
    have hb := mul_lt_mul_of_pos_right (hlp.trans_lt (inv_lt_one_of_one_lt₀ hq)) (hl x hx)
    linarith only [hl.bound x, hb]
  obtain ⟨i, -, hi⟩ := exists_lt_of_sum_lt
    (((upper_sum hu hu' hδ eu hup).trans_eq hbal).trans_le
      (lower_sum hl hl' el hlp (inv_lt_one_of_one_lt₀ hq).le))
  obtain ⟨a,ha,hb⟩ := exists_between hi
  have hp : 0 < a := by
    have hu0 := shift_lt hu hu' hδ eu
    exact lt_of_le_of_lt (add_nonneg
      (div_nonneg (F.size_nonneg _) (sub_nonneg.mpr hu0.le)) (hu'.diag_nonneg _)) ha
  have ht := inv_pos.mpr hp
  obtain ⟨h₁,h₂⟩ := update_upper hu hu' hδ eu i ht
    ((mul_lt_mul_of_pos_right ha ht).trans_eq (mul_inv_cancel₀ hp.ne'))
  obtain ⟨h₃,h₄⟩ := update_lower hl hl' el i ht
    ((mul_inv_cancel₀ hp.ne').symm.trans_lt (mul_lt_mul_of_pos_right hb ht))
  exact ⟨i,a⁻¹,ht,⟨h₁,h₂.trans hup⟩,h₃,h₄.trans hlp⟩

private def upper (δ q : ℝ) (r j : ℕ) (w : I → ℝ) (i : I) := (δ*q)*r + δ*j - w i
private def lower (q : ℝ) (r j : ℕ) (w : I → ℝ) (i : I) := w i - (-q*r + j)

variable (F)

private theorem iter [Nontrivial E] {δ q : ℝ} (hδ : 0 < δ) (hq : 1 < q)
    (hbal : δ⁻¹ + (δ*q)⁻¹ = 1 - q⁻¹) {r : ℕ} (hr : finrank ℝ E = r) (j : ℕ) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (univ.filter (fun i => w i ≠ 0)).card ≤ j ∧
      (F.Pos (upper δ q r j w) ∧ F.phi (upper δ q r j w) ≤ (δ*q)⁻¹) ∧
      (F.Pos (lower q r j w) ∧ F.phi (lower q r j w) ≤ q⁻¹) := by
  have hr' : (0:ℝ) < r := by exact_mod_cast (hr ▸ finrank_pos (R := ℝ) (M := E))
  have hq' : 0 < q := by linarith
  induction j with
  | zero =>
    refine ⟨fun _ => 0, fun _ => le_rfl, by simp, ?_⟩
    have hu : upper δ q r 0 (fun _ : I => 0) = fun _ => (δ*q) * r := by ext; simp [upper]
    have hl : lower q r 0 (fun _ : I => 0) = fun _ => q * r := by ext; simp [lower]
    rw [hu, hl, const_phi F (by positivity), const_phi F (by positivity), hr]
    refine ⟨⟨F.const_pos (by positivity), ?_⟩, F.const_pos (by positivity), ?_⟩ <;>
      exact le_of_eq (by field_simp)
  | succ j ih =>
    obtain ⟨w, hw, hsize, ⟨hu,hup⟩, hl, hlp⟩ := ih
    obtain ⟨i,t,ht,hu',hl'⟩ := step (U' := upper δ q r (j+1) w) (L' := lower q r (j+1) w)
      hδ hq hbal hu hl hup hlp (by intro a; simp [upper]; ring) (by intro a; simp [lower]; ring)
    refine ⟨bump w i t, fun a => add_nonneg (hw a) (by split <;> linarith), ?_, ?_⟩
    · have hsub : (univ.filter (fun a => bump w i t a ≠ 0)) ⊆
          insert i (univ.filter (fun a => w a ≠ 0)) := by
        intro a ha
        by_cases he : i = a
        · simp [he]
        · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, by
            simpa [bump, he] using (mem_filter.mp ha).2⟩)
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
    · have eu : upper δ q r (j+1) (bump w i t) = bump (upper δ q r (j+1) w) i (-t) := by
        ext a
        simp only [upper, bump]
        split <;> ring
      have el : lower q r (j+1) (bump w i t) = bump (lower q r (j+1) w) i t := by
        ext a
        simp only [lower, bump]
        ring
      rw [eu, el]
      exact ⟨hu',hl'⟩

/-- With r = dim E, the barriers after 36r updates are 30r and (294/5)r.
Divide by the lower barrier to obtain the quadratic form ratio 49/25. -/
theorem sparsify :
    ∃ (w : I → ℝ) (s : Finset I), (∀ i, 0 ≤ w i) ∧ s.card ≤ 36 * finrank ℝ E ∧
      ∀ x : E, F.size x ≤ ∑ i ∈ s, w i * F.c i x ^ 2 ∧
        (∑ i ∈ s, w i * F.c i x ^ 2) ≤ 49/25 * F.size x := by
  rcases subsingleton_or_nontrivial E with h|h
  · refine ⟨fun _ => 0, ∅, fun _ => le_rfl, by simp, fun x => ?_⟩
    rw [Subsingleton.elim x 0]
    simp [size]
  let r := finrank ℝ E
  have hr : 0 < r := finrank_pos (R := ℝ) (M := E)
  have ha : 0 < 30 * (r : ℝ) := by positivity
  obtain ⟨w,hw,hs,⟨hu,_⟩,hl,_⟩ := F.iter (by norm_num : (0:ℝ) < 7/5)
    (by norm_num : (1:ℝ) < 6) (by norm_num) (r := r) rfl (36*r)
  refine ⟨fun i => w i / (30*r), _, fun i => div_nonneg (hw _) ha.le, hs, fun x => ?_⟩
  have h₁ := hu.nonneg x
  have h₂ := hl.nonneg x
  simp only [form_sq, upper, lower, sub_mul, sum_sub_distrib, ← mul_sum,
    Nat.cast_mul, Nat.cast_ofNat] at h₁ h₂
  simp only [div_mul_eq_mul_div, ← sum_div, size]
  have he : (∑ i ∈ univ.filter (fun i => w i ≠ 0), w i * F.c i x ^ 2) =
      ∑ i, w i * F.c i x ^ 2 :=
    sum_filter_of_ne (fun i _ h hi => h (by rw [hi,zero_mul]))
  rw [he, le_div_iff₀ ha, div_le_iff₀ ha]
  constructor <;> linarith only [h₁,h₂]

end L1DR.BSS.Frame
