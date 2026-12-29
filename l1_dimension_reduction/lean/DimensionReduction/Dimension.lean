import DimensionReduction.Representative
import DimensionReduction.Bourgain
import DimensionReduction.Local
import DimensionReduction.Smoothing
import DimensionReduction.SparseCuts

/-! The two constructions share the cut representation, choice of net,
sparsification, and padding. Only the maps built from the net differ. -/

noncomputable section
open Real MeasureTheory
namespace L1DR
open Projection
universe u

/-- Equation (1.1) holds for every n-point subset of real L¹.
The map includes the common rescaling. -/
def Fits (n m : ℕ) (D : ℝ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) (S : Finset (Lp ℝ 1 μ)), S.card = n →
    ∃ F : S → PiLp 1 (fun _ : Fin m => ℝ), ∀ x y : S,
      ‖x.val - y.val‖ ≤ ‖F x - F y‖ ∧ ‖F x - F y‖ ≤ D * ‖x.val - y.val‖

/-- The minimum dimension in §1. The rank and distortion bounds prove attainment. -/
def m₁ (n : ℕ) (D : ℝ) : ℕ := sInf {m : ℕ | Fits.{u} n m D}

def dimension (n k : ℕ) := 36 * (n / k) + rows n

variable {n m k : ℕ} {D : ℝ}

theorem dimension_le (hn : 2 ≤ n) (k : ℕ) :
    (dimension n k : ℝ) ≤ 36 * ((n:ℝ)/k) + 1026 * log n := by
  unfold dimension
  push_cast
  exact add_le_add (mul_le_mul_of_nonneg_left Nat.cast_div_le (by norm_num)) (rows_le hn)

/-- It suffices to lift the embedding of one rank net using only the
additional projection rows. Enumerate the input first to avoid imposing
any universe restriction on the measure space. -/
private theorem of_net (hk : 2 ≤ k) (hkn : k ≤ n)
    (lift : ∀ {X I : Type} [MetricSpace X] [Fintype X] [Fintype I],
      2 ≤ Fintype.card X → Cuts X I → ∀ (R : Rank X k) {s : Finset X} (rep : X → s),
      (∀ x, dist x (rep x : X) ≤ 2 * R.r x) →
      ∀ {J : Type} [Fintype J] (f : s → Target.L1 J),
        (∀ i j, dist i j ≤ dist (f i) (f j) ∧ dist (f i) (f j) ≤ 2 * dist i j) →
        ∃ F : X → Fin (Fintype.card J + rows (Fintype.card X)) → ℝ, EmbedsWith F D) :
    Fits.{u} n (dimension n k) D := by
  classical
  intro Ω _ μ S hs
  let e := S.equivFinOfCardEq hs
  let v := fun i : Fin n => (e.symm i).val
  let _ : MetricSpace (Fin n) := MetricSpace.induced v
    (Subtype.val_injective.comp e.symm.injective) inferInstance
  have hv : Isometry v := Isometry.of_dist_eq fun _ _ => rfl
  let C := cutsOfL1 v hv
  have hn : k ≤ Fintype.card (Fin n) := by simpa using hkn
  obtain ⟨R⟩ := Rank.exists_rank hk hn
  obtain ⟨s,hsize,rep,hrep⟩ := R.net
  obtain ⟨t,ht,f,hf⟩ := (C.restrict s).sparse
  let g : s → Target.L1 t := fun x => WithLp.toLp 1 (f x)
  have hg (i j : s) : dist i j ≤ dist (g i) (g j) ∧ dist (g i) (g j) ≤ 2 * dist i j := by
    rw [Target.dist_l1]
    exact hf i j
  obtain ⟨F,hF⟩ := lift (hk.trans hn) C R rep hrep g hg
  have hcard : s.card ≤ n / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hsize)
  have ht' : t.card ≤ 36 * (n / k) := ht.trans (Nat.mul_le_mul_left _ (by simpa using hcard))
  obtain ⟨G,hG⟩ := hF.pad_to (m := dimension n k) (by simpa [dimension] using ht')
  refine ⟨fun x => WithLp.toLp 1 (G (e x)), fun x y => ?_⟩
  rw [← dist_eq_norm (WithLp.toLp 1 _), Target.dist_l1]
  have hp := hG (e x) (e y)
  rw [← hv.dist_eq, dist_eq_norm] at hp
  simpa only [v, Equiv.symm_apply_apply] using hp

/-- Distortion constant in Proposition 1.3. -/
def C₁ : ℝ := 13824
/-- The constant C of Theorem 1.1 and Corollary 1.2. -/
def C₂ : ℝ := 500012 * localConstant

theorem C₁_ge_two : 2 ≤ C₁ := by norm_num [C₁]
theorem C₂_ge_two : 2 ≤ C₂ := by norm_num [C₂, localConstant, scaleFactor]

theorem C₁_pos : 0 < C₁ := lt_of_lt_of_le (by norm_num) C₁_ge_two
theorem C₂_pos : 0 < C₂ := lt_of_lt_of_le (by norm_num) C₂_ge_two

/-- Proposition 1.3 (§2.3). Here both CMM estimates apply directly at rank k. -/
theorem construction_I (hk : 2 ≤ k) (hn : k ≤ n) :
    Fits.{u} n (dimension n k) (C₁ * log k) := by
  classical
  apply of_net hk hn
  intro X I _ _ _ hx _ R s rep hrep J _ f hf
  obtain ⟨u,hu⟩ := CMM.long R hk rep hrep f hf (by norm_num)
  obtain ⟨h,hh⟩ := CMM.short R hk
  obtain ⟨F,hF⟩ := combine hx R.r u h (by norm_num : (1:ℝ) ≤ 7*2+2)
    (by positivity : (0:ℝ) ≤ 20 * CMM.levels k) hu hh
  exact ⟨F,hF.weaken (by unfold C₁; linarith [CMM.levels_le hk])⟩

/-- Theorem 1.1 (§2.4). One local Hilbert map is used for smoothing the
representative labels and for recovering the truncated distances. -/
theorem construction_II (hk : 2 ≤ k) (hn : k ≤ n) :
    Fits.{u} n (dimension n k) (C₂ * √(log k)) := by
  classical
  apply of_net hk hn
  intro X I _ _ _ hx C R s rep hrep J _ f hf
  obtain ⟨p,h,hh⟩ := R.local_hilbert hk C
  obtain ⟨F,hF⟩ := extend_net hx R.radii (one_le_local hk) hh rep hrep (by norm_num) f hf
  exact ⟨F,hF.weaken (by unfold C₂; linarith)⟩

end L1DR
