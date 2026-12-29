import DimensionReduction.PowerWeights
import DimensionReduction.Combine

/-! Construction I, long distances. We average the representative labels
in the same target space. The error is independent of the rank, while the
Lipschitz bound involves just one logarithm. -/

noncomputable section
open Real Finset
namespace L1DR.CMM

variable {X : Type} [MetricSpace X] [Fintype X] {k : ℕ}
  {s : Finset X} {T : ℝ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def blend (w : X → ℝ) (g : X → V) := ∑ z, w z • g z

omit [MetricSpace X] in
theorem blend_le (w : X → ℝ) (g : X → V) :
    ‖blend w g‖ ≤ ∑ z, |w z| * ‖g z‖ := by
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_smul, Real.norm_eq_abs]

omit [MetricSpace X] in
theorem blend_err (w : X → ℝ) (g : X → V) (hw : ∑ z, w z = 1) (v : V) :
    dist (blend w g) v ≤ ∑ z, |w z| * dist (g z) v := by
  have he : blend w g - v = blend w (fun z => g z - v) := by
    simp only [blend, smul_sub, sum_sub_distrib, ← sum_smul, hw, one_smul]
  simp only [dist_eq_norm, he]
  exact blend_le w (fun z => g z - v)

omit [MetricSpace X] in
theorem blend_diff (w p : X → ℝ) (g : X → V) (hw : ∑ z, w z = 1)
    (hp : ∑ z, p z = 1) (v : V) :
    dist (blend w g) (blend p g) ≤ ∑ z, |w z - p z| * dist (g z) v := by
  have he : blend w g - blend p g =
      blend (fun z => w z - p z) (fun z => g z - v) := by
    simp only [blend, sub_smul, smul_sub, sum_sub_distrib, ← sum_smul, hw, hp]
    abel
  simp only [dist_eq_norm, he]
  exact blend_le (fun z => w z - p z) (fun z => g z - v)

theorem close_rep (R : Rank X k) (rep : X → s)
    (hrep : ∀ x, dist x (rep x : X) ≤ 2 * R.r x) {x z : X} (h : law R x z ≠ 0) :
    dist x (rep z : X) ≤ 5 * R.r x := by
  linarith only [law_supp R h, R.lip z x, dist_comm z x, hrep z,
    dist_triangle x z (rep z : X)]

/-- The long-distance input (2.7) in §2.3, cf. [CMM10, Lemma 2.8].
Averaging the given representative labels gives the same additive loss 7T+2. -/
theorem long (R : Rank X k) (hk : 2 ≤ k) (rep : X → s)
    (hrep : ∀ x, dist x (rep x : X) ≤ 2 * R.r x) (f : s → V)
    (hf : ∀ i j, dist i j ≤ dist (f i) (f j) ∧ dist (f i) (f j) ≤ T * dist i j) (hT : 1 ≤ T) :
    ∃ u : X → V, ∀ x y,
      dist x y - (7*T+2)*(R.r x + R.r y) ≤ dist (u x) (u y) ∧
      dist (u x) (u y) ≤ 672 * T * levels k * dist x y := by
  let g := fun x => f (rep x)
  let u := fun x => blend (law R x) g
  have hT' : 0 ≤ T := by linarith
  have hbase (x z : X) : dist (g z) (g x) ≤ T * dist (rep z : X) (rep x : X) :=
    (hf (rep z) (rep x)).2
  have he (x) : dist (u x) (g x) ≤ 7*T * R.r x := by
    refine (blend_err _ g (law_sum R x) (g x)).trans ?_
    calc
      _ ≤ ∑ z, law R x z * (7*T * R.r x) := by
        refine sum_le_sum fun z _ => ?_
        rw [abs_of_nonneg (law_nonneg R x z)]
        by_cases hz : law R x z = 0
        · simp [hz]
        refine mul_le_mul_of_nonneg_left ((hbase x z).trans ?_) (law_nonneg R x z)
        have h : dist (rep z : X) (rep x : X) ≤ 7 * R.r x := by
          linarith only [close_rep R rep hrep hz, hrep x,
            dist_triangle_left (rep z : X) (rep x : X) x]
        exact (mul_le_mul_of_nonneg_left h hT').trans_eq (by ring)
      _ = _ := by rw [← sum_mul, law_sum, one_mul]
  refine ⟨u, fun x y => ?_⟩
  have hn : dist x y - 2*(R.r x + R.r y) ≤ dist (g x) (g y) ∧
      dist (g x) (g y) ≤ T * (dist x y + 2*(R.r x + R.r y)) :=
    net_metric rep hrep f hf hT x y
  constructor
  · linarith only [hn.1, he x, he y, dist_triangle4_left (u x) (u y) (g x) (g y)]
  have hdist : 0 ≤ dist x y := dist_nonneg
  by_cases hd : 4 * dist x y ≤ R.r x + R.r y
  · refine (blend_diff _ _ g (law_sum R x) (law_sum R y) (g x)).trans ?_
    calc
      _ ≤ ∑ z, |law R x z - law R y z| * (7*T * (R.r x + R.r y)) := by
        refine sum_le_sum fun z _ => ?_
        by_cases hz : law R x z = 0 ∧ law R y z = 0
        · simp [hz.1, hz.2]
        have h : dist (rep z : X) (rep x : X) ≤ 7 * (R.r x + R.r y) := by
          have ht := dist_triangle_left (rep z : X) (rep x : X) x
          rcases not_and_or.mp hz with h|h
          · linarith only [ht, close_rep R rep hrep h, hrep x, R.pos y]
          · linarith only [ht, close_rep R rep hrep h, hrep x, R.pos x, R.pos y, hd,
              dist_triangle x y (rep z : X)]
        exact mul_le_mul_of_nonneg_left ((hbase x z).trans
          ((mul_le_mul_of_nonneg_left h hT').trans_eq (by ring))) (abs_nonneg _)
      _ = 7*T * ((R.r x + R.r y) * taxi (law R x) (law R y)) := by
        rw [← sum_mul, taxi]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (law_lip R hk x y hd)
          (by positivity : 0 ≤ 7*T)).trans_eq (by ring)
  · have h : (1:ℝ) ≤ levels k := by exact_mod_cast levels_pos k
    linarith only [hn.2, he x, he y, dist_triangle4_right (u x) (u y) (g x) (g y),
      mul_le_mul_of_nonneg_left (le_of_not_ge hd) hT',
      mul_le_mul_of_nonneg_right h (mul_nonneg hT' hdist), mul_nonneg hT' hdist]

end L1DR.CMM
