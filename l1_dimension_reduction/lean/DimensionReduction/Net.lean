import DimensionReduction.Basic

/-! Greedy representatives for the final net and for the projection at a
single scale. In the second application the largest balls go first. -/

noncomputable section
open Finset
namespace L1DR

theorem greedy {X : Type} (s : Finset X) (p : X → ℝ) (R : X → X → Prop)
    (hrefl : ∀ x, R x x) (hsymm : ∀ x y, R x y → R y x) :
    ∃ t ⊆ s, (∀ x ∈ t, ∀ y ∈ t, x ≠ y → ¬R x y) ∧
      ∀ x ∈ s, ∃ y ∈ t, R x y ∧ p y ≤ p x := by
  classical
  induction s using strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · exact ⟨∅, by simp⟩
    obtain ⟨a, ha, hmin⟩ := exists_min_image s p hs
    let u := s.filter (fun x => ¬R x a)
    have hu : u ⊂ s :=
      (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨a, ha, by simp [hrefl]⟩
    obtain ⟨t, ht, hd, hc⟩ := ih u hu
    have ht' {x} (hx : x ∈ t) : x ∈ s ∧ ¬R x a := mem_filter.mp (ht hx)
    refine ⟨insert a t, insert_subset ha (fun _ hx => (ht' hx).1), ?_, ?_⟩
    · intro x hx y hy hxy
      rcases mem_insert.mp hx with hxa|hxt <;> rcases mem_insert.mp hy with hya|hyt
      · exact (hxy (hxa.trans hya.symm)).elim
      · subst x; exact fun h => (ht' hyt).2 (hsymm _ _ h)
      · subst y; exact (ht' hxt).2
      · exact hd _ hxt _ hyt hxy
    · intro x hx
      by_cases he : R x a
      · exact ⟨a, mem_insert_self _ _, he, hmin _ hx⟩
      obtain ⟨y, hy, h⟩ := hc x (mem_filter.mpr ⟨hx,he⟩)
      exact ⟨y, mem_insert_of_mem hy, h⟩

variable {X : Type} [MetricSpace X] [Fintype X]

theorem greedy_balls (r p : X → ℝ) (hr : ∀ x, 0 ≤ r x) :
    ∃ t : Finset X, (t : Set X).PairwiseDisjoint (fun x => ball x (r x)) ∧
      ∀ x, ∃ y ∈ t, dist x y ≤ r x + r y ∧ p y ≤ p x := by
  let B := fun x => ball x (r x)
  obtain ⟨t, -, hd, hc⟩ := greedy univ p (fun x y => ¬Disjoint (B x) (B y))
    (fun x => not_disjoint_iff.mpr ⟨x, mem_ball.mpr (by simpa using hr x),
      mem_ball.mpr (by simpa using hr x)⟩)
    (fun _ _ h h' => h h'.symm)
  refine ⟨t, fun x hx y hy hxy => not_not.mp (hd x hx y hy hxy), fun x => ?_⟩
  obtain ⟨y, hy, h, hp⟩ := hc x (mem_univ _)
  obtain ⟨z,hx',hy'⟩ := not_disjoint_iff.mp h
  exact ⟨y, hy, (dist_triangle_right x y z).trans
    (add_le_add (mem_ball.mp hx') (mem_ball.mp hy')), hp⟩

/-- The rank convention counts the center and keeps all ties. -/
structure Rank (X : Type) [MetricSpace X] [Fintype X] (k : ℕ) where
  r : X → ℝ
  pos : ∀ x, 0 < r x
  count : ∀ x t, k ≤ (ball x t).card ↔ r x ≤ t

namespace Rank

variable {k : ℕ}

theorem exists_rank (hk : 2 ≤ k) (hn : k ≤ Fintype.card X) : Nonempty (Rank X k) := by
  classical
  have hex (x : X) : ∃ s : ℝ, 0 < s ∧ ∀ t, k ≤ (ball x t).card ↔ s ≤ t := by
    obtain ⟨z, -, hz⟩ := exists_max_image univ (dist x) ⟨x, mem_univ _⟩
    have hz' : ball x (dist x z) = univ := by
      ext y
      simp [hz y (mem_univ y)]
    let u := univ.filter (fun y => k ≤ (ball x (dist x y)).card)
    have hu : z ∈ u := by simp [u, hz', hn]
    obtain ⟨y, hy, hmin⟩ := exists_min_image u (dist x) ⟨z, hu⟩
    have hy' := (mem_filter.mp hy).2
    refine ⟨dist x y, ?_, fun t => ⟨fun h => ?_, fun h => hy'.trans (card_le_card (ball_mono x h))⟩⟩
    · by_contra! h
      have hs : ball x (dist x y) ⊆ {x} := by
        intro a ha
        exact mem_singleton.mpr (dist_le_zero.mp ((mem_ball.mp ha).trans h)).symm
      have hh := hy'.trans (card_le_card hs)
      rw [card_singleton] at hh
      omega
    · obtain ⟨v,hv,hmax⟩ := exists_max_image (ball x t) (dist x) (card_pos.mp (by omega))
      have hsub : ball x t ⊆ ball x (dist x v) := fun a ha => mem_ball.mpr (hmax a ha)
      exact (hmin v (mem_filter.mpr ⟨mem_univ _, h.trans (card_le_card hsub)⟩)).trans
        (mem_ball.mp hv)
  choose r hp hc using hex
  exact ⟨⟨r,hp,hc⟩⟩

variable (R : Rank X k)

theorem size (x : X) : k ≤ (ball x (R.r x)).card := (R.count x _).mpr le_rfl

theorem lip (x y : X) : R.r x ≤ R.r y + dist x y := by
  rw [← R.count]
  refine (R.size y).trans (card_le_card fun z hz => mem_ball.mpr ?_)
  linarith only [dist_triangle x y z, mem_ball.mp hz]

/-- The density net (2.2) of Chan, Dinitz and Gupta [CDG06]. The product bound
accounts for ties and gives at most ⌊n/k⌋ representatives. -/
theorem net :
    ∃ t : Finset X, t.card * k ≤ Fintype.card X ∧
      ∃ π : X → t, ∀ x, dist x (π x : X) ≤ 2 * R.r x := by
  classical
  obtain ⟨t, hd, hc⟩ := greedy_balls R.r R.r fun x => (R.pos x).le
  refine ⟨t, ?_, ?_⟩
  · calc
      _ = ∑ _ ∈ t, k := by simp
      _ ≤ ∑ x ∈ t, (ball x (R.r x)).card := sum_le_sum fun x _ => R.size x
      _ = _ := (card_biUnion hd).symm
      _ ≤ _ := card_le_univ _
  · choose π hπ he using hc
    exact ⟨fun x => ⟨π x, hπ x⟩, fun x => (he x).1.trans (by linarith [(he x).2])⟩

end Rank

/-- The number of representatives visible from any x is bounded by a local
growth ratio. This is the compression step before the random projection. -/
theorem compress [DecidableEq X] {s : ℝ} (hs : 0 < s) :
    ∃ q : X → X, (∀ x, dist x (q x) ≤ 5*s) ∧
      ∀ x, ((ball x (3*s)).image q).card * (ball x s).card ≤ (ball x (9*s)).card := by
  obtain ⟨t,hd,hc⟩ := greedy_balls (X := X) (fun _ => s)
    (fun x => -((ball x s).card : ℝ)) (fun _ => hs.le)
  choose c hct hc using hc
  have hm (z : X) := exists_max_image (ball z (3*s)) (fun x => (ball x s).card)
    (ball_nonempty z (by positivity))
  choose m hm hm' using hm
  let q z := c (m z)
  have hq (z : X) : dist z (q z) ≤ 5*s := by
    dsimp [q]
    linarith only [dist_triangle z (m z) (c (m z)), (hc (m z)).1, mem_ball.mp (hm z)]
  refine ⟨q, hq, fun x => ?_⟩
  let U := (ball x (3*s)).image q
  have hsub : U ⊆ t := by
    intro a ha
    obtain ⟨z, -, rfl⟩ := mem_image.mp ha
    exact hct _
  have hdis : (U : Set X).PairwiseDisjoint (fun a => ball a s) :=
    fun _ ha _ hb hab => hd (hsub ha) (hsub hb) hab
  calc
    _ = ∑ _ ∈ U, (ball x s).card := by simp [U]
    _ ≤ ∑ a ∈ U, (ball a s).card := by
      refine sum_le_sum fun a ha => ?_
      obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
      refine (hm' z x (mem_ball.mpr (by rw [dist_comm]; exact mem_ball.mp hz))).trans ?_
      exact_mod_cast neg_le_neg_iff.mp (hc (m z)).2
    _ = (U.biUnion (fun a => ball a s)).card := (card_biUnion hdis).symm
    _ ≤ _ := by
      apply card_le_card
      intro b hb
      obtain ⟨a,ha,hb⟩ := mem_biUnion.mp hb
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
      apply mem_ball.mpr
      linarith only [dist_triangle x z b, dist_triangle z (q z) b,
        mem_ball.mp hz, hq z, mem_ball.mp hb]

end L1DR
