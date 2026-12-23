import FatalVertices.Geometric
import FatalVertices.UpperBound

/-!
# Random instances with biased lengths

We use the geometric distribution of Lemma A.2 for the lengths of the wrong corridors, and we
average over the labels. For every randomised strategy there is an instance on which the walker
gets to the end of the last correct corridor with probability at most
`2 ^ (-D) + (1 - λ) λ ^ L / (1 - λ ^ L)`, for every `λ` with `1 - 2 ^ (1 - D) ≤ λ < 1`
(`exists_choice_biased`).
-/

open MeasureTheory Finset
open scoped Classical

namespace FatalVertices

variable {D L n : ℕ} {lam : ℝ}

/-! ### The geometric distribution -/

/-- The probability that the last inner vertex of a wrong corridor has the index `x < L`. -/
noncomputable def geo (lam : ℝ) (L x : ℕ) : ℝ := (1 - lam) * lam ^ (L - 1 - x) / (1 - lam ^ L)

theorem geo_weights (hL : 0 < L) (h₀ : 0 ≤ lam) (h₁ : lam < 1) (h : 1 - lam ≤ 2 * (1 / 2) ^ D) :
    Shape.Weights (geo lam L) lam D L := by
  have hpos : 0 < 1 - lam ^ L := sub_pos.mpr (pow_lt_one₀ h₀ h₁ hL.ne')
  refine ⟨fun x => div_nonneg (mul_nonneg (by linarith) (by positivity)) hpos.le, ?_, ?_, ?_, h₀,
    h₁.le, h⟩
  · rw [Fin.sum_univ_eq_sum_range (fun x => geo lam L x) L]
    simp only [geo]
    rw [← sum_div, ← mul_sum, sum_range_reflect (fun j => lam ^ j) L, mul_neg_geom_sum,
      div_self hpos.ne']
  · intro x hx
    rw [geo, geo, show L - 1 - x = (L - 1 - (x + 1)) + 1 by omega, pow_succ]
    ring
  · have : lam ^ L = lam * lam ^ (L - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [geo, geo, Nat.sub_self, pow_zero, Nat.sub_zero]
    field_simp
    rw [this]
    ring

/-- The bound for the probability of passing all forks. -/
noncomputable def biasedBound (lam : ℝ) (D L : ℕ) : ℝ :=
  (1 / 2) ^ D + (1 - lam) * lam ^ L / (1 - lam ^ L)

theorem biasedBound_eq (hL : 0 < L) : (1 / 2) ^ D + lam * geo lam L 0 = biasedBound lam D L := by
  have : lam ^ L = lam * lam ^ (L - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [biasedBound, geo, Nat.sub_zero, this]
  ring

/-! ### The average over the labels -/

variable {X : Type*} [Fintype X] {s₀ t₀ : X}

/-- If a repeat counts as a success, then blocks with a common fatal vertex are not easier than
separate fatal vertices. -/
theorem card_succeeds_mergeAll (β : Fin D → Bool) (ℓ : Fin D → Bool → Fin L) (rep : Fin D → Fin D)
    (hrep : ∀ i, rep (rep i) = rep i) (σ : Policy X) (S : Finset (Fin D)) :
    (univ.filter fun f : Labelling D L s₀ t₀ =>
        Succeeds β ℓ (mergeAll rep S) (pull f.1 σ)).card ≤
      (univ.filter fun f : Labelling D L s₀ t₀ => Succeeds β ℓ id (pull f.1 σ)).card := by
  induction S using Finset.induction_on with
  | empty =>
      have : mergeAll rep ∅ = id := by funext i; simp [mergeAll]
      rw [this]
  | @insert j S hj ih =>
      rcases mergeAll_insert rep hrep hj with ⟨h, -⟩ | ⟨J, hjJ, hJ, hJ', h, -⟩
      · rw [h]; exact ih
      · rw [h]; exact (card_succeeds_merge hJ hJ' hjJ σ).trans ih

/-- The upper bound for a deterministic strategy, averaged over the shapes and the labels. -/
theorem sum_passes_le (hL : 0 < L) (hD : 0 < D) (h₀ : 0 ≤ lam) (h₁ : lam < 1)
    (h : 1 - lam ≤ 2 * (1 / 2) ^ D) (rep : Fin D → Fin D) (hrep : ∀ i, rep (rep i) = rep i)
    (σ : Policy X) :
    ∑ ω : Shape D L, (∏ i, geo lam L (ω i).2 / 2) * (univ.filter fun f : Labelling D L s₀ t₀ =>
        Passes ω.bit ω.len rep (pull f.1 σ)).card ≤
      biasedBound lam D L * Fintype.card (Labelling D L s₀ t₀) := by
  have hw := geo_weights hL h₀ h₁ h
  have hm : mergeAll rep univ = rep := by funext i; simp [mergeAll]
  calc _ ≤ ∑ ω : Shape D L, (∏ i, geo lam L (ω i).2 / 2) *
          ((univ.filter fun f : Labelling D L s₀ t₀ =>
            Succeeds ω.bit ω.len id (pull f.1 σ)).card : ℝ) := by
        refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (Shape.weight_nonneg hw ω)
        have := card_succeeds_mergeAll (s₀ := s₀) (t₀ := t₀) ω.bit ω.len rep hrep σ univ
        rw [hm] at this
        refine Nat.cast_le.mpr ((card_le_card fun f hf => ?_).trans this)
        simp only [mem_filter, mem_univ, true_and] at hf ⊢
        exact hf.succeeds
    _ = ∑ f : Labelling D L s₀ t₀, Shape.prob (geo lam L) fun ω : Shape D L =>
          Succeeds ω.bit ω.len id (pull f.1 σ) := by
        simp only [Shape.prob]
        rw [sum_comm]
        refine sum_congr rfl fun ω _ => ?_
        rw [card_filter]
        push_cast
        rw [mul_sum]
        exact sum_congr rfl fun f _ => by split_ifs <;> simp
    _ ≤ ∑ _f : Labelling D L s₀ t₀, biasedBound lam D L := by
        refine sum_le_sum fun f _ => ?_
        rw [← biasedBound_eq hL]
        exact Shape.prob_succeeds_le hw hD _
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

/-- For every randomised strategy there is an instance on which it gets to the end of the last
correct corridor with probability at most `biasedBound lam D L`. -/
theorem exists_choice_biased {s₀ t₀ : Fin n} (hs : (s₀ : ℕ) = 0) (hne : s₀ ≠ t₀) (hD : 0 < D)
    (hL : 0 < L) (hn : 2 + 2 * D * (L + 1) ≤ n) {ρ : Fin D → Fin D} (hρ : ∀ i, ρ (ρ i) = ρ i)
    (h₀ : 0 ≤ lam) (h₁ : lam < 1) (h : 1 - lam ≤ 2 * (1 / 2) ^ D) (μ : RandomStrategy) :
    ∃ (β : Fin D → Bool) (ℓ : Fin D → Bool → Fin L) (f : Labelling D L s₀ t₀),
      (realise β ℓ ρ f hD hs).visitProb μ (f.1 (endPos hD β ℓ)) ≤ biasedBound lam D L := by
  have := exists_labelling hne hn
  have hw := geo_weights hL h₀ h₁ h
  let w : Shape D L × Labelling D L s₀ t₀ → ℝ := fun ω => ∏ i, geo lam L (ω.1 i).2 / 2
  have hwsum : ∑ ω, w ω = Fintype.card (Labelling D L s₀ t₀) := by
    have := Shape.prob_true (D := D) hw
    simp only [Shape.prob, ite_true] at this
    simp only [w, Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, this,
      mul_one]
  let I : Shape D L × Labelling D L s₀ t₀ → Instance n := fun ω =>
    realise ω.1.bit ω.1.len ρ ω.2 hD hs
  let x : Shape D L × Labelling D L s₀ t₀ → Fin n := fun ω => ω.2.1 (endPos hD ω.1.bit ω.1.len)
  have h' : ∀ σ : Strategy, ∑ ω, w ω * (if x ω ∈ (I ω).visited σ then 1 else 0) ≤
      biasedBound lam D L * ∑ ω, w ω := by
    intro σ
    rw [hwsum]
    refine le_trans ?_ (sum_passes_le hL hD h₀ h₁ h ρ hρ (σ.policy n))
    rw [Fintype.sum_prod_type]
    refine sum_le_sum fun ω _ => ?_
    rw [card_filter]
    push_cast
    rw [mul_sum]
    refine sum_le_sum fun f _ => mul_le_mul_of_nonneg_left ?_ (Shape.weight_nonneg hw ω)
    by_cases hx : x (ω, f) ∈ (I (ω, f)).visited σ
    · rw [ite_eq_left hx, ite_eq_left (passes_of_visited hρ (isEnd_endPos hD _ _) hx)]
    · rw [ite_eq_right hx]; split_ifs <;> norm_num
  obtain ⟨ω, hω⟩ := exists_visitProb_le I x (fun ω => Shape.weight_nonneg hw ω.1)
    (by rw [hwsum]; exact_mod_cast Fintype.card_pos) h' μ
  exact ⟨_, _, _, hω⟩

end FatalVertices
