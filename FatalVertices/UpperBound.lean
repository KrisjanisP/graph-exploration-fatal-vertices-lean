import FatalVertices.LowerBound
import FatalVertices.Realise

/-!
# The upper bounds

For every randomised strategy there is an instance among those of `Realise` on which the walker
gets to the end of the last correct corridor with probability at most
`2 ^ (-D) + P (2 L - 1) / L ^ 2` (`exists_choice`). This gives upper bounds for the values `V_n`
and `W_n`, which tend to `2 ^ (-D)`.
-/

open MeasureTheory Finset
open scoped Classical

namespace FatalVertices

variable {D L n : ℕ}

/-! ### The number of the positions -/

/-- The positions as a sum. -/
def posEquiv : Pos D L ≃ Option (Fin D × Bool × Fin (L + 1)) where
  toFun
    | .src => none
    | .cor i a h => some (i, a, h)
  invFun
    | none => .src
    | some (i, a, h) => .cor i a h
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | ⟨i, a, h⟩) <;> rfl

theorem card_pos : Fintype.card (Pos D L) = 1 + 2 * D * (L + 1) := by
  rw [Fintype.card_congr posEquiv, Fintype.card_option, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]
  ring

theorem exists_labelling {s₀ t₀ : Fin n} (hne : s₀ ≠ t₀) (hn : 2 + 2 * D * (L + 1) ≤ n) :
    Nonempty (Labelling D L s₀ t₀) := by
  have h : Fintype.card (Fin D × Bool × Fin (L + 1)) ≤
      Fintype.card {x : Fin n // x ≠ s₀ ∧ x ≠ t₀} := by
    have h₁ : (univ.filter fun x : Fin n => x ≠ s₀ ∧ x ≠ t₀) = (univ.erase s₀).erase t₀ := by
      ext x; simp [and_comm]
    rw [Fintype.card_subtype, h₁, card_erase_of_mem (by simp [hne.symm]),
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]
    have : D * (2 * (L + 1)) = 2 * D * (L + 1) := by ring
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le h
  refine ⟨⟨⟨fun p => match p with
    | .src => s₀
    | .cor i a h => (g (i, a, h)).1, ?_⟩, rfl, ?_⟩⟩
  · rintro (_ | ⟨i, a, h⟩) (_ | ⟨j, b, k⟩) e
    · rfl
    · exact absurd e.symm (g (j, b, k)).2.1
    · exact absurd e (g (i, a, h)).2.1
    · have := g.injective (Subtype.ext e)
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl, rfl⟩ := this
      rfl
  · rintro (_ | ⟨i, a, h⟩)
    · exact hne
    · exact (g (i, a, h)).2.2

/-! ### The choice of the instance -/

/-- **Yao's principle.** The instances `I ω` have the weights `w ω`. If every deterministic strategy
visits `x ω` on instances of total weight at most `a` times the sum of all weights, then for every
randomised strategy there is an instance `I ω` on which it visits `x ω` with probability at most
`a`. -/
theorem exists_visitProb_le {Ω : Type*} [Fintype Ω] (I : Ω → Instance n) (x : Ω → Fin n)
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hpos : 0 < ∑ ω, w ω) {a : ℝ}
    (h : ∀ σ : Strategy, ∑ ω, w ω * (if x ω ∈ (I ω).visited σ then 1 else 0) ≤ a * ∑ ω, w ω)
    (μ : RandomStrategy) : ∃ ω, (I ω).visitProb μ (x ω) ≤ a := by
  have hsum : ∑ ω, w ω * (I ω).visitProb μ (x ω) ≤ a * ∑ ω, w ω := by
    have e : ∑ ω, w ω * (I ω).visitProb μ (x ω) = ∫ σ, ∑ ω,
        w ω * Set.indicator {σ : Strategy | x ω ∈ (I ω).visited σ} (1 : Strategy → ℝ) σ
          ∂(μ : Measure Strategy) := by
      rw [integral_finsetSum _ fun ω _ => ((I ω).integrable_visited μ (x ω)).const_mul _]
      refine sum_congr rfl fun ω _ => ?_
      rw [integral_const_mul, integral_indicator_one ((I ω).measurableSet_visited (x ω))]
      rfl
    have h' : ∀ σ : Strategy, ∑ ω,
        w ω * Set.indicator {σ : Strategy | x ω ∈ (I ω).visited σ} (1 : Strategy → ℝ) σ ≤
          a * ∑ ω, w ω := by
      intro σ
      simpa only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply] using h σ
    rw [e]
    refine (integral_mono (integrable_finsetSum _ fun ω _ =>
      ((I ω).integrable_visited μ (x ω)).const_mul _) (integrable_const _) h').trans (le_of_eq ?_)
    rw [integral_const, probReal_univ, one_smul]
  by_contra hc
  push Not at hc
  obtain ⟨ω₀, -, h₀⟩ := (sum_pos_iff_of_nonneg fun ω _ => hw ω).mp hpos
  have hlt : ∑ ω, w ω * a < ∑ ω, w ω * (I ω).visitProb μ (x ω) :=
    sum_lt_sum (fun ω _ => mul_le_mul_of_nonneg_left (hc ω).le (hw ω))
      ⟨ω₀, mem_univ _, mul_lt_mul_of_pos_left (hc ω₀) h₀⟩
  rw [← sum_mul, mul_comm] at hlt
  linarith

/-- The end of the last correct corridor. -/
def endPos (hD : 0 < D) (β : Fin D → Bool) (ℓ : Fin D → Bool → Fin L) : Pos D L :=
  .cor ⟨D - 1, by omega⟩ (β ⟨D - 1, by omega⟩) (ℓ ⟨D - 1, by omega⟩ (β ⟨D - 1, by omega⟩)).succ

theorem isEnd_endPos (hD : 0 < D) (β : Fin D → Bool) (ℓ : Fin D → Bool → Fin L) :
    IsEnd β ℓ (endPos hD β ℓ) :=
  ⟨by simp only; omega, rfl, by simp⟩

/-- The bound for the probability of passing all forks. -/
noncomputable def passBound (ρ : Fin D → Fin D) (L : ℕ) : ℝ :=
  (2 ^ D)⁻¹ + (pairs ρ univ).card * ((2 * L - 1) / L ^ 2)

/-- For every randomised strategy there is an instance on which it gets to the end of the last
correct corridor with probability at most `passBound ρ L`. -/
theorem exists_choice {s₀ t₀ : Fin n} (hs : (s₀ : ℕ) = 0) (hne : s₀ ≠ t₀) (hD : 0 < D) (hL : 0 < L)
    (hn : 2 + 2 * D * (L + 1) ≤ n) {ρ : Fin D → Fin D} (hρ : ∀ i, ρ (ρ i) = ρ i)
    (μ : RandomStrategy) : ∃ (β : Fin D → Bool) (ℓ : Fin D → Bool → Fin L)
      (f : Labelling D L s₀ t₀),
      (realise β ℓ ρ f hD hs).visitProb μ (f.1 (endPos hD β ℓ)) ≤ passBound ρ L := by
  have := exists_labelling hne hn
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  let I : Sample D L s₀ t₀ → Instance n := fun ω => realise ω.1 ω.2.1 ρ ω.2.2 hD hs
  let x : Sample D L s₀ t₀ → Fin n := fun ω => ω.2.2.1 (endPos hD ω.1 ω.2.1)
  have h : ∀ σ : Strategy, ∑ ω, (1 : ℝ) * (if x ω ∈ (I ω).visited σ then 1 else 0) ≤
      passBound ρ L * ∑ _ω : Sample D L s₀ t₀, 1 := by
    intro σ
    simp only [one_mul, sum_boole, sum_const, card_univ, nsmul_eq_mul, mul_one]
    refine ((Nat.cast_le (α := ℝ)).mpr (card_le_card fun ω hω => ?_)).trans
      (card_passes_le hL ρ hρ (σ.policy n))
    simp only [mem_filter, mem_univ, true_and] at hω ⊢
    exact passes_of_visited hρ (isEnd_endPos hD _ _) hω
  obtain ⟨ω, hω⟩ := exists_visitProb_le I x (fun _ => zero_le_one)
    (sum_pos (fun _ _ => zero_lt_one) univ_nonempty) h μ
  exact ⟨ω.1, ω.2.1, ω.2.2, hω⟩

end FatalVertices
