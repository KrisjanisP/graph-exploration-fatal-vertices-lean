import FatalVertices.Model

/-!
# Random processes that are driven by fair coins

The randomised strategy uses independent fair coins `ω 0, ω 1, …`. A process with countably many
states makes its step `k` depending on the coin `ω k`. If a function of the state does not decrease
on average in every step, then its expected value after `k` steps is at least its value at the
beginning (`le_integral_process`). The proof exchanges the two sides of one coin.
-/

open MeasureTheory
open scoped Classical ENNReal

namespace FatalVertices

/-- The coin `k` is turned over. -/
def flip (k : ℕ) (ω : ℕ → Bool) : ℕ → Bool := fun i => (if i = k then not else id) (ω i)

theorem coin_map_not : coin.map not = coin := by
  have h : Measurable not := measurable_of_countable _
  have h₁ : (Measure.dirac true).map not = Measure.dirac false := Measure.map_dirac' h true
  have h₂ : (Measure.dirac false).map not = Measure.dirac true := Measure.map_dirac' h false
  rw [coin, Measure.map_add _ _ h, Measure.map_smul _ h.aemeasurable,
    Measure.map_smul _ h.aemeasurable, h₁, h₂, add_comm]

theorem measurable_flip (k : ℕ) : Measurable (flip k) := by
  refine Measurable.of_eval fun i => ?_
  exact (measurable_of_countable _).comp (measurable_pi_apply i)

theorem coins_map_flip (k : ℕ) : coins.map (flip k) = coins := by
  unfold coins flip
  rw [Measure.infinitePi_map_pi _ (f := fun i => if i = k then not else id)
    fun i => measurable_of_countable _]
  congr 1
  funext i
  split_ifs
  · exact coin_map_not
  · exact Measure.map_id

section Process

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {f : Bool → S → S} {s₀ : S} {ω : ℕ → Bool} {k : ℕ}

/-- The state after `k` steps. -/
def process (f : Bool → S → S) (s₀ : S) (ω : ℕ → Bool) : ℕ → S
  | 0 => s₀
  | k + 1 => f (ω k) (process f s₀ ω k)

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem process_flip {j : ℕ} (hj : j ≤ k) :
    process f s₀ (flip k ω) j = process f s₀ ω j := by
  induction j with
  | zero => rfl
  | succ j ih =>
      have h : flip k ω j = ω j := by
        have : j ≠ k := by omega
        simp [flip, this]
      rw [process, process, ih (by omega), h]

theorem measurable_process (f : Bool → S → S) (s₀ : S) (k : ℕ) :
    Measurable fun ω => process f s₀ ω k := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
      have h : Measurable fun x : Bool × S => f x.1 x.2 := measurable_of_countable _
      exact h.comp ((measurable_pi_apply k).prodMk ih)

theorem integrable_process (f : Bool → S → S) (s₀ : S) (k : ℕ) {V : S → ℝ} (h₀ : ∀ s, 0 ≤ V s)
    (h₁ : ∀ s, V s ≤ 1) : Integrable (fun ω => V (process f s₀ ω k)) coins := by
  refine Integrable.of_bound (C := 1)
    ((measurable_of_countable V).comp (measurable_process f s₀ k)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h₀ _)]
  exact h₁ _

/-- If `V` does not decrease on average in any step from a state with the property `P`, then the
expected value of `V` after `k` steps is at least its value at the beginning. -/
theorem le_integral_process (P : S → Prop) (hs₀ : P s₀) (hP : ∀ b s, P s → P (f b s))
    {V : S → ℝ} (h₀ : ∀ s, 0 ≤ V s) (h₁ : ∀ s, V s ≤ 1)
    (hV : ∀ s, P s → 2 * V s ≤ V (f true s) + V (f false s)) (k : ℕ) :
    V s₀ ≤ ∫ ω, V (process f s₀ ω k) ∂coins := by
  induction k with
  | zero => simp [process]
  | succ k ih =>
      refine ih.trans ?_
      have hPk : ∀ ω k, P (process f s₀ ω k) := by
        intro ω k
        induction k with
        | zero => exact hs₀
        | succ k ih => exact hP _ _ ih
      have i₀ := integrable_process f s₀ k h₀ h₁
      have i₁ := integrable_process f s₀ (k + 1) h₀ h₁
      have hflip : ∫ ω, V (process f s₀ (flip k ω) (k + 1)) ∂coins =
          ∫ ω, V (process f s₀ ω (k + 1)) ∂coins := by
        conv_rhs => rw [← coins_map_flip k]
        rw [integral_map (measurable_flip k).aemeasurable]
        rw [coins_map_flip k]
        exact i₁.aestronglyMeasurable
      have i₂ : Integrable (fun ω => V (process f s₀ (flip k ω) (k + 1))) coins := by
        refine Integrable.of_bound (C := 1)
          ((measurable_of_countable V).comp
            ((measurable_process f s₀ (k + 1)).comp (measurable_flip k))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (h₀ _)]
        exact h₁ _
      have hsum : ∀ ω, 2 * V (process f s₀ ω k) ≤
          V (process f s₀ ω (k + 1)) + V (process f s₀ (flip k ω) (k + 1)) := by
        intro ω
        have h := hV _ (hPk ω k)
        have hk : flip k ω k = !ω k := by simp [flip]
        rw [process, process, process_flip le_rfl, hk]
        cases ω k with
        | false => simpa [add_comm] using h
        | true => simpa using h
      have := integral_mono (i₀.const_mul 2) (i₁.add i₂) hsum
      rw [integral_const_mul] at this
      simp only [Pi.add_apply] at this
      rw [integral_add i₁ i₂, hflip] at this
      linarith

end Process

end FatalVertices
