import FatalVertices.Main

/-!
# Exponential convergence for bounded degree (Theorem 5.2)

With the biased lengths the corridors can be so long that they contain almost all vertices. This
shows that `V_n - 2 ^ (-Δ c)` decreases exponentially in `n` (`arrival_convergence`), with the
base `1 - 2 ^ (1 - Δ c)`. In Theorem 5.2 of the paper the base is `1 - 2 ^ (1 - Δ)`. For `c = 1`
this is the same number, and for `c ≥ 2` the result of the paper is stronger. For `Δ = 3` and
`c = 1` we also prove the numerical bound of the theorem (`arrival_numerical_bound`).
-/

open Filter Asymptotics

namespace FatalVertices

variable {c Δ L n : ℕ}

/-- The upper bound for corridors of length at most `L + 1`. For `c = 1` it is the bound (A.3) of
the paper. -/
theorem arrivalValue_le_biased (hc : 1 ≤ c) (hΔ : 3 ≤ Δ) (hL : 0 < L)
    (hn : 2 + 2 * (Δ * c) * (L + 1) ≤ n) :
    arrivalValue (MaxDegree Δ) c n ≤ biasedBound (1 - 2 * (1 / 2) ^ (Δ * c)) (Δ * c) L := by
  have h₁ : c ≤ Δ * c := Nat.le_mul_of_pos_left c (by omega)
  have hD : 0 < Δ * c := by omega
  obtain ⟨B⟩ := exists_blocks (M := Δ) hc h₁ le_rfl
  have h₂ : (0 : ℝ) < (1 / 2) ^ (Δ * c) := by positivity
  have h₃ : (1 / 2 : ℝ) ^ (Δ * c) ≤ (1 / 2) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hD
  exact arrivalValue_le B hD hn ((fits_maxDegree hΔ).up B hD)
    (hard_biased B hD hL hn (by linarith) (by linarith) (by linarith))

theorem le_arrivalValue_maxDegree (hΔ : 3 ≤ Δ) (hn : c + 2 ≤ n) :
    (1 / 2 : ℝ) ^ (Δ * c) ≤ arrivalValue (MaxDegree Δ) c n := by
  have : Nonempty (ArrivalInstance (MaxDegree Δ) c n) :=
    ⟨⟨pathInstance (by omega) (by omega), (fits_maxDegree hΔ).path _ _, pathInstance_card_fatal _ _,
      pathInstance_target_safe _ hn, pathInstance_target_ne _ _⟩⟩
  exact le_arrivalValue (fits_maxDegree hΔ).low

/-- **Exponential convergence.** For `c = 1` this is the order of convergence in Theorem 5.2. By
`arrival_optimal` the difference on the left is nonnegative for `n ≥ c + 2`. -/
theorem arrival_convergence (hc : 1 ≤ c) (hΔ : 3 ≤ Δ) :
    (fun n : ℕ => arrivalValue (MaxDegree Δ) c n - (1 / 2) ^ (Δ * c)) =O[atTop]
      fun n : ℕ => (1 - 2 * (1 / 2) ^ (Δ * c) : ℝ) ^ ((n : ℝ) / (2 * (Δ * c))) := by
  obtain ⟨D, hD⟩ : ∃ D, D = Δ * c := ⟨_, rfl⟩
  have hD3 : 3 ≤ D := hD ▸ (hΔ.trans (Nat.le_mul_of_pos_right Δ (by omega)))
  have hcast : ((Δ : ℝ) * c) = D := by rw [hD]; push_cast; ring
  have hbound := fun L n hL hn => arrivalValue_le_biased (L := L) (n := n) hc hΔ hL hn
  have hlow := fun n hn => le_arrivalValue_maxDegree (c := c) (n := n) hΔ hn
  rw [← hD, hcast]
  rw [← hD] at hbound hlow
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = 1 - 2 * (1 / 2) ^ D := ⟨_, rfl⟩
  rw [← hlam]
  rw [← hlam] at hbound
  have h₂ : (0 : ℝ) < (1 / 2) ^ D := by positivity
  have h₃ : (1 / 2 : ℝ) ^ D ≤ (1 / 2) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hD3
  have hl₀ : 0 < lam := by rw [hlam]; norm_num at h₃ ⊢; linarith
  have hl₁ : lam < 1 := by rw [hlam]; linarith
  refine IsBigO.of_bound (lam ^ (-3 : ℝ)) ?_
  filter_upwards [eventually_ge_atTop (4 * D + 2), eventually_ge_atTop (c + 2)] with n hn hn'
  -- the longest corridors for which there are enough vertices
  obtain ⟨q, hq⟩ : ∃ q, q = (n - 2) / (2 * D) := ⟨_, rfl⟩
  have hq2 : 2 ≤ q := by
    rw [hq, Nat.le_div_iff_mul_le (by omega)]; omega
  have hq₁ : 2 * D * q ≤ n - 2 := hq ▸ Nat.mul_div_le _ _
  have hq₂ : n - 2 < 2 * D * (q + 1) := by
    rw [hq]; exact Nat.lt_mul_div_succ _ (by omega)
  have hup := hbound (q - 1) n (by omega) (by rw [Nat.sub_add_cancel (by omega)]; omega)
  have hlo := hlow n hn'
  have hpow : lam ^ (q - 1) < 1 := pow_lt_one₀ hl₀.le hl₁ (by omega)
  have hpow' : lam ^ (q - 1) ≤ lam := by
    simpa using pow_le_pow_of_le_one hl₀.le hl₁.le (show 1 ≤ q - 1 by omega)
  have h₄ : biasedBound lam D (q - 1) ≤ (1 / 2) ^ D + lam ^ (q - 1) := by
    rw [biasedBound, add_le_add_iff_left, div_le_iff₀ (by linarith), mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hexp : (n : ℝ) / (2 * D) + (-3) ≤ ((q - 1 : ℕ) : ℝ) := by
    have hD0 : (0 : ℝ) < 2 * D := by have : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
                                     linarith
    have h₅ : (n : ℝ) < 2 * D * (q + 1) + 2 := by
      exact_mod_cast (by omega : n < 2 * D * (q + 1) + 2)
    have h₆ : (2 : ℝ) ≤ 2 * D := by exact_mod_cast (by omega : 2 ≤ 2 * D)
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h₇ : (n : ℝ) / (2 * D) ≤ q + 1 + 1 := by
      rw [div_le_iff₀ hD0]
      nlinarith
    linarith
  have h₅ : lam ^ (q - 1) ≤ lam ^ (-3 : ℝ) * lam ^ ((n : ℝ) / (2 * D)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hl₀, add_comm]
    exact Real.rpow_le_rpow_of_exponent_ge hl₀ hl₁.le hexp
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity)]
  linarith

/-- **The numerical bound of Theorem 5.2.** -/
theorem arrival_numerical_bound (hn : 296 ≤ n) :
    1 / 8 ≤ arrivalValue (MaxDegree 3) 1 n ∧ arrivalValue (MaxDegree 3) 1 n < 0.125000252 := by
  refine ⟨le_trans (by norm_num) (le_arrivalValue_maxDegree (c := 1) le_rfl (by omega)), ?_⟩
  refine (arrivalValue_le_biased (L := 48) le_rfl le_rfl (by norm_num) (by omega)).trans_lt ?_
  norm_num [biasedBound]

end FatalVertices
