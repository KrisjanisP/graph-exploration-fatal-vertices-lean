import FatalVertices.Blocks
import FatalVertices.Biased
import FatalVertices.PathInstance

/-!
# The values `V_n` and `W_n`

We combine the lower and the upper bounds for a class of graphs. The conditions on the class are
collected in the structure `Fits`.
-/

open MeasureTheory Filter Topology
open scoped Classical

namespace FatalVertices

variable {𝒞 : GraphClass} {c D M n L : ℕ}

instance : Nonempty RandomStrategy := ⟨dfs⟩

theorem half_pow_eq (D : ℕ) : ((2 : ℝ) ^ D)⁻¹ = (1 / 2) ^ D := by rw [one_div, inv_pow]

theorem half_pow_le {d D : ℕ} (h : d ≤ D) : (1 / 2 : ℝ) ^ D ≤ (1 / 2) ^ d :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

/-! ### Lower bounds -/

theorem bddBelow_arrival (μ : RandomStrategy) : BddBelow (Set.range
    fun I : ArrivalInstance 𝒞 c n => I.1.visitProb μ I.1.target) :=
  ⟨0, by rintro _ ⟨I, rfl⟩; exact I.1.visitProb_nonneg _ _⟩

theorem bddAbove_arrival [Nonempty (ArrivalInstance 𝒞 c n)] : BddAbove (Set.range
    fun μ : RandomStrategy => ⨅ I : ArrivalInstance 𝒞 c n, I.1.visitProb μ I.1.target) := by
  obtain ⟨I⟩ := ‹Nonempty (ArrivalInstance 𝒞 c n)›
  refine ⟨1, ?_⟩
  rintro _ ⟨μ, rfl⟩
  exact (ciInf_le (bddBelow_arrival μ) I).trans (I.1.visitProb_le_one _ _)

theorem le_arrivalValue [Nonempty (ArrivalInstance 𝒞 c n)]
    (h : ∀ I : Instance n, 𝒞 n I.graph → I.fatal.card = c → I.boundary ≤ D) :
    (1 / 2 : ℝ) ^ D ≤ arrivalValue 𝒞 c n :=
  le_ciSup_of_le bddAbove_arrival dfs (le_ciInf fun I =>
    (half_pow_le (h I.1 I.2.1 I.2.2.1)).trans (I.1.le_visitProb I.2.2.2.1))

theorem Instance.score_nonneg (I : Instance n) (μ : RandomStrategy) : 0 ≤ I.score μ := by
  rw [score_eq]
  exact div_nonneg (Finset.sum_nonneg fun v _ => I.visitProb_nonneg μ v) (Nat.cast_nonneg _)

theorem Instance.score_le_one (I : Instance n) (μ : RandomStrategy) : I.score μ ≤ 1 := by
  have hK : (0 : ℝ) < I.safe.card := by exact_mod_cast I.card_safe_pos
  rw [score_eq, div_le_one hK]
  refine (Finset.sum_le_card_nsmul _ _ 1 fun v _ => I.visitProb_le_one μ v).trans (by simp)

theorem bddBelow_coverage (μ : RandomStrategy) : BddBelow (Set.range
    fun I : CoverageInstance 𝒞 c n => I.1.score μ) :=
  ⟨0, by rintro _ ⟨I, rfl⟩; exact I.1.score_nonneg μ⟩

theorem bddAbove_coverage [Nonempty (CoverageInstance 𝒞 c n)] : BddAbove (Set.range
    fun μ : RandomStrategy => ⨅ I : CoverageInstance 𝒞 c n, I.1.score μ) := by
  obtain ⟨I⟩ := ‹Nonempty (CoverageInstance 𝒞 c n)›
  refine ⟨1, ?_⟩
  rintro _ ⟨μ, rfl⟩
  exact (ciInf_le (bddBelow_coverage μ) I).trans (I.1.score_le_one μ)

theorem le_coverageValue [Nonempty (CoverageInstance 𝒞 c n)] (hn : c + 1 ≤ n)
    (h : ∀ I : Instance n, 𝒞 n I.graph → I.fatal.card = c → I.boundary ≤ D) :
    (1 / 2 : ℝ) ^ D + (1 - (1 / 2) ^ D) / (n - c) ≤ coverageValue 𝒞 c n := by
  refine le_ciSup_of_le bddAbove_coverage dfs (le_ciInf fun I => le_trans ?_ I.1.le_score)
  have hd := half_pow_le (h I.1 I.2.1 I.2.2)
  have h₁ : (1 / 2 : ℝ) ^ I.1.boundary ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hK : (1 : ℝ) ≤ I.1.safe.card := by exact_mod_cast I.1.card_safe_pos
  have hK' : (I.1.safe.card : ℝ) ≤ n - c := by
    have := I.1.card_safe_le
    rw [I.2.2] at this
    rw [← Nat.cast_sub (by omega)]
    exact_mod_cast this
  generalize (1 / 2 : ℝ) ^ I.1.boundary = x at hd h₁
  generalize (1 / 2 : ℝ) ^ D = y at hd
  generalize (I.1.safe.card : ℝ) = k at hK hK'
  have h₂ : (1 - y) / (n - c) ≤ (1 - y) / k :=
    div_le_div_of_nonneg_left (by linarith) (by linarith) hK'
  have h₃ : y + (1 - y) / k ≤ x + (1 - x) / k := by
    have : x + (1 - x) / k - (y + (1 - y) / k) = (x - y) * (1 - 1 / k) := by ring
    have h₄ : 0 ≤ (x - y) * (1 - 1 / k) :=
      mul_nonneg (by linarith) (by rw [sub_nonneg]; exact (div_le_one (by linarith)).mpr hK)
    linarith
  linarith

/-! ### Upper bounds -/

section Upper

/-- For every randomised strategy there is an instance of the construction with corridors of length
at most `L + 1` on which the walker gets to the end of the last correct corridor with probability at
most `a`. -/
def Hard (B : Blocks D c M) (hD : 0 < D) (L n : ℕ) (a : ℝ) : Prop :=
  ∀ {s₀ t₀ : Fin n} (hs : (s₀ : ℕ) = 0), s₀ ≠ t₀ → ∀ μ : RandomStrategy,
    ∃ (β : Fin D → Bool) (ℓ : Fin D → Bool → Fin L) (f : Labelling D L s₀ t₀),
      (realise β ℓ B.rep f hD hs).visitProb μ (f.1 (endPos hD β ℓ)) ≤ a

variable {a : ℝ} (B : Blocks D c M) (hD : 0 < D) (hn : 2 + 2 * D * (L + 1) ≤ n)
  (h𝒞 : ∀ {s₀ t₀ : Fin n} (β : Fin D → Bool) (ℓ : Fin D → Bool → Fin L)
    (f : Labelling D L s₀ t₀) (hs : (s₀ : ℕ) = 0), 𝒞 n (realise β ℓ B.rep f hD hs).graph)
  (ha : Hard B hD L n a)

include hn h𝒞 ha

theorem arrivalValue_le : arrivalValue 𝒞 c n ≤ a := by
  refine ciSup_le fun μ => ?_
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
    simp only [ne_eq, Fin.mk.injEq]; omega
  obtain ⟨β, ℓ, f, h⟩ := ha rfl hne μ
  let I : ArrivalInstance 𝒞 c n := ⟨realise β ℓ B.rep f hD rfl, h𝒞 β ℓ f rfl,
    realise_card_fatal.trans B.card_eq, last_mem_safe, hne.symm⟩
  refine (ciInf_le (bddBelow_arrival μ) I).trans ((measureReal_mono fun σ hσ => ?_).trans h)
  exact end_visited_of_last (hD := hD) B.idem (isEnd_endPos hD β ℓ) hσ

theorem coverageValue_le (hcn : c < n) :
    coverageValue 𝒞 c n ≤ a + (1 + 2 * D * (L + 1)) / (n - c) := by
  refine ciSup_le fun μ => ?_
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
    simp only [ne_eq, Fin.mk.injEq]; omega
  obtain ⟨β, ℓ, f, h⟩ := ha rfl hne μ
  let I : CoverageInstance 𝒞 c n := ⟨realise β ℓ B.rep f hD rfl, h𝒞 β ℓ f rfl,
    realise_card_fatal.trans B.card_eq⟩
  refine (ciInf_le (bddBelow_coverage μ) I).trans ?_
  set p := I.1.visitProb μ (f.1 (endPos hD β ℓ)) with hp
  have hK : (0 : ℝ) < I.1.safe.card := by exact_mod_cast I.1.card_safe_pos
  have hK' : (I.1.safe.card : ℝ) = n - c := by
    have : I.1.safe.card = n - c :=
      (realise_card_safe (f := f) (hD := hD) (hs := rfl)).trans (congrArg (n - ·) B.card_eq)
    rw [this, Nat.cast_sub hcn.le]
  -- a vertex outside the corridors is visited only after the end of the last correct corridor
  have h₁ : ∀ v, I.1.visitProb μ v ≤ p + if v ∈ Finset.univ.map f.1 then 1 else 0 := by
    intro v
    split_ifs with hv
    · have := I.1.visitProb_le_one μ v
      have := I.1.visitProb_nonneg μ (f.1 (endPos hD β ℓ))
      linarith
    · rw [add_zero]
      refine measureReal_mono fun σ hσ => ?_
      by_contra hc
      exact hv (visited_subset (hD := hD) B.idem (isEnd_endPos hD β ℓ) hc hσ)
  have h₂ : ∑ v ∈ I.1.safe, I.1.visitProb μ v ≤ I.1.safe.card * p + (1 + 2 * D * (L + 1)) := by
    refine (Finset.sum_le_sum fun v _ => h₁ v).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_boole]
    have h₃ : (I.1.safe.filter fun v => v ∈ Finset.univ.map f.1).card ≤ 1 + 2 * D * (L + 1) := by
      rw [← card_pos (D := D) (L := L), ← Finset.card_univ, ← Finset.card_map f.1]
      exact Finset.card_le_card fun v hv => (Finset.mem_filter.mp hv).2
    have h₄ : ((I.1.safe.filter fun v => v ∈ Finset.univ.map f.1).card : ℝ) ≤
        1 + 2 * D * (L + 1) := by exact_mod_cast h₃
    linarith
  rw [I.1.score_eq, ← hK', div_le_iff₀ hK, add_mul, div_mul_cancel₀ _ hK.ne']
  have h₅ : (I.1.safe.card : ℝ) * p ≤ a * I.1.safe.card := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right h hK.le
  linarith

end Upper

theorem hard_uniform (B : Blocks D c M) (hD : 0 < D) (hL : 0 < L)
    (hn : 2 + 2 * D * (L + 1) ≤ n) : Hard B hD L n (passBound B.rep L) :=
  fun hs hne μ => exists_choice hs hne hD hL hn B.idem μ

theorem hard_biased (B : Blocks D c M) (hD : 0 < D) (hL : 0 < L)
    (hn : 2 + 2 * D * (L + 1) ≤ n) {lam : ℝ} (h₀ : 0 ≤ lam) (h₁ : lam < 1)
    (h : 1 - lam ≤ 2 * (1 / 2) ^ D) : Hard B hD L n (biasedBound lam D L) :=
  fun hs hne μ => exists_choice_biased hs hne hD hL hn B.idem h₀ h₁ h μ

/-- The bound tends to `2 ^ (-D)` if the corridors get longer. -/
theorem exists_passBound_le (ρ : Fin D → Fin D) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧ passBound ρ L ≤ (1 / 2) ^ D + ε := by
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((pairs ρ Finset.univ).card : ℝ) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := hP ▸ Nat.cast_nonneg _
  obtain ⟨L, hL⟩ := exists_nat_gt (2 * P / ε)
  have hL0 : (0 : ℝ) < L := lt_of_le_of_lt (by positivity) hL
  refine ⟨L, by exact_mod_cast hL0, ?_⟩
  rw [passBound, half_pow_eq, ← hP]
  have h₁ : (2 * (L : ℝ) - 1) / L ^ 2 ≤ 2 / L := by
    rw [div_le_div_iff₀ (by positivity) hL0]
    nlinarith
  have h₂ : P * ((2 * (L : ℝ) - 1) / L ^ 2) ≤ P * (2 / L) := mul_le_mul_of_nonneg_left h₁ hP0
  have h₃ : P * (2 / L) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ hL0]
    rw [div_lt_iff₀ hε] at hL
    linarith
  linarith

/-! ### The rate of convergence -/

theorem rate_base_lt (D : ℕ) : 1 - (1 / 2 : ℝ) ^ D < 1 := by
  linarith [pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) D]

theorem rate_base_pos (hD : 0 < D) : 0 < 1 - (1 / 2 : ℝ) ^ D :=
  sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) hD.ne')

/-- With biased lengths we can take `L = O(log n)`, and this gives the rate `O((log n) / n)`. -/
theorem isBigO_rate {u : ℕ → ℝ} (hD : 0 < D) (h₁ : ∀ n ≥ c + 1, (1 / 2 : ℝ) ^ D ≤ u n)
    (h₂ : ∀ L n : ℕ, 0 < L → 2 + 2 * D * (L + 1) ≤ n → c < n →
      u n ≤ biasedBound (1 - (1 / 2) ^ D) D L + (1 + 2 * D * (L + 1)) / (n - c)) :
    (fun n : ℕ => u n - (1 / 2) ^ D) =O[atTop] fun n : ℕ => Real.log n / n := by
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = 1 - (1 / 2) ^ D := ⟨_, rfl⟩
  have hl₀ : 0 < lam := hlam ▸ rate_base_pos hD
  have hl₁ : lam < 1 := hlam ▸ rate_base_lt D
  rw [← hlam] at h₂
  have hκ : 0 < -Real.log lam := by linarith [Real.log_neg hl₀ hl₁]
  obtain ⟨κ, hκ'⟩ : ∃ κ : ℝ, κ = -Real.log lam := ⟨_, rfl⟩
  rw [← hκ'] at hκ
  -- the length of the corridors
  let L : ℕ → ℕ := fun n => ⌈Real.log n / κ⌉₊
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ n : ℕ in atTop, Real.log n ≤ (κ / (4 * D)) * n := by
    have := (Real.isLittleO_log_id_atTop.comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))).bound
        (show 0 < κ / (4 * D) by have : (0 : ℝ) < D := by exact_mod_cast hD
                                 positivity)
    filter_upwards [this, hlog.eventually_ge_atTop 0] with n hn hn'
    simpa [abs_of_nonneg hn'] using hn
  refine Asymptotics.IsBigO.of_bound (2 + 2 * (1 + 4 * D) + 4 * D / κ) ?_
  filter_upwards [hsmall, hlog.eventually_ge_atTop 1, eventually_ge_atTop (2 * c + 1),
    eventually_ge_atTop (4 + 8 * D)] with n hn hlog1 hc hn8
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn8' : (4 : ℝ) + 8 * D ≤ n := by exact_mod_cast hn8
  have hc' : (2 : ℝ) * c + 1 ≤ n := by exact_mod_cast hc
  have hq : 0 < Real.log n / κ := div_pos (by linarith) hκ
  have hL : 0 < L n := Nat.ceil_pos.mpr hq
  have hLlt : (L n : ℝ) < Real.log n / κ + 1 := Nat.ceil_lt_add_one hq.le
  have hLge : Real.log n / κ ≤ L n := Nat.le_ceil _
  have hfit : 2 + 2 * D * (L n + 1) ≤ n := by
    have h₃ : 2 * D * (Real.log n / κ) ≤ n / 2 := by
      calc 2 * D * (Real.log n / κ) ≤ 2 * D * ((κ / (4 * D)) * n / κ) := by gcongr
        _ = n / 2 := by field_simp; ring
    have h₄ : (2 : ℝ) + 2 * D * (L n + 1) ≤ n := by nlinarith
    exact_mod_cast h₄
  have hpow : lam ^ L n ≤ 1 / n := by
    rw [← Real.exp_log hl₀, ← Real.exp_nat_mul, one_div, ← Real.exp_log (inv_pos.mpr hn0),
      Real.exp_le_exp, Real.log_inv]
    rw [div_le_iff₀ hκ, hκ'] at hLge
    linarith
  have hb : biasedBound lam D (L n) - (1 / 2) ^ D ≤ 2 / n := by
    have h2 : (2 : ℝ) ≤ n := by linarith
    have h3 : (1 : ℝ) / n ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    have h4 : (1 : ℝ) / 2 ≤ 1 - lam ^ L n := by linarith
    have h5 : 0 ≤ lam ^ L n := by positivity
    rw [biasedBound, add_sub_cancel_left, div_le_div_iff₀ (by linarith) hn0]
    have h6 : lam ^ L n * n ≤ 1 := by rwa [le_div_iff₀ hn0] at hpow
    have h7 : (1 - lam) * lam ^ L n * n ≤ 1 := by nlinarith [mul_nonneg h5 hn0.le]
    linarith
  have hr : (1 + 2 * D * ((L n : ℝ) + 1)) / (n - c) ≤
      2 * (1 + 4 * D + 2 * D * (Real.log n / κ)) / n := by
    rw [div_le_div_iff₀ (by linarith) hn0]
    have h3 : 1 + 2 * D * ((L n : ℝ) + 1) ≤ 1 + 4 * D + 2 * D * (Real.log n / κ) := by nlinarith
    have h4 : (0 : ℝ) ≤ 1 + 4 * D + 2 * D * (Real.log n / κ) := by positivity
    have h5 : (n : ℝ) ≤ 2 * (n - c) := by linarith
    calc (1 + 2 * D * ((L n : ℝ) + 1)) * n ≤ (1 + 4 * D + 2 * D * (Real.log n / κ)) * n :=
          mul_le_mul_of_nonneg_right h3 hn0.le
      _ ≤ (1 + 4 * D + 2 * D * (Real.log n / κ)) * (2 * (n - c)) :=
          mul_le_mul_of_nonneg_left h5 h4
      _ = _ := by ring
  have hup := h₂ (L n) n hL hfit (by omega)
  have hlo := h₁ n (by omega)
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity)]
  have hfin : 2 / (n : ℝ) + 2 * (1 + 4 * D + 2 * D * (Real.log n / κ)) / n ≤
      (2 + 2 * (1 + 4 * D) + 4 * D / κ) * (Real.log n / n) := by
    have e : (2 + 2 * (1 + 4 * D) + 4 * D / κ) * (Real.log n / n) =
        (2 + 2 * (1 + 4 * D) + 4 * D / κ) * Real.log n / n := by ring
    rw [e, ← add_div, div_le_div_iff_of_pos_right hn0]
    have : (2 + 2 * (1 + 4 * D) + 4 * D / κ) * Real.log n -
        (2 + 2 * (1 + 4 * D + 2 * D * (Real.log n / κ))) =
          (2 + 2 * (1 + 4 * D)) * (Real.log n - 1) := by ring
    have h3 : (0 : ℝ) ≤ (2 + 2 * (1 + 4 * D)) * (Real.log n - 1) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  linarith

theorem tendsto_of_bounds {u : ℕ → ℝ} {a : ℝ} (h₁ : ∀ᶠ n in atTop, a ≤ u n)
    (h₂ : ∀ ε > 0, ∀ᶠ n in atTop, u n ≤ a + ε) : Tendsto u atTop (𝓝 a) := by
  rw [tendsto_order]
  refine ⟨fun b hb => h₁.mono fun n hn => hb.trans_le hn, fun b hb => ?_⟩
  exact (h₂ ((b - a) / 2) (by linarith)).mono fun n hn => by linarith

/-! ### Classes of graphs -/

/-- What we need to know about a class: there are at most `D` edges between `K` and the fatal
vertices, and the class contains the paths and the graphs of the construction. -/
structure Fits (𝒞 : GraphClass) (c D M : ℕ) : Prop where
  low : ∀ {n} (I : Instance n), 𝒞 n I.graph → I.fatal.card = c → I.boundary ≤ D
  path : ∀ {n} (hn : 2 ≤ n) (hcn : c + 1 ≤ n), 𝒞 n (pathInstance hn hcn).graph
  up : ∀ (B : Blocks D c M) (hD : 0 < D) {n L} {s₀ t₀ : Fin n} (β : Fin D → Bool)
    (ℓ : Fin D → Bool → Fin L) (f : Labelling D L s₀ t₀) (hs : (s₀ : ℕ) = 0),
    𝒞 n (realise β ℓ B.rep f hD hs).graph

theorem Fits.arrival (h : Fits 𝒞 c D M) (hc : 0 < c) (h₁ : c ≤ D) (h₂ : D ≤ M * c) :
    ArrivalOptimal 𝒞 c D := by
  have hD : 0 < D := by omega
  obtain ⟨B⟩ := exists_blocks hc h₁ h₂
  have hlow : ∀ n ≥ c + 2, (1 / 2 : ℝ) ^ D ≤ arrivalValue 𝒞 c n := by
    intro n hn
    have : Nonempty (ArrivalInstance 𝒞 c n) :=
      ⟨⟨pathInstance (by omega) (by omega), h.path _ _, pathInstance_card_fatal _ _,
        pathInstance_target_safe _ hn, pathInstance_target_ne _ _⟩⟩
    exact le_arrivalValue h.low
  have hlim : Tendsto (arrivalValue 𝒞 c) atTop (𝓝 ((1 / 2) ^ D)) := by
    refine tendsto_of_bounds (eventually_atTop.mpr ⟨c + 2, hlow⟩) fun ε hε => ?_
    obtain ⟨L, hL, hb⟩ := exists_passBound_le B.rep hε
    exact eventually_atTop.mpr ⟨2 + 2 * D * (L + 1), fun n hn =>
      (arrivalValue_le B hD hn (h.up B hD) (hard_uniform B hD hL hn)).trans hb⟩
  refine ⟨⟨?_, fun b hb => ?_⟩, hlim⟩
  · rintro _ ⟨n, hn, rfl⟩; exact hlow n hn
  · exact ge_of_tendsto hlim (eventually_atTop.mpr ⟨c + 2, fun n hn => hb ⟨n, hn, rfl⟩⟩)

theorem Fits.coverage (h : Fits 𝒞 c D M) (hc : 0 < c) (h₁ : c ≤ D) (h₂ : D ≤ M * c) :
    CoverageOptimal 𝒞 c D := by
  have hD : 0 < D := by omega
  obtain ⟨B⟩ := exists_blocks hc h₁ h₂
  have hlow : ∀ n ≥ c + 1,
      (1 / 2 : ℝ) ^ D + (1 - (1 / 2) ^ D) / (n - c) ≤ coverageValue 𝒞 c n := by
    intro n hn
    have : Nonempty (CoverageInstance 𝒞 c n) :=
      ⟨⟨pathInstance (by omega) hn, h.path _ _, pathInstance_card_fatal _ _⟩⟩
    exact le_coverageValue hn h.low
  have hlow' : ∀ n ≥ c + 1, (1 / 2 : ℝ) ^ D ≤ coverageValue 𝒞 c n := by
    intro n hn
    refine le_trans ?_ (hlow n hn)
    have h₃ : (c : ℝ) + 1 ≤ n := by exact_mod_cast hn
    have h₄ : (1 / 2 : ℝ) ^ D ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : 0 ≤ (1 - (1 / 2 : ℝ) ^ D) / (n - c) := div_nonneg (by linarith) (by linarith)
    linarith
  have hlim : Tendsto (coverageValue 𝒞 c) atTop (𝓝 ((1 / 2) ^ D)) := by
    refine tendsto_of_bounds (eventually_atTop.mpr ⟨c + 1, hlow'⟩) fun ε hε => ?_
    obtain ⟨L, hL, hb⟩ := exists_passBound_le B.rep (half_pos hε)
    have hfrac : Tendsto (fun n : ℕ => (1 + 2 * D * (L + 1) : ℝ) / (n - c)) atTop (𝓝 0) :=
      Tendsto.const_div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop) _
    filter_upwards [eventually_ge_atTop (2 + 2 * D * (L + 1)), eventually_gt_atTop c,
      hfrac.eventually_le_const (half_pos hε)] with n hn hcn hf
    have := coverageValue_le B hD hn (h.up B hD) (hard_uniform B hD hL hn) hcn
    linarith
  refine ⟨⟨?_, fun b hb => ?_⟩, hlim, hlow, isBigO_rate hD hlow' fun L n hL hn hcn =>
    coverageValue_le B hD hn (h.up B hD) (hard_biased B hD hL hn (rate_base_pos hD).le
      (rate_base_lt D) (by linarith [pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) D])) hcn⟩
  · rintro _ ⟨n, hn, rfl⟩; exact hlow' n hn
  · exact ge_of_tendsto hlim (eventually_atTop.mpr ⟨c + 1, fun n hn => hb ⟨n, hn, rfl⟩⟩)

end FatalVertices
