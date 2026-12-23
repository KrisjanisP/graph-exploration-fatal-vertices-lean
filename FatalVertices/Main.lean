import FatalVertices.Values

/-!
# The main results

This file contains Theorem 1.2 (arrival) and Theorem 1.3 (coverage) of the paper

  K. Petručeņa, *An Optimal Survival Strategy for Online Graph Exploration
  with Fatal Vertices*.

All definitions that are needed to read the statements are in `FatalVertices.Model`. The theorems
are in the last two sections of this file: `arrival_strategy` and `arrival_optimal` for Theorem 1.2,
and `coverage_strategy`, `coverage_rewards` and `coverage_optimal` for Theorem 1.3 and Section 4.2.
`Audit.lean` lists the axioms on which they depend. The exact values for trees are in
`FatalVertices.Trees`, and the exponential convergence is in `FatalVertices.Convergence`.
-/

open MeasureTheory
open scoped Classical

namespace FatalVertices

variable {c Δ k D M : ℕ} {𝒞 𝒟 : GraphClass}

/-! ### The classes in the theorems -/

theorem fits_maxDegree (hΔ : 3 ≤ Δ) : Fits (MaxDegree Δ) c (Δ * c) Δ where
  low I h hc := hc ▸ I.boundary_le_degree h
  path hn hcn v := (pathInstance_degree_le hn hcn v).trans (by omega)
  up B _ _ _ _ _ _ _ _ _ := realise_degree_le B.card_le hΔ

theorem cycleRank_realise_le (B : Blocks D c M) (hD : 0 < D) {n L : ℕ} {s₀ t₀ : Fin n}
    (β : Fin D → Bool) (ℓ : Fin D → Bool → Fin L) (f : Labelling D L s₀ t₀) (hs : (s₀ : ℕ) = 0)
    (h : D ≤ c + k) : CycleRankLE k n (realise β ℓ B.rep f hD hs).graph := by
  have := realise_cycleRank_le (β := β) (ℓ := ℓ) (ρ := B.rep) (f := f) (hD := hD) (hs := hs)
  rw [B.card_eq] at this
  unfold CycleRankLE
  omega

theorem boundary_le_of_cycleRank {n : ℕ} (I : Instance n) (h : CycleRankLE k n I.graph)
    (hc : I.fatal.card = c) : I.boundary ≤ c + k := by
  have := I.boundary_le_cycleRank
  unfold CycleRankLE at h
  omega

theorem fits_cycleRank : Fits (CycleRankLE k) c (c + k) (k + 1) where
  low I h hc := boundary_le_of_cycleRank I h hc
  path hn hcn := by unfold CycleRankLE; rw [pathInstance_cycleRank hn hcn]; positivity
  up B hD _ _ _ _ β ℓ f hs := cycleRank_realise_le B hD β ℓ f hs le_rfl

theorem fits_maxDegree_cycleRank (hΔ : 3 ≤ Δ) :
    Fits (MaxDegree Δ ⊓ CycleRankLE k) c (min (Δ * c) (c + k)) Δ where
  low I h hc := le_min ((fits_maxDegree hΔ).low I h.1 hc) (fits_cycleRank.low I h.2 hc)
  path hn hcn := ⟨(fits_maxDegree hΔ).path hn hcn, fits_cycleRank.path hn hcn⟩
  up B hD _ _ _ _ β ℓ f hs :=
    ⟨realise_degree_le B.card_le hΔ, cycleRank_realise_le B hD β ℓ f hs (min_le_right _ _)⟩

theorem fits_cactus : Fits Cactus c (2 * c) 2 where
  low I h hc := hc ▸ I.boundary_le_cactus h
  path hn hcn := pathInstance_isCactus hn hcn
  up B _ _ _ _ _ _ _ _ _ := realise_isCactus B.mono B.idem B.card_le

theorem fits_cactus_cycleRank : Fits (Cactus ⊓ CycleRankLE k) c (c + min c k) 2 where
  low I h hc := by
    have h₁ := fits_cactus.low I h.1 hc
    have h₂ := fits_cycleRank.low I h.2 hc
    omega
  path hn hcn := ⟨fits_cactus.path hn hcn, fits_cycleRank.path hn hcn⟩
  up B hD _ _ _ _ β ℓ f hs :=
    ⟨realise_isCactus B.mono B.idem B.card_le, cycleRank_realise_le B hD β ℓ f hs (by omega)⟩

/-- In a class with blocks of at most two forks we can also require that the degrees are at most
`Δ ≥ 3`. -/
theorem Fits.inf_maxDegree (h : Fits 𝒞 c D 2) (hΔ : 3 ≤ Δ) : Fits (𝒞 ⊓ MaxDegree Δ) c D 2 where
  low I h' hc := h.low I h'.1 hc
  path hn hcn := ⟨h.path hn hcn, (fits_maxDegree (c := c) hΔ).path hn hcn⟩
  up B hD _ _ _ _ β ℓ f hs := ⟨h.up B hD β ℓ f hs,
    fun v => (realise_degree_le (fun j => (B.card_le j).trans (by omega)) le_rfl v).trans hΔ⟩

/-- We can also require that the graphs belong to a class that contains the planar graphs. -/
theorem Fits.inf_planar (h : Fits 𝒞 c D M) (h𝒟 : Planar ≤ 𝒟) : Fits (𝒞 ⊓ 𝒟) c D M where
  low I h' hc := h.low I h'.1 hc
  path hn hcn := ⟨h.path hn hcn, h𝒟 _ _ (pathInstance_isPlanar hn hcn)⟩
  up B hD _ _ _ _ β ℓ f hs :=
    ⟨h.up B hD β ℓ f hs, h𝒟 _ _ (realise_isPlanar B.mono B.idem)⟩

/-! ### Theorem 1.2 (arrival) -/

/-- **Theorem 1.2, the strategy.** There is a strategy, which uses independent fair coins `ω`, that
reaches the target with probability at least `2 ^ (-d)` on every instance, where `d` is the number
of the edges between `K` and the fatal vertices. For every outcome of the coins it reaches the
target or is captured within `2 |E|` moves. The strategy is the same for all instances of all
sizes. -/
theorem arrival_strategy : ∃ (A : (ℕ → Bool) → Strategy) (hA : Measurable A),
    ∀ (n : ℕ) (I : Instance n), I.target ∈ I.safe →
      (1 / 2 : ℝ) ^ I.boundary ≤ I.visitProb (coinStrategy A hA) I.target ∧
      ∀ ω, ∃ m ≤ 2 * I.graph.edgeFinset.card,
        (I.walk (A ω) m).status = .captured ∨ I.target ∈ (I.walk (A ω) m).route :=
  ⟨search, measurable_search, fun _ I h => ⟨I.le_visitProb h, fun ω =>
    let ⟨m, hm, h'⟩ := I.search_moves ω
    ⟨m, hm, h'.imp id fun h' => h' _ h⟩⟩⟩

/-- **Theorem 1.2, the values.** For each class, `2 ^ (-D)` is the infimum of the values `V_n` with
`n ≥ c + 2`, and also their limit. The graphs can also be restricted to a class `𝒟` that contains
the planar graphs. With `𝒟 = ⊤` there is no restriction, and with `𝒟 = Planar` all graphs are
planar. -/
theorem arrival_optimal (hc : 1 ≤ c) (hΔ : 3 ≤ Δ) (h𝒟 : Planar ≤ 𝒟) :
    -- (a) maximum degree at most `Δ`
    ArrivalOptimal (MaxDegree Δ ⊓ 𝒟) c (Δ * c) ∧
    -- (b) cycle rank at most `k`
    ArrivalOptimal (CycleRankLE k ⊓ 𝒟) c (c + k) ∧
    -- (c) both conditions
    ArrivalOptimal (MaxDegree Δ ⊓ CycleRankLE k ⊓ 𝒟) c (min (Δ * c) (c + k)) ∧
    -- (d) cacti, without and with a bound on the degree
    ArrivalOptimal (Cactus ⊓ 𝒟) c (2 * c) ∧
    ArrivalOptimal (Cactus ⊓ MaxDegree Δ ⊓ 𝒟) c (2 * c) ∧
    -- (e) cacti of cycle rank at most `k`, without and with a bound on the degree
    ArrivalOptimal (Cactus ⊓ CycleRankLE k ⊓ 𝒟) c (c + min c k) ∧
    ArrivalOptimal (Cactus ⊓ CycleRankLE k ⊓ MaxDegree Δ ⊓ 𝒟) c (c + min c k) := by
  have h₁ : c ≤ Δ * c := Nat.le_mul_of_pos_left c (by omega)
  have h₂ : c + k ≤ (k + 1) * c := by nlinarith
  exact ⟨((fits_maxDegree hΔ).inf_planar h𝒟).arrival hc h₁ le_rfl,
    (fits_cycleRank.inf_planar h𝒟).arrival hc (by omega) h₂,
    ((fits_maxDegree_cycleRank hΔ).inf_planar h𝒟).arrival hc (by omega) (min_le_left _ _),
    (fits_cactus.inf_planar h𝒟).arrival hc (by omega) le_rfl,
    ((fits_cactus.inf_maxDegree hΔ).inf_planar h𝒟).arrival hc (by omega) le_rfl,
    (fits_cactus_cycleRank.inf_planar h𝒟).arrival hc (by omega) (by omega),
    ((fits_cactus_cycleRank.inf_maxDegree hΔ).inf_planar h𝒟).arrival hc (by omega) (by omega)⟩

/-! ### Theorem 1.3 (coverage) -/

/-- **Theorem 1.3, the strategy.** There is a strategy, which uses independent fair coins `ω`, that
visits every fixed vertex of `K` with probability at least `2 ^ (-d)` on every instance. For every
outcome of the coins it has visited all vertices of `K` or is captured within `2 |E|` moves. The
strategy is the same for all instances of all sizes and for all vertices. -/
theorem coverage_strategy : ∃ (A : (ℕ → Bool) → Strategy) (hA : Measurable A),
    ∀ (n : ℕ) (I : Instance n),
      (∀ v ∈ I.safe, (1 / 2 : ℝ) ^ I.boundary ≤ I.visitProb (coinStrategy A hA) v) ∧
      ∀ ω, ∃ m ≤ 2 * I.graph.edgeFinset.card,
        (I.walk (A ω) m).status = .captured ∨ ∀ v ∈ I.safe, v ∈ (I.walk (A ω) m).route :=
  ⟨search, measurable_search, fun _ I => ⟨fun _ h => I.le_visitProb h, I.search_moves⟩⟩

/-- **Rewards (Section 4.2).** Every vertex `v` has a reward `r v ≥ 0`. If a strategy visits every
fixed vertex of `K` with probability at least `p`, then it collects on average at least `p` times
the sum of the rewards in `K`. The strategy in `coverage_strategy` has this property with
`p = 2 ^ (-d)`. -/
theorem coverage_rewards {n : ℕ} (I : Instance n) (μ : RandomStrategy) {p : ℝ}
    (hμ : ∀ v ∈ I.safe, p ≤ I.visitProb μ v) (r : Fin n → ℝ) (hr : ∀ v, 0 ≤ r v) :
    p * ∑ v ∈ I.safe, r v ≤ ∫ σ, ∑ v ∈ I.visited σ, r v ∂(μ : Measure Strategy) := by
  rw [I.integral_reward, Finset.mul_sum]
  exact Finset.sum_le_sum fun v hv =>
    (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left (hμ v hv) (hr v))

/-- **Theorem 1.3, the values.** For each class, `2 ^ (-D)` is the infimum of the values `W_n` with
`n ≥ c + 1`, and also their limit. The lower bound for a fixed `n` and the rate of convergence are
part of `CoverageOptimal`. The class `𝒟` is the same as in Theorem 1.2. -/
theorem coverage_optimal (hc : 1 ≤ c) (hΔ : 3 ≤ Δ) (h𝒟 : Planar ≤ 𝒟) :
    -- (a) maximum degree at most `Δ`
    CoverageOptimal (MaxDegree Δ ⊓ 𝒟) c (Δ * c) ∧
    -- (b) cycle rank at most `k`
    CoverageOptimal (CycleRankLE k ⊓ 𝒟) c (c + k) ∧
    -- (c) both conditions
    CoverageOptimal (MaxDegree Δ ⊓ CycleRankLE k ⊓ 𝒟) c (min (Δ * c) (c + k)) ∧
    -- (d) cacti, without and with a bound on the degree
    CoverageOptimal (Cactus ⊓ 𝒟) c (2 * c) ∧
    CoverageOptimal (Cactus ⊓ MaxDegree Δ ⊓ 𝒟) c (2 * c) ∧
    -- (e) cacti of cycle rank at most `k`, without and with a bound on the degree
    CoverageOptimal (Cactus ⊓ CycleRankLE k ⊓ 𝒟) c (c + min c k) ∧
    CoverageOptimal (Cactus ⊓ CycleRankLE k ⊓ MaxDegree Δ ⊓ 𝒟) c (c + min c k) := by
  have h₁ : c ≤ Δ * c := Nat.le_mul_of_pos_left c (by omega)
  have h₂ : c + k ≤ (k + 1) * c := by nlinarith
  exact ⟨((fits_maxDegree hΔ).inf_planar h𝒟).coverage hc h₁ le_rfl,
    (fits_cycleRank.inf_planar h𝒟).coverage hc (by omega) h₂,
    ((fits_maxDegree_cycleRank hΔ).inf_planar h𝒟).coverage hc (by omega) (min_le_left _ _),
    (fits_cactus.inf_planar h𝒟).coverage hc (by omega) le_rfl,
    ((fits_cactus.inf_maxDegree hΔ).inf_planar h𝒟).coverage hc (by omega) le_rfl,
    (fits_cactus_cycleRank.inf_planar h𝒟).coverage hc (by omega) (by omega),
    ((fits_cactus_cycleRank.inf_maxDegree hΔ).inf_planar h𝒟).coverage hc (by omega) (by omega)⟩

end FatalVertices
