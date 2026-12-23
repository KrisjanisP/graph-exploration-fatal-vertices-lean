import Mathlib

/-!
# Online exploration with fatal vertices: the model

This file contains only definitions. They follow Section 1.1 of the paper

  K. Petručeņa, *An Optimal Survival Strategy for Online Graph Exploration
  with Fatal Vertices*.

A walker starts at the vertex `0` of a connected graph on `0, …, n - 1`. At
every safe vertex it sees the *row* of the vertex, that is, the set of the
labels of the neighbours. The walk ends when the walker enters a fatal vertex.
-/

open MeasureTheory Filter Topology Asymptotics
open scoped Classical ENNReal

namespace FatalVertices

/-! ### Instances -/

/-- An instance with `n` vertices (Definition 1.1): a connected simple graph on
`0, …, n - 1`, whose source is the vertex `0`, and a set of fatal vertices that
does not contain the source. The number `c` of the fatal vertices is fixed
later, in the definitions of `V_n` and `W_n`. The theorems about these values
assume `1 ≤ c` where this is needed. -/
structure Instance (n : ℕ) where
  /-- the graph `G` -/
  graph : SimpleGraph (Fin n)
  connected : graph.Connected
  /-- the source `s` -/
  source : Fin n
  source_eq : (source : ℕ) = 0
  /-- the set `C` of the fatal vertices -/
  fatal : Finset (Fin n)
  source_safe : source ∉ fatal

namespace Instance

variable {n : ℕ} (I : Instance n)

/-- The target `t` is the vertex `n - 1`. -/
def target : Fin n := ⟨n - 1, by have := I.source.isLt; omega⟩

/-- The set `K` of the vertices that can be reached from the source without
entering a fatal vertex, that is, the component of `G - C` with the source. -/
noncomputable def safe : Finset (Fin n) :=
  Finset.univ.filter fun v => ∃ p : I.graph.Walk I.source v, ∀ u ∈ p.support, u ∉ I.fatal

/-- The number `d = |E(K, C)|` of the edges between `K` and `C`. -/
noncomputable def boundary : ℕ := (I.graph.interedges I.safe I.fatal).card

/-- The row of a vertex: the set of the labels of its neighbours. -/
noncomputable def row (v : Fin n) : Finset ℕ :=
  (I.graph.neighborFinset v).map Fin.valEmbedding

end Instance

/-! ### Strategies -/

/-- What the walker has seen: all vertices at which it has been, the most recent
one first, each with its row. -/
abbrev History := List (ℕ × Finset ℕ)

/-- A deterministic strategy chooses the label of the next vertex, or it stops
(`none`). -/
abbrev Strategy := History → Option ℕ

instance : MeasurableSpace (Option ℕ) := ⊤

/-- A randomised strategy is a probability measure on the deterministic
strategies, with the product `σ`-algebra. -/
abbrev RandomStrategy := ProbabilityMeasure Strategy

/-- A fair coin. -/
noncomputable def coin : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false

instance : IsProbabilityMeasure coin :=
  ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

/-- Infinitely many independent fair coins. -/
noncomputable def coins : Measure (ℕ → Bool) := Measure.infinitePi fun _ => coin

instance : IsProbabilityMeasure coins := by unfold coins; infer_instance

/-- The randomised strategy that follows the deterministic strategy `A ω`, where `ω`
is a sequence of independent fair coins. -/
noncomputable def coinStrategy (A : (ℕ → Bool) → Strategy) (hA : Measurable A) :
    RandomStrategy :=
  ⟨coins.map A, (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).mpr inferInstance⟩

/-! ### The walk -/

/-- A walk goes on, or it has been stopped by the strategy, or the walker has
been captured. -/
inductive Status
  | walking
  | stopped
  | captured

/-- The safe vertices at which the walker has been, the most recent one first,
and the status of the walk. -/
structure State (n : ℕ) where
  route : List (Fin n)
  status : Status

namespace Instance

variable {n : ℕ} (I : Instance n)

/-- What the walker has seen on a given route. -/
noncomputable def history (route : List (Fin n)) : History :=
  route.map fun v : Fin n => ((v : ℕ), I.row v)

/-- One move. If the strategy names a label that does not belong to a neighbour
of the current vertex, the walk stops. -/
noncomputable def step (σ : Strategy) : State n → State n
  | ⟨v :: vs, .walking⟩ =>
      match σ (I.history (v :: vs)) with
      | none => ⟨v :: vs, .stopped⟩
      | some w =>
          if h : ∃ hw : w < n, I.graph.Adj v ⟨w, hw⟩ then
            if (⟨w, h.1⟩ : Fin n) ∈ I.fatal then ⟨v :: vs, .captured⟩
            else ⟨⟨w, h.1⟩ :: v :: vs, .walking⟩
          else ⟨v :: vs, .stopped⟩
  | x => x

/-- The state after `m` moves. -/
noncomputable def walk (σ : Strategy) (m : ℕ) : State n :=
  (I.step σ)^[m] ⟨[I.source], .walking⟩

/-- The set `R` of the safe vertices that the walker ever visits. -/
noncomputable def visited (σ : Strategy) : Finset (Fin n) :=
  Finset.univ.filter fun v => ∃ m, v ∈ (I.walk σ m).route

/-- The probability that the walker visits `v` (before it is captured). -/
noncomputable def visitProb (μ : RandomStrategy) (v : Fin n) : ℝ :=
  (μ : Measure Strategy).real {σ | v ∈ I.visited σ}

/-- The expected score `E[|R| / |K|]`. -/
noncomputable def score (μ : RandomStrategy) : ℝ :=
  ∫ σ, ((I.visited σ).card : ℝ) / (I.safe.card : ℝ) ∂(μ : Measure Strategy)

end Instance

/-! ### Classes of graphs and the values `V_n` and `W_n` -/

/-- The cycle rank `|E| - |V| + 1` of a connected graph. -/
noncomputable def cycleRank {V : Type*} [Fintype V] (G : SimpleGraph V) : ℤ :=
  (G.edgeFinset.card : ℤ) - Fintype.card V + 1

/-- In a cactus every edge belongs to at most one simple cycle: two cycles with
a common edge have the same edges. -/
def IsCactus {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ ⦃u v : V⦄ (p : G.Walk u u) (q : G.Walk v v), p.IsCycle → q.IsCycle →
    ∀ e, e ∈ p.edges → e ∈ q.edges → ∀ e', e' ∈ p.edges ↔ e' ∈ q.edges

/-- A graph is planar if it has a drawing in the plane with straight edges, in
which no vertex lies on an edge of which it is not an end, and different edges
meet only in common ends. By Fáry's theorem every finite graph that can be drawn
without crossings has such a drawing. The main results do not depend on this
theorem, because they hold for every class that contains the graphs with
straight drawings. -/
def IsPlanar {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ f : V → ℝ × ℝ, Function.Injective f ∧
    (∀ u v w, G.Adj u v → f w ∈ segment ℝ (f u) (f v) → w = u ∨ w = v) ∧
    ∀ u v u' v', G.Adj u v → G.Adj u' v' → s(u, v) ≠ s(u', v') →
      ∀ x, x ∈ segment ℝ (f u) (f v) → x ∈ segment ℝ (f u') (f v') →
        ∃ w, (w = u ∨ w = v) ∧ (w = u' ∨ w = v') ∧ x = f w

/-- A class of graphs. The class `𝒞 ⊓ 𝒟` contains the graphs that belong to `𝒞`
and to `𝒟`, the class `⊤` contains all graphs, and `𝒞 ≤ 𝒟` means that every
graph in `𝒞` belongs to `𝒟`. -/
abbrev GraphClass := ∀ n : ℕ, SimpleGraph (Fin n) → Prop

/-- The graphs of maximum degree at most `Δ`. -/
def MaxDegree (Δ : ℕ) : GraphClass := fun _ G => ∀ v, G.degree v ≤ Δ

/-- The graphs of cycle rank at most `k`. -/
def CycleRankLE (k : ℕ) : GraphClass := fun _ G => cycleRank G ≤ k

/-- The cacti. -/
def Cactus : GraphClass := fun _ G => IsCactus G

/-- The planar graphs. -/
def Planar : GraphClass := fun _ G => IsPlanar G

/-- The instances for arrival: the graph belongs to the class, there are `c`
fatal vertices, and the target is different from the source and can be reached
safely. (In the paper the walk is over when the walker reaches the target. Here
the walker may go on, and this does not change the probability that it reaches
the target before it is captured.) -/
def ArrivalInstance (𝒞 : GraphClass) (c n : ℕ) :=
  {I : Instance n // 𝒞 n I.graph ∧ I.fatal.card = c ∧ I.target ∈ I.safe ∧ I.target ≠ I.source}

/-- The instances for coverage: the graph belongs to the class, and there are
`c` fatal vertices. -/
def CoverageInstance (𝒞 : GraphClass) (c n : ℕ) :=
  {I : Instance n // 𝒞 n I.graph ∧ I.fatal.card = c}

/-- The value `V_n`: the best guarantee for the probability of arrival. -/
noncomputable def arrivalValue (𝒞 : GraphClass) (c n : ℕ) : ℝ :=
  ⨆ μ : RandomStrategy, ⨅ I : ArrivalInstance 𝒞 c n, I.1.visitProb μ I.1.target

/-- The value `W_n`: the best guarantee for the expected score. -/
noncomputable def coverageValue (𝒞 : GraphClass) (c n : ℕ) : ℝ :=
  ⨆ μ : RandomStrategy, ⨅ I : CoverageInstance 𝒞 c n, I.1.score μ

/-! ### The form of the main results -/

/-- `2 ^ (-D)` is the infimum of the values `V_n` with `n ≥ c + 2` and their limit. -/
def ArrivalOptimal (𝒞 : GraphClass) (c D : ℕ) : Prop :=
  IsGLB (arrivalValue 𝒞 c '' Set.Ici (c + 2)) ((1 / 2) ^ D) ∧
  Tendsto (arrivalValue 𝒞 c) atTop (𝓝 ((1 / 2) ^ D))

/-- `2 ^ (-D)` is the infimum of the values `W_n` with `n ≥ c + 1` and their limit. Moreover, `W_n`
is at least `2 ^ (-D) + (1 - 2 ^ (-D)) / (n - c)`, and `W_n - 2 ^ (-D) = O((log n) / n)`. -/
def CoverageOptimal (𝒞 : GraphClass) (c D : ℕ) : Prop :=
  IsGLB (coverageValue 𝒞 c '' Set.Ici (c + 1)) ((1 / 2) ^ D) ∧
  Tendsto (coverageValue 𝒞 c) atTop (𝓝 ((1 / 2) ^ D)) ∧
  (∀ n ≥ c + 1, (1 / 2 : ℝ) ^ D + (1 - (1 / 2) ^ D) / (n - c) ≤ coverageValue 𝒞 c n) ∧
  (fun n : ℕ => coverageValue 𝒞 c n - (1 / 2) ^ D) =O[atTop] fun n : ℕ => Real.log n / n

end FatalVertices
