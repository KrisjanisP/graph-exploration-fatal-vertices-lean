import FatalVertices

/-!
# Audit

The first part checks the axioms. The build fails if one of the main results depends on an axiom
other than the three standard axioms of Lean, for example on the axiom that is behind `sorry`.

The second part contains special cases of the results in which all parameters are numbers or in
which the definitions have been simplified, so that the statements are easier to compare with the
paper.
-/

/-! ### Axioms -/

/-- info: 'FatalVertices.arrival_strategy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FatalVertices.arrival_strategy

/-- info: 'FatalVertices.arrival_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FatalVertices.arrival_optimal

/-- info: 'FatalVertices.coverage_strategy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FatalVertices.coverage_strategy

/-- info: 'FatalVertices.coverage_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FatalVertices.coverage_optimal

/-- info: 'FatalVertices.coverage_rewards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FatalVertices.coverage_rewards

/-- info: 'FatalVertices.arrival_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FatalVertices.arrival_tree

/-- info: 'FatalVertices.coverage_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FatalVertices.coverage_tree

/-- info: 'FatalVertices.arrival_convergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FatalVertices.arrival_convergence

/-- info: 'FatalVertices.arrival_numerical_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FatalVertices.arrival_numerical_bound

/-! ### Special cases -/

namespace FatalVertices

open Filter Topology
open scoped Classical

/-- Theorem 1.2 (a) for all graphs of maximum degree at most `Δ`. -/
example {c Δ : ℕ} (hc : 1 ≤ c) (hΔ : 3 ≤ Δ) :
    Tendsto (fun n => arrivalValue (fun _ G => ∀ v, G.degree v ≤ Δ) c n) atTop
      (𝓝 ((1 / 2) ^ (Δ * c))) := by
  have h := (arrival_optimal (k := 0) (𝒟 := ⊤) hc hΔ le_top).1.2
  rwa [inf_top_eq] at h

/-- Theorem 1.2 (b) for planar graphs. -/
example {c k : ℕ} (hc : 1 ≤ c) :
    Tendsto (fun n => arrivalValue (fun _ G => cycleRank G ≤ k ∧ IsPlanar G) c n) atTop
      (𝓝 ((1 / 2) ^ (c + k))) :=
  (arrival_optimal (Δ := 3) (𝒟 := Planar) hc le_rfl le_rfl).2.1.2

/-- One fatal vertex and maximum degree three: the walker reaches the target with probability at
least `1 / 8`, and this cannot be improved for all `n`. -/
example : IsGLB (arrivalValue (MaxDegree 3) 1 '' Set.Ici 3) (1 / 8) := by
  have h := (arrival_optimal (c := 1) (k := 0) (𝒟 := ⊤) le_rfl le_rfl le_top).1.1
  rw [inf_top_eq] at h
  norm_num at h ⊢
  exact h

/-- For trees with six vertices and one fatal vertex the two values are different (Section 1.2). -/
example : arrivalValue Tree 1 6 = 1 / 2 ∧ coverageValue Tree 1 6 = 3 / 5 := by
  constructor
  · have h := arrival_tree (c := 1) (n := 6) (𝒟 := ⊤) (by norm_num) le_top
    rw [inf_top_eq] at h
    rw [h, pow_one]
  · rw [coverage_tree (by norm_num)]; norm_num

end FatalVertices
