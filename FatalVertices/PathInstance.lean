import FatalVertices.Boundary
import FatalVertices.Cactus
import FatalVertices.Iso
import FatalVertices.Planar

/-!
# A path

For every `n ≥ c + 1` there is an instance with `c` fatal vertices whose graph is a path. If
`n ≥ c + 2`, then the target is safe. So the minimum in the definitions of `V_n` and `W_n` is
taken over a nonempty set. (In Lean the infimum of the empty set of real numbers is `0`.)

The source `0` is the first vertex of the path, the target `n - 1` is the second one, and the last
`c` vertices are fatal.
-/

open scoped Classical

namespace FatalVertices

open SimpleGraph

variable {n c : ℕ}

theorem pathGraph_degree_le (v : Fin n) : (pathGraph n).degree v ≤ 2 := by
  rw [← card_neighborFinset_eq_degree, ← Finset.card_map Fin.valEmbedding]
  refine (Finset.card_le_card (t := {(v : ℕ) - 1, (v : ℕ) + 1}) fun x hx => ?_).trans
    Finset.card_le_two
  simp only [Finset.mem_map, mem_neighborFinset, pathGraph_adj, Fin.valEmbedding_apply] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

theorem cycleRank_of_isTree {V : Type*} [Fintype V] {G : SimpleGraph V} (h : G.IsTree) :
    cycleRank G = 0 := by
  have := h.card_edgeFinset
  unfold cycleRank
  omega

theorem isCactus_of_degree_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [∀ v, Fintype (G.neighborSet v)] (hG : G.Connected) (h : ∀ v, G.degree v ≤ 2) :
    IsCactus G := by
  refine isCactus_of_card_le hG fun v => (Finset.card_le_card fun w hw => ?_).trans (h v)
  rw [mem_neighborFinset]
  exact (Finset.mem_filter.mp hw).2.1

theorem pathGraph_cycleRank (hn : n ≠ 0) : cycleRank (pathGraph n) = 0 :=
  cycleRank_of_isTree (isTree_pathGraph.mpr hn)

theorem pathGraph_isCactus (hn : n ≠ 0) : IsCactus (pathGraph n) :=
  isCactus_of_degree_le (connected_pathGraph.mpr hn) pathGraph_degree_le

theorem pathGraph_isPlanar : IsPlanar (pathGraph n) := by
  have H : GoodPlaces (D := 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun v : Fin n => .main (v : ℕ)) := by
    refine ⟨fun v w h => Fin.ext (Place.main.inj h), fun i => i.elim0, fun i => i.elim0,
      fun v i => i.elim0, fun v w i => i.elim0⟩
  refine H.isPlanar fun u v h => ?_
  rw [pathGraph_adj] at h
  refine h.imp (fun h => .inl ⟨_, _, rfl, rfl, by omega, ?_⟩)
    fun h => .inl ⟨_, _, rfl, rfl, by omega, ?_⟩ <;>
  · intro z a hz
    have := Place.main.inj hz
    omega

/-- The place of a label on the path. -/
def pathPlace (hn : 2 ≤ n) : Fin n ≃ Fin n := Equiv.swap ⟨1, by omega⟩ ⟨n - 1, by omega⟩

/-- The path as a graph on the labels. -/
def pathLabelled (hn : 2 ≤ n) : SimpleGraph (Fin n) := (pathGraph n).comap (pathPlace hn)

def pathIso (hn : 2 ≤ n) : pathLabelled hn ≃g pathGraph n := SimpleGraph.Iso.comap (pathPlace hn) _

theorem pathPlace_zero (hn : 2 ≤ n) : pathPlace hn ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
  Equiv.swap_apply_of_ne_of_ne (by simp) (by simp only [ne_eq, Fin.mk.injEq]; omega)

theorem pathPlace_last (hn : 2 ≤ n) : pathPlace hn ⟨n - 1, by omega⟩ = ⟨1, by omega⟩ :=
  Equiv.swap_apply_right _ _

/-- The path with `c` fatal vertices. -/
noncomputable def pathInstance (hn : 2 ≤ n) (hc : c + 1 ≤ n) : Instance n where
  graph := pathLabelled hn
  connected := (pathIso hn).connected_iff.mpr (connected_pathGraph.mpr (by omega))
  source := ⟨0, by omega⟩
  source_eq := rfl
  fatal := Finset.univ.filter fun x => n - c ≤ (pathPlace hn x : ℕ)
  source_safe := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pathPlace_zero]
    omega

theorem pathInstance_card_fatal (hn : 2 ≤ n) (hc : c + 1 ≤ n) :
    (pathInstance hn hc).fatal.card = c := by
  have h₁ : (pathInstance hn hc).fatal.card =
      (Finset.univ.filter fun x : Fin n => n - c ≤ (x : ℕ)).card :=
    Finset.card_equiv (pathPlace hn) fun x => by simp [pathInstance]
  have h₂ : ((Finset.univ.filter fun x : Fin n => n - c ≤ (x : ℕ)).map Fin.valEmbedding) =
      Finset.Ico (n - c) n := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨hx, x.isLt⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨x, h'⟩, h, rfl⟩
  rw [h₁, ← Finset.card_map Fin.valEmbedding, h₂, Nat.card_Ico]
  omega

theorem pathInstance_target_ne (hn : 2 ≤ n) (hc : c + 1 ≤ n) :
    (pathInstance hn hc).target ≠ (pathInstance hn hc).source := by
  simp only [Instance.target, pathInstance, ne_eq, Fin.mk.injEq]
  omega

theorem pathInstance_target_safe (hn : 2 ≤ n) (hc : c + 2 ≤ n) :
    (pathInstance (c := c) hn (by omega)).target ∈ (pathInstance (c := c) hn (by omega)).safe := by
  set I := pathInstance (c := c) hn (by omega) with hI
  have h₁ : I.graph.Adj I.source I.target := by
    change (pathGraph n).Adj (pathPlace hn ⟨0, _⟩) (pathPlace hn ⟨n - 1, _⟩)
    rw [pathPlace_zero, pathPlace_last, pathGraph_adj]
    simp
  have h₂ : I.target ∉ I.fatal := by
    simp only [hI, pathInstance, Instance.target, Finset.mem_filter, Finset.mem_univ, true_and,
      pathPlace_last]
    omega
  have h₃ := I.source_safe
  simp only [Instance.safe, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨.cons h₁ .nil, fun x hx => ?_⟩
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact h₃
  · exact h₂

theorem pathInstance_degree_le (hn : 2 ≤ n) (hc : c + 1 ≤ n) (v : Fin n) :
    (pathInstance hn hc).graph.degree v ≤ 2 := by
  have := pathGraph_degree_le (pathIso hn v)
  rwa [(pathIso hn).degree_eq v] at this

theorem pathInstance_cycleRank (hn : 2 ≤ n) (hc : c + 1 ≤ n) :
    cycleRank (pathInstance hn hc).graph = 0 :=
  (cycleRank_congr (pathIso hn)).trans (pathGraph_cycleRank (by omega))

theorem pathInstance_isCactus (hn : 2 ≤ n) (hc : c + 1 ≤ n) :
    IsCactus (pathInstance hn hc).graph :=
  (pathGraph_isCactus (by omega)).of_iso (pathIso hn)

theorem pathInstance_isPlanar (hn : 2 ≤ n) (hc : c + 1 ≤ n) :
    IsPlanar (pathInstance hn hc).graph :=
  pathGraph_isPlanar.of_iso (pathIso hn)

end FatalVertices
