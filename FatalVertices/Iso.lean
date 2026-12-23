import FatalVertices.Model

/-!
# Isomorphic graphs

The classes of graphs in the theorems do not depend on the names of the vertices.
-/

open scoped Classical

namespace FatalVertices

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

theorem IsPlanar.of_iso (φ : G ≃g H) (h : IsPlanar H) : IsPlanar G := by
  obtain ⟨f, h₁, h₂, h₃⟩ := h
  refine ⟨f ∘ φ, h₁.comp φ.injective, fun u v w huv hw => ?_,
    fun u v u' v' huv huv' hne x hx hx' => ?_⟩
  · exact (h₂ _ _ _ (φ.map_adj_iff.mpr huv) hw).imp (fun h => φ.injective h) fun h => φ.injective h
  · obtain ⟨w, hw, hw', hx⟩ := h₃ _ _ _ _ (φ.map_adj_iff.mpr huv) (φ.map_adj_iff.mpr huv')
      (fun h => hne (Sym2.map.injective φ.injective (by simpa using h))) x hx hx'
    obtain ⟨w, rfl⟩ := φ.surjective w
    exact ⟨w, hw.imp (fun h => φ.injective h) fun h => φ.injective h,
      hw'.imp (fun h => φ.injective h) fun h => φ.injective h, hx⟩

theorem IsCactus.of_iso (φ : G ≃g H) (h : IsCactus H) : IsCactus G := by
  refine ⟨φ.connected_iff.mpr h.1, fun u v p q hp hq e hep heq e' => ?_⟩
  have hinj : Function.Injective (Sym2.map φ.toHom) := Sym2.map.injective φ.injective
  have key : ∀ {u v : V} (p : G.Walk u v) e,
      Sym2.map φ.toHom e ∈ (p.map φ.toHom).edges ↔ e ∈ p.edges := by
    intro u v p e
    rw [SimpleGraph.Walk.edges_map, List.mem_map_of_injective hinj]
  rw [← key p, ← key q]
  exact h.2 (p.map φ.toHom) (q.map φ.toHom) (hp.map φ.injective) (hq.map φ.injective)
    (Sym2.map φ.toHom e) ((key p e).mpr hep) ((key q e).mpr heq) _

theorem cycleRank_congr [Fintype V] [Fintype W] (φ : G ≃g H) : cycleRank G = cycleRank H := by
  unfold cycleRank
  rw [φ.card_edgeFinset_eq, Fintype.card_congr φ.toEquiv]

end FatalVertices
