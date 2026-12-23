import FatalVertices.Model

/-!
# The number of the dangerous edges

Let `d` be the number of the edges between `K` and the fatal vertices. We show that `d ≤ Δ c` if
the degrees are at most `Δ` (`boundary_le_degree`), that `d ≤ c + β(G)` for the cycle rank `β(G)`
(`boundary_le_cycleRank`), and that `d ≤ 2 c` for cacti (`boundary_le_cactus`).
-/

open scoped Classical

namespace FatalVertices

namespace Instance

variable {n : ℕ} (I : Instance n)

theorem boundary_eq_sum :
    I.boundary = ∑ b ∈ I.fatal, (I.safe.filter fun v => I.graph.Adj v b).card := by
  unfold boundary
  have : I.graph.interedges I.safe I.fatal =
      (I.safe ×ˢ I.fatal).filter fun p => I.graph.Adj p.1 p.2 := by
    ext ⟨v, b⟩
    rw [SimpleGraph.mem_interedges_iff, Finset.mem_filter, Finset.mem_product]
    simp only [and_assoc]
  rw [this, Finset.card_filter, Finset.sum_product_right]
  exact Finset.sum_congr rfl fun b _ => (Finset.card_filter _ _).symm

/-- `d ≤ Δ c`. -/
theorem boundary_le_degree {Δ : ℕ} (h : ∀ v, I.graph.degree v ≤ Δ) :
    I.boundary ≤ Δ * I.fatal.card := by
  rw [boundary_eq_sum, mul_comm, ← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun b _ =>
    le_trans (Finset.card_le_card fun v hv => ?_) (h b)
  rw [SimpleGraph.mem_neighborFinset]
  exact (Finset.mem_filter.mp hv).2.symm

theorem notMem_fatal_of_safe {v : Fin n} (hv : v ∈ I.safe) : v ∉ I.fatal := by
  simp only [safe, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  obtain ⟨p, hp⟩ := hv
  exact hp v p.end_mem_support

/-- Two vertices of `K` are joined by a path without fatal vertices. -/
theorem exists_safe_path {u v : Fin n} (hu : u ∈ I.safe) (hv : v ∈ I.safe) :
    ∃ p : I.graph.Walk u v, p.IsPath ∧ ∀ x ∈ p.support, x ∉ I.fatal := by
  simp only [safe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  obtain ⟨p, hp⟩ := hu
  obtain ⟨q, hq⟩ := hv
  refine ⟨(p.reverse.append q).bypass, SimpleGraph.Walk.bypass_isPath _, fun x hx => ?_⟩
  have := SimpleGraph.Walk.support_bypass_subset_support _ hx
  rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
    List.mem_reverse] at this
  exact this.elim (hp x) (hq x)

/-- `d ≤ 2 c` in a cactus. -/
theorem boundary_le_cactus (h : IsCactus I.graph) : I.boundary ≤ 2 * I.fatal.card := by
  rw [boundary_eq_sum, mul_comm, ← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun b hb => ?_
  by_contra hc
  obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := Finset.two_lt_card.mp (not_le.mp hc)
  rw [Finset.mem_filter] at hu hv hw
  obtain ⟨p, hp, hpC⟩ := I.exists_safe_path hu.1 hv.1
  obtain ⟨q, hq, hqC⟩ := I.exists_safe_path hu.1 hw.1
  have hbp : b ∉ p.support := fun h => hpC b h hb
  have hbq : b ∉ q.support := fun h => hqC b h hb
  -- the cycles through `u, v` and through `u, w`
  have cyc : ∀ {v} (p : I.graph.Walk u v) (hvb : I.graph.Adj v b), p.IsPath → b ∉ p.support →
      u ≠ v → (SimpleGraph.Walk.cons hu.2.symm (p.concat hvb)).IsCycle := by
    intro v p hvb hp hbp hne
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨hp.concat hbp hvb, ?_⟩
    rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
    rintro (h | h)
    · exact hbp (p.fst_mem_support_of_mem_edges h)
    · rw [Sym2.eq_swap, Sym2.congr_left] at h; exact hne h
  have h₁ := h.2 _ _ (cyc p hv.2 hp hbp huv) (cyc q hw.2 hq hbq huw) s(b, u) (by simp) (by simp)
    s(w, b)
  have h₂ : s(w, b) ∈ (SimpleGraph.Walk.cons hu.2.symm (p.concat hv.2)).edges :=
    h₁.mpr (by simp [SimpleGraph.Walk.edges_concat])
  rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_concat, List.concat_eq_append,
    List.mem_cons, List.mem_append, List.mem_singleton] at h₂
  rcases h₂ with h | h | h
  · rw [Sym2.eq_swap, Sym2.congr_right] at h; exact huw h.symm
  · exact hbp (p.snd_mem_support_of_mem_edges h)
  · rw [Sym2.congr_left] at h; exact hvw h.symm

/-- `d ≤ c + β(G)`. We remove the edges between `K` and the fatal vertices except for one edge at
every fatal vertex. The graph is still connected, so that it has at least `n - 1` edges. -/
theorem boundary_le_cycleRank :
    (I.boundary : ℤ) ≤ I.fatal.card + cycleRank I.graph := by
  -- one of the neighbours in `K`
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin n → Fin n, ∀ b ∈ I.fatal, (∃ v ∈ I.safe, I.graph.Adj v b) →
      φ b ∈ I.safe ∧ I.graph.Adj (φ b) b := by
    refine ⟨fun b => if h : ∃ v ∈ I.safe, I.graph.Adj v b then h.choose else b, fun b _ h => ?_⟩
    simp only [h, dite_true]
    exact h.choose_spec
  set E := I.graph.interedges I.safe I.fatal with hE
  set R := E.filter fun p => p.1 ≠ φ p.2 with hR
  set S : Finset (Sym2 (Fin n)) := R.image fun p => s(p.1, p.2) with hS
  have memE : ∀ {p : Fin n × Fin n}, p ∈ E ↔ p.1 ∈ I.safe ∧ p.2 ∈ I.fatal ∧ I.graph.Adj p.1 p.2 :=
    fun {p} => I.graph.mem_interedges_iff
  -- the pairs that remain
  have h₁ : (E.filter fun p => ¬ p.1 ≠ φ p.2).card ≤ I.fatal.card := by
    refine Finset.card_le_card_of_injOn Prod.snd (fun p hp => ?_) fun p hp q hq h => ?_
    · exact (memE.mp (Finset.mem_filter.mp hp).1).2.1
    · have hp := (Finset.mem_filter.mp hp).2
      have hq := (Finset.mem_filter.mp hq).2
      rw [not_not] at hp hq
      exact Prod.ext (by rw [hp, hq, h]) h
  have h₂ : R.card + (E.filter fun p => ¬ p.1 ≠ φ p.2).card = E.card :=
    Finset.card_filter_add_card_filter_not _
  have h₃ : S.card = R.card := by
    refine Finset.card_image_of_injOn fun p hp q hq h => ?_
    have hp := memE.mp (Finset.mem_filter.mp hp).1
    have hq := memE.mp (Finset.mem_filter.mp hq).1
    rcases Sym2.eq_iff.mp h with h | h
    · exact Prod.ext h.1 h.2
    · exact absurd hq.2.1 (h.1 ▸ I.notMem_fatal_of_safe hp.1)
  have memS : ∀ {u b : Fin n}, b ∈ I.fatal → s(u, b) ∈ S →
      u ∈ I.safe ∧ I.graph.Adj u b ∧ u ≠ φ b := by
    intro u b hb h
    obtain ⟨p, hp, h⟩ := Finset.mem_image.mp h
    have hp' := memE.mp (Finset.mem_filter.mp hp).1
    rcases Sym2.eq_iff.mp h with h | h
    · rw [← h.1, ← h.2]; exact ⟨hp'.1, hp'.2.2, (Finset.mem_filter.mp hp).2⟩
    · exact absurd hb (h.1 ▸ I.notMem_fatal_of_safe hp'.1)
  have hSE : S ⊆ I.graph.edgeFinset := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    rw [SimpleGraph.mem_edgeFinset]
    exact (memE.mp (Finset.mem_filter.mp hp).1).2.2
  -- the remaining graph is connected
  set G := I.graph.deleteEdges (S : Set (Sym2 (Fin n))) with hG
  have hadj : ∀ {u v}, G.Adj u v ↔ I.graph.Adj u v ∧ s(u, v) ∉ S := by
    intro u v; rw [hG, SimpleGraph.deleteEdges_adj, Finset.mem_coe]
  have hfat : ∀ {u v}, s(u, v) ∈ S → u ∈ I.fatal ∨ v ∈ I.fatal := by
    intro u v h
    obtain ⟨p, hp, h⟩ := Finset.mem_image.mp h
    have hp := memE.mp (Finset.mem_filter.mp hp).1
    rcases Sym2.eq_iff.mp h with h | h
    · exact .inr (h.2 ▸ hp.2.1)
    · exact .inl (h.2 ▸ hp.2.1)
  have r₁ : ∀ v ∈ I.safe, G.Reachable I.source v := by
    intro v hv
    simp only [safe, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨p, hp⟩ := hv
    have key : ∀ {u v} (p : I.graph.Walk u v), (∀ x ∈ p.support, x ∉ I.fatal) →
        G.Reachable u v := by
      intro u v p
      induction p with
      | nil => exact fun _ => .rfl
      | @cons u w v h p ih =>
          intro hp
          have : G.Adj u w :=
            hadj.mpr ⟨h, fun hc => (hfat hc).elim (hp u (by simp)) (hp w (by simp))⟩
          exact this.reachable.trans (ih fun x hx => hp x (by simp [hx]))
    exact key p hp
  have r₂ : ∀ b ∈ I.fatal, (∃ v ∈ I.safe, I.graph.Adj v b) → G.Reachable I.source b := by
    intro b hb h
    have h := hφ b hb h
    have : G.Adj (φ b) b := hadj.mpr ⟨h.2, fun hc => (memS hb hc).2.2 rfl⟩
    exact (r₁ _ h.1).trans this.reachable
  have hconn : G.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨I.source, fun v => ?_⟩
    obtain ⟨p⟩ := I.connected.preconnected I.source v
    have key : ∀ {u v} (p : I.graph.Walk u v), G.Reachable I.source u → G.Reachable I.source v := by
      intro u v p
      induction p with
      | nil => exact id
      | @cons u w v h p ih =>
          intro hu
          refine ih ?_
          by_cases hc : s(u, w) ∈ S
          · by_cases hw : w ∈ I.fatal
            · exact r₂ w hw ⟨u, (memS hw hc).1, h⟩
            · have hu' : u ∈ I.fatal := (hfat hc).resolve_right hw
              rw [Sym2.eq_swap] at hc
              exact r₁ w (memS hu' hc).1
          · exact hu.trans (hadj.mpr ⟨h, hc⟩).reachable
    exact key p .rfl
  have hcard := hconn.card_vert_le_card_edgeSet_add_one
  have hedge : Nat.card G.edgeSet = I.graph.edgeFinset.card - S.card := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, ← Finset.card_sdiff_of_subset hSE]
    congr 1
    ext e
    induction e with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, hadj, Finset.mem_sdiff,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  have hSE' := Finset.card_le_card hSE
  rw [hedge, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
  have hd : I.boundary = E.card := rfl
  rw [cycleRank, Fintype.card_fin, hd]
  omega

end Instance

end FatalVertices
