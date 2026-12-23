import FatalVertices.Layout

/-!
# The construction gives cacti

If every vertex of a connected graph has at most two edges that are not bridges, then the graph
is a cactus (`isCactus_of_card_le`). This holds for the graph `layout` if every block has at most
two forks (`layout_isCactus`): a fork with three edges is the first or the last one of its block,
and then the edge before it or the correct corridor after it is a bridge.
-/

open scoped Classical

namespace FatalVertices

section General

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The neighbours of a vertex of a cycle on this cycle are all neighbours to which no bridge
leads, if there are at most two of them. -/
theorem mem_edges_iff_of_card_le {u v w : V} {p : G.Walk u u} (hp : p.IsCycle)
    (hv : v ∈ p.support)
    (h : (Finset.univ.filter fun w => G.Adj v w ∧ ¬ G.IsBridge s(v, w)).card ≤ 2) :
    s(v, w) ∈ p.edges ↔ G.Adj v w ∧ ¬ G.IsBridge s(v, w) := by
  have h₁ : p.toSubgraph.neighborSet v ⊆
      ((Finset.univ.filter fun w => G.Adj v w ∧ ¬ G.IsBridge s(v, w) : Finset V) : Set V) := by
    intro w hw
    rw [SimpleGraph.Subgraph.mem_neighborSet, SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges] at hw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨p.adj_of_mem_edges hw, fun hb => hb.notMem_edges_of_isCycle hp hw⟩
  have h₂ := hp.ncard_neighborSet_toSubgraph_eq_two hv
  have h₃ := Set.eq_of_subset_of_ncard_le h₁ (by rw [h₂, Set.ncard_coe_finset]; exact h)
  have h₄ : w ∈ p.toSubgraph.neighborSet v ↔ G.Adj v w ∧ ¬ G.IsBridge s(v, w) := by
    rw [h₃]; simp
  rw [← h₄, SimpleGraph.Subgraph.mem_neighborSet, SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges]

theorem isCactus_of_card_le (hG : G.Connected)
    (h : ∀ v, (Finset.univ.filter fun w => G.Adj v w ∧ ¬ G.IsBridge s(v, w)).card ≤ 2) :
    IsCactus G := by
  refine ⟨hG, ?_⟩
  -- a cycle `q` that has a common edge with a cycle `p` does not leave `p`
  have key : ∀ {u v : V} (p : G.Walk u u) (q : G.Walk v v), p.IsCycle → q.IsCycle →
      ∀ e, e ∈ p.edges → e ∈ q.edges → ∀ e' ∈ q.edges, e' ∈ p.edges := by
    intro u v p q hp hq e hep heq
    have walk : ∀ {x y : V} (r : G.Walk x y), r.edges ⊆ q.edges → x ∈ p.support →
        r.edges ⊆ p.edges := by
      intro x y r
      induction r with
      | nil => intro _ _; simp
      | @cons x z y hxz r ih =>
          intro hr hx
          rw [SimpleGraph.Walk.edges_cons, List.cons_subset] at hr
          have hxq := q.fst_mem_support_of_mem_edges hr.1
          have h₁ : s(x, z) ∈ p.edges :=
            (mem_edges_iff_of_card_le hp hx (h x)).mpr
              ((mem_edges_iff_of_card_le hq hxq (h x)).mp hr.1)
          rw [SimpleGraph.Walk.edges_cons, List.cons_subset]
          exact ⟨h₁, ih hr.2 (p.snd_mem_support_of_mem_edges h₁)⟩
    induction e with
    | _ x y =>
      have hxp := p.fst_mem_support_of_mem_edges hep
      have hxq := q.fst_mem_support_of_mem_edges heq
      have hrot : ∀ e', e' ∈ (q.rotate x hxq).edges ↔ e' ∈ q.edges := fun e' =>
        (q.rotate_edges x hxq).mem_iff
      intro e' he'
      exact walk (q.rotate x hxq) (fun e he => (hrot e).mp he) hxp ((hrot e').mpr he')
  intro u v p q hp hq e hep heq e'
  exact ⟨key q p hq hp e heq hep e', key p q hp hq e hep heq e'⟩

omit [Fintype V] in
/-- If only one edge leaves a set, then this edge is a bridge. -/
theorem isBridge_of_cut {v w : V} (S : Set V) (hv : v ∈ S) (hw : w ∉ S)
    (h : ∀ x y, G.Adj x y → x ∈ S → y ∉ S → s(x, y) = s(v, w)) : G.IsBridge s(v, w) := by
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨p⟩
  obtain ⟨d, -, h₁, h₂⟩ := p.exists_boundary_dart S hv hw
  have := d.adj
  rw [SimpleGraph.deleteEdges_adj] at this
  exact this.2 (h _ _ this.1 h₁ h₂)

end General

/-! ### Blocks with at most two forks -/

variable {D L m : ℕ} {β : Fin D → Bool} {ℓ : Fin D → Bool → Fin L} {ρ : Fin D → Fin D}

/-- No block contains forks before and after the end of the corridors at `j`. -/
def Cut (ρ : Fin D → Fin D) (j : Fin D) : Prop := ∀ i, (i ≤ j → ρ i ≤ j) ∧ (j < i → j < ρ i)

theorem cut_of_ne (hmono : Monotone ρ) (hρ : ∀ i, ρ (ρ i) = ρ i) {j : Fin D}
    (h : ∀ i, j < i → ρ i ≠ ρ j) : Cut ρ j := by
  have hj : ρ j ≤ j := by
    by_contra hc
    exact h (ρ j) (not_le.mp hc) (hρ j)
  refine fun i => ⟨fun hi => (hmono hi).trans hj, fun hi => ?_⟩
  by_contra hc
  have h₁ := hmono (not_lt.mp hc)
  rw [hρ] at h₁
  exact h i hi (le_antisymm h₁ (hmono hi.le))

/-- If every block has at most two forks, then there is no block that contains two successive forks
and a later one. -/
theorem cut_or_cut (hmono : Monotone ρ) (hρ : ∀ i, ρ (ρ i) = ρ i)
    (h2 : ∀ j, (Finset.univ.filter fun i => ρ i = j).card ≤ 2) {j j' : Fin D}
    (hj : (j' : ℕ) = j + 1) : Cut ρ j ∨ Cut ρ j' := by
  by_cases h : ∀ i, j < i → ρ i ≠ ρ j
  · exact .inl (cut_of_ne hmono hρ h)
  · right
    push Not at h
    obtain ⟨i, hi, hij⟩ := h
    have h₁ : ρ j' = ρ j := by
      refine le_antisymm ?_ (hmono (Fin.le_def.mpr (by omega)))
      rw [← hij]
      exact hmono (Fin.le_def.mpr (by rw [Fin.lt_def] at hi; omega))
    refine cut_of_ne hmono hρ fun i' hi' hc => ?_
    refine absurd (h2 (ρ j)) (not_le.mpr (Finset.two_lt_card.mpr
      ⟨j, by simp, j', by simp [h₁], i', by simp [hc, h₁], ?_, ?_, ?_⟩))
    · intro h; rw [h] at hj; omega
    · intro h; rw [Fin.lt_def, ← h] at hi'; omega
    · exact hi'.ne

/-- The positions before the fork at the end of the correct corridor of `j`. -/
def BeforeFork (β : Fin D → Bool) (ℓ : Fin D → Bool → Fin L) (j : Fin D) : Pos D L → Prop
  | .src => True
  | .cor i a h => i ≤ j ∧ ¬(i = j ∧ a = β j ∧ (h : ℕ) = ℓ j a + 1)

/-- The positions before the correct corridor of `j`. -/
def BeforeCorrect (β : Fin D → Bool) (j : Fin D) : Pos D L → Prop
  | .src => True
  | .cor i a _ => i < j ∨ i = j ∧ a = !β j

theorem Arc.beforeFork {j : Fin D} (hc : Cut ρ j) {p q : Pos D L} (h : Arc β ℓ ρ p q) :
    (BeforeFork β ℓ j q → BeforeFork β ℓ j p) ∧ (BeforeFork β ℓ j p → ¬ BeforeFork β ℓ j q →
      q = .cor j (β j) (ℓ j (β j)).succ) := by
  cases q with
  | src => cases p <;> exact h.elim
  | cor i' a' k' =>
    cases p with
    | src =>
      simp only [Arc] at h
      refine ⟨fun _ => trivial, fun _ hq => absurd ?_ hq⟩
      simp only [BeforeFork, Fin.le_def]
      omega
    | cor i a k =>
      have hc := hc i
      simp only [Arc] at h
      simp only [BeforeFork, Pos.cor.injEq, Fin.ext_iff, Fin.val_succ]
      simp only [Fin.le_def, Fin.lt_def] at hc ⊢
      rcases h with ⟨rfl, rfl, h₁, h₂⟩ | ⟨rfl, h₁, rfl, rfl, h₂⟩ | ⟨rfl, h₁, h₂, h₃⟩
      · constructor
        · rintro ⟨h₃, h₄⟩
          refine ⟨h₃, ?_⟩
          rintro ⟨h₅, h₆, h₇⟩
          have : i' = j := Fin.ext h₅
          subst this
          rcases h₂ with h₂ | h₂ <;> omega
        · rintro ⟨h₃, h₄⟩ h₅
          have h₆ : (i' : ℕ) = j ∧ a' = β j ∧ (k' : ℕ) = ℓ j a' + 1 := by
            by_contra hc'; exact h₅ ⟨h₃, hc'⟩
          obtain ⟨h₇, rfl, h₈⟩ := h₆
          exact ⟨h₇, rfl, h₈⟩
      · constructor
        · rintro ⟨h₃, -⟩
          refine ⟨?_, ?_⟩
          · by_contra hc'; have := hc.2 (by omega); omega
          · rintro ⟨h₅, h₆, -⟩
            have : i = j := Fin.ext h₅
            subst this
            simp at h₆
        · rintro ⟨h₃, -⟩ h₅
          refine absurd ⟨hc.1 h₃, ?_⟩ h₅
          rintro ⟨h₆, h₇, -⟩
          rw [Fin.ext h₆] at h₇
          simp at h₇
      · constructor
        · rintro ⟨h₄, -⟩
          refine ⟨by omega, ?_⟩
          rintro ⟨h₅, -⟩
          omega
        · rintro ⟨h₄, h₅⟩ h₆
          exfalso
          have hne : (i : ℕ) ≠ j := by
            intro h
            have : i = j := Fin.ext h
            subst this
            exact h₅ ⟨rfl, rfl, h₁⟩
          exact h₆ ⟨by omega, by rintro ⟨-, -, h⟩; omega⟩

theorem Arc.beforeCorrect {j : Fin D} (hc : Cut ρ j) {p q : Pos D L} (h : Arc β ℓ ρ p q) :
    (BeforeCorrect β j q → BeforeCorrect β j p) ∧ (BeforeCorrect β j p → ¬ BeforeCorrect β j q →
      q = .cor j (β j) 0) := by
  cases q with
  | src => cases p <;> exact h.elim
  | cor i' a' k' =>
    cases p with
    | src =>
      simp only [Arc] at h
      refine ⟨fun _ => trivial, fun _ hq => ?_⟩
      simp only [BeforeCorrect, not_or, Fin.lt_def] at hq
      have h₁ : i' = j := Fin.ext (by omega)
      subst h₁
      have h₂ : a' = β i' := by
        have := hq.2
        cases a' <;> cases h : β i' <;> simp_all
      have h₃ : k' = 0 := Fin.ext h.2
      rw [h₂, h₃]
    | cor i a k =>
      have hc := hc i
      simp only [Arc] at h
      simp only [BeforeCorrect]
      simp only [Fin.le_def, Fin.lt_def] at hc ⊢
      rcases h with ⟨rfl, rfl, h₁, h₂⟩ | ⟨rfl, h₁, rfl, rfl, h₂⟩ | ⟨rfl, h₁, h₂, h₃⟩
      · exact ⟨id, fun h h' => absurd h h'⟩
      · have h₃ : ∀ i : Fin D, ((i : ℕ) < j ∨ i = j ∧ (!β i) = !β j) ↔ (i : ℕ) ≤ j := by
          intro i
          constructor
          · rintro (h | ⟨rfl, -⟩) <;> omega
          · intro h
            rcases Nat.lt_or_ge i j with h' | h'
            · exact .inl h'
            · have : i = j := Fin.ext (by omega)
              subst this; exact .inr ⟨rfl, rfl⟩
        rw [h₃, h₃]
        refine ⟨fun h => ?_, fun h h' => absurd (hc.1 h) h'⟩
        by_contra hc'; have := hc.2 (by omega); omega
      · constructor
        · rintro (h | ⟨rfl, -⟩) <;> left <;> omega
        · intro h h'
          rw [not_or] at h'
          have h₄ : (i : ℕ) < j := by
            rcases h with h | ⟨rfl, h⟩
            · exact h
            · simp at h
          have h₅ : i' = j := Fin.ext (by omega)
          subst h₅
          have h₆ : a' = β i' := by
            have := h'.2
            cases a' <;> cases h : β i' <;> simp_all
          have h₇ : k' = 0 := Fin.ext h₃
          rw [h₆, h₇]

/-- A set of positions that is left by one arc only gives a bridge of the graph. -/
theorem layout_isBridge {S : Pos D L → Prop} {x y : Vert β ℓ ρ m} (hxy : ArcV x y)
    (hy : ¬ FatalV y) {p q : Pos D L} (hp : ∃ h, x = .inl ⟨p, h⟩) (hq : ∃ h, y = .inl ⟨q, h⟩)
    (hpS : S p) (hqS : ¬ S q) (hend : ∀ p, IsEnd β ℓ p → ¬ S p)
    (h : ∀ p' q', Arc β ℓ ρ p' q' → (S q' → S p') ∧ (S p' → ¬ S q' → q' = q)) :
    (layout β ℓ ρ m).IsBridge s(x, y) := by
  obtain ⟨hp, rfl⟩ := hp
  obtain ⟨hq, rfl⟩ := hq
  refine isBridge_of_cut {z | ∃ p h, z = .inl ⟨p, h⟩ ∧ S p} ⟨p, hp, rfl, hpS⟩ ?_ ?_
  · rintro ⟨q', _, h, hS⟩
    have := congrArg Subtype.val (Sum.inl.inj h)
    exact hqS (by rw [show q = q' from this]; exact hS)
  · rintro a b hab ⟨p', hp', rfl, hpS'⟩ hb
    have hb' : ∀ q' h, b = .inl ⟨q', h⟩ → ¬ S q' := fun q' h e hS => hb ⟨q', h, e, hS⟩
    rcases hab with hab | hab
    · match b, hab, hb' with
      | .inl ⟨q', hq'⟩, hab, hb' =>
          have e : q' = q := (h p' q' hab).2 hpS' (hb' q' hq' rfl)
          subst e
          rw [hab.unique_left hy hxy]
      | .inr k, hab, _ => exact absurd hpS' (hend _ hab.1)
    · match b, hab, hb' with
      | .inl ⟨q', hq'⟩, hab, hb' => exact absurd ((h q' p' hab).1 hpS') (hb' q' hq' rfl)

/-- If every block has at most two forks, then the graph of the construction is a cactus. -/
theorem layout_isCactus (hD : 0 < D) (hmono : Monotone ρ) (hρ : ∀ i, ρ (ρ i) = ρ i)
    (h2 : ∀ j, (Finset.univ.filter fun i => ρ i = j).card ≤ 2) : IsCactus (layout β ℓ ρ m) := by
  refine isCactus_of_card_le (layout_connected hD) fun x => ?_
  have hsub : (Finset.univ.filter fun w => (layout β ℓ ρ m).Adj x w ∧
      ¬ (layout β ℓ ρ m).IsBridge s(x, w)) ⊆
      (Finset.univ.filter fun y => ArcV y x) ∪ (Finset.univ.filter fun y => ArcV x y) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, layout_adj] at hy ⊢
    exact hy.1.symm
  by_cases hf : FatalV x
  · have h₂ : (Finset.univ.filter fun y => ArcV x y) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      exact fun y _ h => h.not_fatal_left hf
    rw [h₂, Finset.union_empty] at hsub
    exact (Finset.card_le_card hsub).trans (card_in_le_block h2 hf)
  by_cases hk : ForkV x
  swap
  · refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    have h₁ := card_in_le_one hf
    have h₂ := card_out_le_one hk
    omega
  match x, hf, hk, hsub with
  | .inl ⟨.src, hu⟩, hf, hk, hsub =>
      have h₁ : (Finset.univ.filter fun y : Vert β ℓ ρ m => ArcV y (.inl ⟨.src, hu⟩)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        exact fun y _ h => not_arcV_src h
      rw [h₁, Finset.empty_union] at hsub
      exact (Finset.card_le_card hsub).trans card_out_le_two
  | .inl ⟨.cor j a k, hu⟩, hf, hk, hsub =>
      obtain ⟨⟨rfl, hk⟩, hne⟩ := hk
      have hjD : (j : ℕ) + 1 < D := by
        have := j.isLt
        by_contra hc
        exact hne ⟨by omega, rfl, hk⟩
      have hkk : k = (ℓ j (β j)).succ := Fin.ext (by simpa using hk)
      rcases cut_or_cut (j' := ⟨j + 1, hjD⟩) hmono hρ h2 rfl with hc | hc
      · -- the edge before the fork is a bridge
        refine (Finset.card_le_card fun y hy => ?_).trans (card_out_le_two (x := .inl ⟨_, hu⟩))
        have hy' := hsub hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hy hy' ⊢
        refine hy'.resolve_left fun hyx => hy.2 ?_
        rw [Sym2.eq_swap]
        match y, hyx with
        | .inl ⟨p, hp⟩, hyx =>
          refine layout_isBridge (S := BeforeFork β ℓ j) hyx hf ⟨hp, rfl⟩ ⟨hu, rfl⟩ ?_ ?_ ?_
            fun p' q' h => ?_
          · change Arc β ℓ ρ p _ at hyx
            cases p with
            | src => trivial
            | cor i b k' =>
              simp only [Arc] at hyx
              simp only [BeforeFork]
              rcases hyx with ⟨rfl, rfl, h, -⟩ | ⟨-, -, -, h, -⟩ | ⟨-, -, -, h⟩
              · refine ⟨le_rfl, ?_⟩
                rintro ⟨-, -, h'⟩; omega
              · simp at h
              · omega
          · exact fun h => h.2 ⟨rfl, rfl, hk⟩
          · intro p hp hS
            cases p with
            | src => exact hp
            | cor i b k' => have := hp.1; have := Fin.le_def.mp hS.1; omega
          · rw [hkk]; exact h.beforeFork hc
      · -- the first edge of the correct corridor after the fork is a bridge
        set w₁ : Vert β ℓ ρ m :=
          .inl ⟨.cor ⟨j + 1, hjD⟩ (β ⟨j + 1, hjD⟩) 0, .inl (by simp)⟩ with hw₁
        have hxw : ArcV (.inl ⟨.cor j (β j) k, hu⟩) w₁ := .inr (.inr ⟨rfl, hk, rfl, rfl⟩)
        have hb : (layout β ℓ ρ m).IsBridge s(.inl ⟨.cor j (β j) k, hu⟩, w₁) := by
          refine layout_isBridge (S := BeforeCorrect β ⟨j + 1, hjD⟩) hxw ?_ ⟨hu, rfl⟩ ⟨_, rfl⟩
            ?_ ?_ ?_ fun p' q' h => h.beforeCorrect hc
          · rintro ⟨h, -⟩; simp at h
          · exact .inl (by simp [Fin.lt_def])
          · simp [BeforeCorrect]
          · intro p hp hS
            cases p with
            | src => exact hp
            | cor i b k' =>
                have h₁ := hp.1
                rcases hS with hS | ⟨rfl, hS⟩
                · simp only [Fin.lt_def] at hS; omega
                · have := hp.2.1; rw [hS] at this; simp at this
        have h₁ := card_in_le_one hf
        have h₂ : ((Finset.univ.filter fun y => ArcV (.inl ⟨.cor j (β j) k, hu⟩) y).erase w₁).card
            ≤ 1 := by
          rw [Finset.card_erase_of_mem (by simpa using hxw)]
          have := card_out_le_two (x := (.inl ⟨.cor j (β j) k, hu⟩ : Vert β ℓ ρ m))
          omega
        refine (Finset.card_le_card fun y hy => ?_).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add h₁ h₂))
        have hy' := hsub hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_erase] at hy hy' ⊢
        refine hy'.imp id fun h => ⟨?_, h⟩
        rintro rfl
        exact hy.2 hb

end FatalVertices
