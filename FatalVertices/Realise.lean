import FatalVertices.Average
import FatalVertices.Boundary
import FatalVertices.Cactus
import FatalVertices.Iso
import FatalVertices.Planar

/-!
# The random instances

A choice `β, ℓ` of the bits and lengths and a labelling `f` of the positions determine an instance
with `n` vertices: the labels that are not used in the corridors are given in increasing order to
the additional vertices, so that the target `n - 1` is the last one of them. We show that the graph
belongs to the classes in the theorem, and that a walk of a strategy on this instance gives a
walk on `corridors β ℓ ρ` until it gets to the end of the last correct corridor.
-/

open scoped Classical

namespace FatalVertices

variable {D L n : ℕ} {s₀ t₀ : Fin n}

section Labels

variable (β : Fin D → Bool) (ℓ : Fin D → Bool → Fin L) (ρ : Fin D → Fin D)
  (f : Labelling D L s₀ t₀)

/-- The labels that are not used in the corridors. -/
noncomputable def extras : Finset (Fin n) :=
  Finset.univ.filter fun x => ∀ p, Used β ℓ ρ p → f.1 p ≠ x

/-- The label of a vertex. -/
noncomputable def labelFun : Vert β ℓ ρ (extras β ℓ ρ f).card → Fin n
  | .inl p => f.1 p.1
  | .inr k => (extras β ℓ ρ f).orderEmbOfFin rfl k

theorem labelFun_bijective : Function.Bijective (labelFun β ℓ ρ f) := by
  have hex : ∀ k p, Used β ℓ ρ p → f.1 p ≠ (extras β ℓ ρ f).orderEmbOfFin rfl k := fun k =>
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (extras β ℓ ρ f) rfl k)).2
  constructor
  · rintro (⟨p, hp⟩ | k) (⟨q, hq⟩ | k') h
    · exact congrArg _ (Subtype.ext (f.1.injective h))
    · exact absurd h (hex k' p hp)
    · exact absurd h.symm (hex k q hq)
    · exact congrArg _ (((extras β ℓ ρ f).orderEmbOfFin rfl).injective h)
  · intro x
    by_cases hx : ∃ p, Used β ℓ ρ p ∧ f.1 p = x
    · obtain ⟨p, hp, rfl⟩ := hx
      exact ⟨.inl ⟨p, hp⟩, rfl⟩
    · have : x ∈ Set.range ((extras β ℓ ρ f).orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin, Finset.mem_coe, extras, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, fun p hp h => hx ⟨p, hp, h⟩⟩
      obtain ⟨k, rfl⟩ := this
      exact ⟨.inr k, rfl⟩

/-- The labels as a bijection. -/
noncomputable def label : Vert β ℓ ρ (extras β ℓ ρ f).card ≃ Fin n :=
  Equiv.ofBijective _ (labelFun_bijective β ℓ ρ f)

/-- The graph on the labels. -/
noncomputable def labelGraph : SimpleGraph (Fin n) :=
  (layout β ℓ ρ (extras β ℓ ρ f).card).comap (label β ℓ ρ f).symm

/-- The graph on the labels is isomorphic to the graph of the construction. -/
noncomputable def labelIso : labelGraph β ℓ ρ f ≃g layout β ℓ ρ (extras β ℓ ρ f).card :=
  SimpleGraph.Iso.comap (label β ℓ ρ f).symm _

theorem label_src : label β ℓ ρ f srcV = s₀ := f.2.1

theorem label_symm_src : (label β ℓ ρ f).symm s₀ = srcV := by
  rw [Equiv.symm_apply_eq, label_src]

/-- The instance that belongs to a choice of the bits, the lengths and the labels. -/
noncomputable def realise (hD : 0 < D) (hs : (s₀ : ℕ) = 0) : Instance n where
  graph := labelGraph β ℓ ρ f
  connected := (labelIso β ℓ ρ f).connected_iff.mpr (layout_connected hD)
  source := s₀
  source_eq := hs
  fatal := Finset.univ.filter fun x => FatalV ((label β ℓ ρ f).symm x)
  source_safe := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, label_symm_src]
    exact id

end Labels

section Realise

variable {β : Fin D → Bool} {ℓ : Fin D → Bool → Fin L} {ρ : Fin D → Fin D}
  {f : Labelling D L s₀ t₀} {hD : 0 < D} {hs : (s₀ : ℕ) = 0}

theorem label_symm_used {p : Pos D L} (hp : Used β ℓ ρ p) :
    (label β ℓ ρ f).symm (f.1 p) = .inl ⟨p, hp⟩ := by
  rw [Equiv.symm_apply_eq]; rfl

/-! ### The classes of graphs -/

theorem realise_degree_le {M : ℕ} (hM : ∀ j, (Finset.univ.filter fun i => ρ i = j).card ≤ M)
    (h3 : 3 ≤ M) (v : Fin n) : (realise β ℓ ρ f hD hs).graph.degree v ≤ M := by
  have := layout_degree_le hM h3 (labelIso β ℓ ρ f v)
  rwa [(labelIso β ℓ ρ f).degree_eq v] at this

theorem realise_isPlanar (hmono : Monotone ρ) (hρ : ∀ i, ρ (ρ i) = ρ i) :
    IsPlanar (realise β ℓ ρ f hD hs).graph :=
  (layout_isPlanar hmono hρ).of_iso (labelIso β ℓ ρ f)

theorem realise_isCactus (hmono : Monotone ρ) (hρ : ∀ i, ρ (ρ i) = ρ i)
    (h2 : ∀ j, (Finset.univ.filter fun i => ρ i = j).card ≤ 2) :
    IsCactus (realise β ℓ ρ f hD hs).graph :=
  (layout_isCactus hD hmono hρ h2).of_iso (labelIso β ℓ ρ f)

theorem realise_cycleRank_le : cycleRank (realise β ℓ ρ f hD hs).graph ≤
    D - (Finset.univ.filter fun i => ρ i = i).card := by
  rw [show (realise β ℓ ρ f hD hs).graph = labelGraph β ℓ ρ f from rfl,
    cycleRank_congr (labelIso β ℓ ρ f), cycleRank]
  have := layout_card_edges_le (β := β) (ℓ := ℓ) (ρ := ρ) (m := (extras β ℓ ρ f).card) hD
  omega

theorem mem_realise_fatal {x : Fin n} :
    x ∈ (realise β ℓ ρ f hD hs).fatal ↔ FatalV ((label β ℓ ρ f).symm x) := by
  simp [realise]

theorem realise_card_fatal : (realise β ℓ ρ f hD hs).fatal.card =
    (Finset.univ.filter fun i => ρ i = i).card := by
  rw [← card_fatalV (β := β) (ℓ := ℓ) (ρ := ρ) (m := (extras β ℓ ρ f).card)]
  refine Finset.card_equiv (label β ℓ ρ f).symm fun x => ?_
  rw [mem_realise_fatal]; simp

theorem mem_safe_of_adj {I : Instance n} {u v : Fin n} (hu : u ∈ I.safe) (h : I.graph.Adj u v)
    (hv : v ∉ I.fatal) : v ∈ I.safe := by
  simp only [Instance.safe, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  obtain ⟨p, hp⟩ := hu
  refine ⟨p.concat h, fun x hx => ?_⟩
  have hx' : x ∈ p.support ∨ x = v := by
    simpa [SimpleGraph.Walk.support_concat] using hx
  rcases hx' with hx | rfl
  · exact hp x hx
  · exact hv

theorem source_mem_safe' (I : Instance n) : I.source ∈ I.safe := by
  simp only [Instance.safe, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨.nil, by simpa using I.source_safe⟩

/-- All vertices that are not fatal can be reached safely. -/
theorem realise_safe (x : Fin n) :
    x ∈ (realise β ℓ ρ f hD hs).safe ↔ x ∉ (realise β ℓ ρ f hD hs).fatal := by
  constructor
  · exact fun h => (realise β ℓ ρ f hD hs).notMem_fatal_of_safe h
  · intro h
    have key : ∀ y : Vert β ℓ ρ (extras β ℓ ρ f).card, ¬ FatalV y →
        label β ℓ ρ f y ∈ (realise β ℓ ρ f hD hs).safe := by
      refine safe_induction hD ?_ fun x y hx hxy hy => mem_safe_of_adj hx ?_ ?_
      · rw [label_src]; exact source_mem_safe' (realise β ℓ ρ f hD hs)
      · change (layout β ℓ ρ _).Adj ((label β ℓ ρ f).symm _) ((label β ℓ ρ f).symm _)
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact .inl hxy
      · rw [mem_realise_fatal, Equiv.symm_apply_apply]; exact hy
    have := key ((label β ℓ ρ f).symm x) (by rwa [mem_realise_fatal] at h)
    rwa [Equiv.apply_symm_apply] at this

theorem realise_card_safe : (realise β ℓ ρ f hD hs).safe.card =
    n - (Finset.univ.filter fun i => ρ i = i).card := by
  have : (realise β ℓ ρ f hD hs).safe = (realise β ℓ ρ f hD hs).fatalᶜ := by
    ext x; rw [realise_safe, Finset.mem_compl]
  rw [this, Finset.card_compl, Fintype.card_fin, realise_card_fatal]

theorem last_mem_safe : t₀ ∈ (realise β ℓ ρ f hD hs).safe := by
  rw [realise_safe, mem_realise_fatal]
  cases h : (label β ℓ ρ f).symm t₀ with
  | inl p =>
      rw [Equiv.symm_apply_eq] at h
      exact absurd h.symm (f.2.2 p.1)
  | inr k => exact id

/-! ### Walks -/

/-- The row of a used position before the end of the last correct corridor. -/
theorem realise_row (hρ : ∀ i, ρ (ρ i) = ρ i) {p : Pos D L} (hp : Used β ℓ ρ p)
    (hend : ¬ IsEnd β ℓ p) : (realise β ℓ ρ f hD hs).world.row (f.1 p) =
      ((corridors β ℓ ρ).row p).map f.1 := by
  ext y
  simp only [Instance.world, SimpleGraph.mem_neighborFinset, Finset.mem_map, mem_row]
  change (layout β ℓ ρ _).Adj ((label β ℓ ρ f).symm _) ((label β ℓ ρ f).symm y) ↔ _
  rw [label_symm_used hp]
  constructor
  · intro h
    cases hy : (label β ℓ ρ f).symm y with
    | inl q =>
        rw [hy] at h
        rw [Equiv.symm_apply_eq] at hy
        exact ⟨q.1, h, hy.symm⟩
    | inr k =>
        rw [hy] at h
        rcases h with h | h
        · exact absurd h.1 hend
        · exact h.elim
  · rintro ⟨q, h, rfl⟩
    have hq : Used β ℓ ρ q := h.elim (fun h => h.used_right hρ) fun h => h.used_left
    rw [label_symm_used hq]
    exact h

/-- A walk on the instance is a walk on the corridors, as long as the walker does not leave the end
of the last correct corridor. -/
theorem lift_run (hρ : ∀ i, ρ (ρ i) = ρ i) {σ : Policy (Fin n)} {us : List (Fin n)}
    (h : (realise β ℓ ρ f hD hs).world.Run σ s₀ us) (hend : ∀ p, IsEnd β ℓ p → f.1 p ∉ us.tail) :
    ∃ ps : List (Pos D L), us = ps.map f.1 ∧ (corridors β ℓ ρ).Run (pull f.1 σ) .src ps ∧
      ∀ p ∈ ps, Used β ℓ ρ p := by
  induction h with
  | start =>
      exact ⟨[.src], by simp [f.2.1], .start, fun p hp => by
        rw [List.mem_singleton.mp hp]; trivial⟩
  | @move v vs w h₁ h₂ h₃ h₄ ih =>
      simp only [List.tail_cons] at hend
      obtain ⟨ps, hps, hr, hu⟩ := ih fun p hp hc => hend p hp (List.mem_cons_of_mem _ hc)
      cases ps with
      | nil => simp at hps
      | cons p ps =>
        have hview : (realise β ℓ ρ f hD hs).world.view (v :: vs) =
            ((corridors β ℓ ρ).view (p :: ps)).map fun e => (f.1 e.1, e.2.map f.1) := by
          rw [hps]
          simp only [World.view, List.map_map]
          refine List.map_congr_left fun q hq => ?_
          simp only [Function.comp_apply]
          rw [realise_row hρ (hu q hq) fun hc => hend q hc
            (by rw [hps]; exact List.mem_map_of_mem hq)]
        obtain ⟨rfl, rfl⟩ := List.cons.inj hps
        have hp : Used β ℓ ρ p := hu p (by simp)
        have hpe : ¬ IsEnd β ℓ p := fun hc => hend p hc (by simp)
        rw [realise_row hρ hp hpe, Finset.mem_map] at h₃
        obtain ⟨q, hq, rfl⟩ := h₃
        have hqu : Used β ℓ ρ q :=
          (mem_row.mp hq).elim (fun h => h.used_right hρ) fun h => h.used_left
        refine ⟨q :: p :: ps, rfl, .move hr ?_ hq ?_, ?_⟩
        · rw [pull_eq_some, ← hview]; exact h₂
        · intro hc
          refine h₄ ?_
          change f.1 q ∈ (realise β ℓ ρ f hD hs).fatal
          rw [mem_realise_fatal, label_symm_used hqu]
          exact hc
        · intro q' hq'
          rcases List.mem_cons.mp hq' with rfl | hq'
          · exact hqu
          · exact hu q' hq'

/-- If the walker gets to the end of the last correct corridor, then it has passed all forks. -/
theorem passes_of_visited (hρ : ∀ i, ρ (ρ i) = ρ i) {σ : Strategy} {p : Pos D L}
    (hp : IsEnd β ℓ p) (h : f.1 p ∈ (realise β ℓ ρ f hD hs).visited σ) :
    Passes β ℓ ρ (pull f.1 (σ.policy n)) := by
  obtain ⟨vs, hr⟩ := ((realise β ℓ ρ f hD hs).mem_visited σ).mp h
  change (realise β ℓ ρ f hD hs).world.Run _ s₀ _ at hr
  have hne : s₀ ≠ f.1 p := by
    intro h
    have : Pos.src = p := f.1.injective (f.2.1.trans h)
    rw [← this] at hp
    exact hp
  obtain ⟨w, v, us, hsuf, hw, hus⟩ := hr.exit (A := {x | x ≠ f.1 p}) hne
    ⟨f.1 p, by simp, fun h => h rfl⟩
  simp only [Set.mem_ofPred_eq, not_not] at hw hus
  subst hw
  obtain ⟨ps, hps, hr', -⟩ := lift_run hρ (hr.of_suffix hsuf (by simp)) fun q hq hc =>
    hus _ hc (by rw [hq.unique hp])
  cases ps with
  | nil => simp at hps
  | cons q ps =>
      have := f.1.injective (List.cons.inj hps).1
      subst this
      exact ⟨_, hp, ps, hr'⟩

/-- If the walker does not get to the end of the last correct corridor, then it visits only
vertices in the corridors. -/
theorem visited_subset (hρ : ∀ i, ρ (ρ i) = ρ i) {σ : Strategy} {p : Pos D L}
    (hp : IsEnd β ℓ p) (h : f.1 p ∉ (realise β ℓ ρ f hD hs).visited σ) :
    (realise β ℓ ρ f hD hs).visited σ ⊆ Finset.univ.map f.1 := by
  intro v hv
  obtain ⟨vs, hr⟩ := ((realise β ℓ ρ f hD hs).mem_visited σ).mp hv
  have hr' := hr
  change (realise β ℓ ρ f hD hs).world.Run _ s₀ _ at hr'
  obtain ⟨ps, hps, -, -⟩ := lift_run hρ hr' fun q hq hc => h (by
    rw [Instance.mem_visited, ← hq.unique hp]
    exact hr.visits (List.mem_of_mem_tail hc))
  have : v ∈ ps.map f.1 := by rw [← hps]; simp
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp this
  simp

/-- The walker cannot get to the target without passing all forks. -/
theorem end_visited_of_last (hρ : ∀ i, ρ (ρ i) = ρ i) {σ : Strategy} {p : Pos D L}
    (hp : IsEnd β ℓ p) (h : t₀ ∈ (realise β ℓ ρ f hD hs).visited σ) :
    f.1 p ∈ (realise β ℓ ρ f hD hs).visited σ := by
  by_contra hc
  obtain ⟨q, -, hq⟩ := Finset.mem_map.mp (visited_subset hρ hp hc h)
  exact f.2.2 q hq

end Realise

end FatalVertices
