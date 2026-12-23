import FatalVertices.Guarantee

/-!
# The strategy on the instances of the model

We define the randomised strategy `dfs` and show that on every instance it visits every vertex of
`K` with probability at least `2 ^ (-d)`, where `d` is the number of the edges between `K` and the
fatal vertices (`le_visitProb`), and that it finishes within `2 |E|` moves (`search_moves`).
-/

open MeasureTheory
open scoped Classical

namespace FatalVertices

/-! ### Measurability -/

theorem run_eq_process {ρ : ℕ → Finset ℕ} {ω : ℕ → Bool} {k : ℕ} :
    Search.run ρ ω k = process (Search.step ρ) (Search.init ρ) ω k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Search.run, process, ih]

theorem measurable_search : Measurable search := by
  refine Measurable.of_eval fun h => ?_
  have hs : ∀ w, MeasurableSet {ω | search ω h = some w} := by
    intro w
    have : {ω | search ω h = some w} =
        ⋃ k, {ω | (Search.run h.rows ω k).route = w :: h.map Prod.fst} := by
      ext ω; simp [search_eq_some]
    rw [this]
    refine MeasurableSet.iUnion fun k => ?_
    simp only [run_eq_process]
    exact measurable_process (Search.step h.rows) (Search.init h.rows) k
      (MeasurableSpace.measurableSet_top (s := {s : Search | s.route = w :: h.map Prod.fst}))
  refine measurable_to_countable' fun x => ?_
  cases x with
  | some w => exact hs w
  | none =>
      have : (fun ω => search ω h) ⁻¹' {none} = (⋃ w, {ω | search ω h = some w})ᶜ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
          Set.mem_ofPred_eq]
        cases search ω h <;> simp
      rw [this]
      exact (MeasurableSet.iUnion hs).compl

/-- **The strategy**: Algorithm 1 without lines 3 and 4, with independent fair coins. It does not
depend on the instance, on its size or on a class of graphs. -/
noncomputable def dfs : RandomStrategy := coinStrategy search measurable_search

instance : Countable Status := by
  refine Function.Injective.countable (f := fun s : Status => match s with
    | .walking => (0 : ℕ) | .stopped => 1 | .captured => 2) ?_
  rintro (_ | _ | _) (_ | _ | _) <;> simp

instance {n : ℕ} : MeasurableSpace (State n) := ⊤

instance {n : ℕ} : Countable (State n) := by
  refine Function.Injective.countable (f := fun s : State n => (s.route, s.status)) ?_
  rintro ⟨⟩ ⟨⟩ h
  simpa using h

instance {n : ℕ} : MeasurableSingletonClass (State n) := ⟨fun _ => trivial⟩

namespace Instance

variable {n : ℕ} (I : Instance n)

theorem step_eq (x : State n) :
    ∃ (g : Option ℕ → State n) (h : History), ∀ σ, I.step σ x = g (σ h) := by
  obtain ⟨route, status⟩ := x
  match route, status with
  | [], _ => exact ⟨fun _ => _, [], fun σ => by unfold step; rfl⟩
  | v :: vs, .stopped => exact ⟨fun _ => _, [], fun σ => rfl⟩
  | v :: vs, .captured => exact ⟨fun _ => _, [], fun σ => rfl⟩
  | v :: vs, .walking =>
      refine ⟨fun o => match o with
        | none => ⟨v :: vs, .stopped⟩
        | some w =>
            if h : ∃ hw : w < n, I.graph.Adj v ⟨w, hw⟩ then
              if (⟨w, h.1⟩ : Fin n) ∈ I.fatal then ⟨v :: vs, .captured⟩
              else ⟨⟨w, h.1⟩ :: v :: vs, .walking⟩
            else ⟨v :: vs, .stopped⟩, I.history (v :: vs), fun σ => ?_⟩
      rfl

theorem measurable_walk (m : ℕ) : Measurable fun σ : Strategy => I.walk σ m := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
      have h : Measurable fun x : Strategy × State n => I.step x.1 x.2 := by
        refine measurable_from_prod_countable_left fun x => ?_
        obtain ⟨g, h, hg⟩ := I.step_eq x
        simp only [hg]
        exact (measurable_of_countable g).comp (measurable_pi_apply h)
      have : (fun σ : Strategy => I.walk σ (m + 1)) = fun σ => I.step σ (I.walk σ m) := by
        funext σ; rw [walk, Function.iterate_succ_apply', ← walk]
      rw [this]
      exact h.comp (measurable_id.prodMk ih)

theorem measurableSet_visited (v : Fin n) : MeasurableSet {σ : Strategy | v ∈ I.visited σ} := by
  have : {σ : Strategy | v ∈ I.visited σ} = ⋃ m, {σ | v ∈ (I.walk σ m).route} := by
    ext σ; simp [visited]
  rw [this]
  exact MeasurableSet.iUnion fun m => I.measurable_walk m
    (MeasurableSpace.measurableSet_top (s := {s : State n | v ∈ s.route}))

/-! ### The instance as a world on the labels -/

/-- An instance as a world on the labels. -/
noncomputable def labels : World ℕ where
  row v := if h : v < n then I.row ⟨v, h⟩ else ∅
  fatal := {v | ∃ h : v < n, (⟨v, h⟩ : Fin n) ∈ I.fatal}

theorem labels_row (v : Fin n) : I.labels.row v = I.row v := by simp [labels]

theorem mem_labels_row {u v : ℕ} : u ∈ I.labels.row v ↔
    ∃ (hv : v < n) (hu : u < n), I.graph.Adj ⟨v, hv⟩ ⟨u, hu⟩ := by
  by_cases hv : v < n
  · simp only [labels, hv, dite_true, row, Finset.mem_map, SimpleGraph.mem_neighborFinset,
      Fin.valEmbedding_apply, exists_true_left]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨u.isLt, hu⟩
    · rintro ⟨hu, h⟩; exact ⟨⟨u, hu⟩, h, rfl⟩
  · simp [labels, hv]

theorem mem_labels_fatal {v : Fin n} : (v : ℕ) ∈ I.labels.fatal ↔ v ∈ I.fatal := by
  simp [labels]

theorem labels_symm (u v : ℕ) (h : u ∈ I.labels.row v) : v ∈ I.labels.row u := by
  rw [mem_labels_row] at h ⊢
  obtain ⟨hv, hu, h⟩ := h
  exact ⟨hu, hv, h.symm⟩

theorem zero_notMem_labels_fatal : 0 ∉ I.labels.fatal := by
  have := I.source_safe
  rwa [← mem_labels_fatal, I.source_eq] at this

theorem run_labels {σ : Strategy} {vs : List ℕ} (h : I.labels.Run σ 0 vs) :
    ∃ us : List (Fin n), vs = us.map Fin.val ∧ I.world.Run (σ.policy n) I.source us := by
  induction h with
  | start => exact ⟨[I.source], by simp [I.source_eq], .start⟩
  | @move v vs w h₁ h₂ h₃ h₄ ih =>
      obtain ⟨us, hus, hr⟩ := ih
      cases us with
      | nil => simp at hus
      | cons v' us =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj hus
          obtain ⟨_, hw, hadj⟩ := I.mem_labels_row.mp h₃
          refine ⟨⟨w, hw⟩ :: v' :: us, by simp, .move hr ?_ (by simpa [world] using hadj) ?_⟩
          · rw [policy_view]
            have : I.labels.view ((v' :: us).map Fin.val) = I.history (v' :: us) := by
              simp only [World.view, history, List.map_map]
              exact List.map_congr_left fun u _ => by simp [labels_row]
            rw [← this]; exact h₂
          · exact fun hC => h₄ (I.mem_labels_fatal.mpr hC)

theorem safe_labels {v : Fin n} : I.labels.Safe v ↔ v ∈ I.safe := by
  constructor
  · intro h
    have key : ∀ {w : ℕ}, I.labels.Safe w → ∀ hw : w < n, (⟨w, hw⟩ : Fin n) ∈ I.safe := by
      intro w h
      induction h with
      | refl => intro hw; convert I.source_mem_safe; exact I.source_eq.symm
      | @tail u w _ h ih =>
          intro hw
          obtain ⟨hu, hw', hadj⟩ := I.mem_labels_row.mp h.1
          have hu' := ih hu
          simp only [safe, Finset.mem_filter, Finset.mem_univ, true_and] at hu' ⊢
          obtain ⟨p, hp⟩ := hu'
          refine ⟨p.concat hadj, fun x hx => ?_⟩
          have hx' : x ∈ p.support ∨ x = ⟨w, hw⟩ := by
            simpa [SimpleGraph.Walk.support_concat] using hx
          rcases hx' with hx | rfl
          · exact hp x hx
          · exact fun hC => h.2 ⟨hw, hC⟩
    exact key h v.isLt
  · intro h
    simp only [safe, Finset.mem_filter, Finset.mem_univ, true_and] at h
    obtain ⟨p, hp⟩ := h
    have key : ∀ {u v : Fin n} (p : I.graph.Walk u v), (∀ x ∈ p.support, x ∉ I.fatal) →
        Relation.ReflTransGen (fun u v => v ∈ I.labels.row u ∧ v ∉ I.labels.fatal) (u : ℕ) v := by
      intro u v p
      induction p with
      | nil => intro _; exact .refl
      | @cons u w v hadj p ih =>
          intro hp
          refine .head ⟨I.mem_labels_row.mpr ⟨u.isLt, w.isLt, hadj⟩, ?_⟩
            (ih fun x hx => hp x (by simp [hx]))
          rw [mem_labels_fatal]
          exact hp w (by simp)
    have := key p hp
    rwa [I.source_eq] at this

/-- The entries of an instance. -/
noncomputable def entries : Finset Entry :=
  (Finset.univ.filter fun p : Fin n × Fin n => I.graph.Adj p.1 p.2).map
    (Fin.valEmbedding.prodMap Fin.valEmbedding)

theorem mem_entries {e : Entry} : e ∈ I.entries ↔ e.2 ∈ I.labels.row e.1 := by
  obtain ⟨v, u⟩ := e
  rw [mem_labels_row]
  simp only [entries, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists,
    Function.Embedding.coe_prodMap, Prod.map_apply, Fin.valEmbedding_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨v, u, h, rfl, rfl⟩; exact ⟨v.isLt, u.isLt, h⟩
  · rintro ⟨hv, hu, h⟩; exact ⟨⟨v, hv⟩, ⟨u, hu⟩, h, rfl, rfl⟩

theorem card_entries : I.entries.card = 2 * I.graph.edgeFinset.card := by
  rw [entries, Finset.card_map, ← I.graph.sum_degrees_eq_twice_card_edges,
    Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext u; simp

theorem card_boundary_le :
    (I.entries.filter fun e => e.1 ∈ I.labels.fatal ∧ I.labels.Safe e.2).card ≤ I.boundary := by
  unfold boundary
  refine (Finset.card_le_card fun e he => ?_).trans
    (Finset.card_image_le (f := fun p : Fin n × Fin n => ((p.2 : ℕ), (p.1 : ℕ))))
  rw [Finset.mem_filter, mem_entries, mem_labels_row] at he
  obtain ⟨⟨hv, hu, hadj⟩, hC, hK⟩ := he
  rw [Finset.mem_image]
  refine ⟨(⟨e.2, hu⟩, ⟨e.1, hv⟩), ?_, rfl⟩
  rw [SimpleGraph.mem_interedges_iff]
  exact ⟨I.safe_labels.mp hK, I.mem_labels_fatal.mp hC, hadj.symm⟩

/-- The strategy visits every vertex of `K` with probability at least `2 ^ (-d)`. -/
theorem le_visitProb {v : Fin n} (hv : v ∈ I.safe) :
    (1 / 2 : ℝ) ^ I.boundary ≤ I.visitProb dfs v := by
  have hmap : I.visitProb dfs v = coins.real {ω | v ∈ I.visited (search ω)} :=
    map_measureReal_apply measurable_search (I.measurableSet_visited v)
  rw [hmap]
  by_cases hvs : v = I.source
  · have : {ω | v ∈ I.visited (search ω)} = Set.univ := by
      ext ω; simp [hvs, source_mem_visited]
    rw [this, probReal_univ]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  · have hS := I.safe_labels.mpr hv
    have hv0 : (v : ℕ) ≠ 0 := fun h => hvs (Fin.ext (h.trans I.source_eq.symm))
    -- the first and the last edge of a safe walk to `v`
    have hne : (I.labels.row 0).Nonempty := by
      rcases Relation.ReflTransGen.cases_head hS with h | ⟨u, h, -⟩
      · exact absurd h.symm hv0
      · exact ⟨u, h.1⟩
    obtain ⟨u, hu⟩ : ∃ u, u ∈ I.labels.row v := by
      rcases Relation.ReflTransGen.cases_tail hS with h | ⟨u, -, h⟩
      · exact absurd h hv0
      · exact ⟨u, I.labels_symm _ _ h.1⟩
    have h0 := I.zero_notMem_labels_fatal
    have h₁ := le_searchValue_init (T := I.entries) (t := ((v : ℕ), u)) I.labels_symm h0 hS hu hne
    have h₂ := searchValue_init_le (T := I.entries) (t := ((v : ℕ), u)) I.labels_symm
      (fun e he => I.mem_entries.mpr he) h0 (hS.notMem_fatal h0)
    refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) I.card_boundary_le).trans
      (h₁.trans (h₂.trans (measureReal_mono fun ω hω => ?_)))
    obtain ⟨vs, hr⟩ := hω
    obtain ⟨us, hus, hr⟩ := I.run_labels hr
    refine (I.mem_visited (search ω)).mpr (hr.visits ?_)
    have : (v : ℕ) ∈ us.map Fin.val := by rw [← hus]; simp
    obtain ⟨v', hv', h⟩ := List.mem_map.mp this
    exact Fin.ext h ▸ hv'

/-! ### The number of moves -/

theorem seen_subset_run {ρ : ℕ → Finset ℕ} {ω : ℕ → Bool} (k : ℕ) :
    (Search.init ρ).seen ⊆ (Search.run ρ ω k).seen := by
  induction k with
  | zero => exact subset_rfl
  | succ k ih =>
      refine ih.trans ?_
      rw [Search.run]
      rcases Search.step_cases ρ (ω k) (Search.run ρ ω k) with ⟨-, h⟩ | ⟨e, st, -, e', -, h⟩ |
        ⟨e, -, -, h⟩ | ⟨e, e', st, -, -, h⟩ <;> rw [h]
      exact Finset.subset_insert _ _

theorem route_length_le (ω : ℕ → Bool) (k : ℕ) :
    (Search.run I.labels.row ω k).route.length ≤ 1 + 2 * I.graph.edgeFinset.card := by
  have hi := Search.inv_run (ω := ω) (k := k) I.labels_symm
  have h₁ := hi.count
  have h₂ : (Search.both (Search.run I.labels.row ω k).seen).card ≤ I.entries.card :=
    Finset.card_le_card fun e he =>
      I.mem_entries.mpr (hi.row e (Finset.mem_filter.mp he).1)
  rw [I.card_entries] at h₂
  omega

/-- When the search is finished, it has visited all vertices of `K`. -/
theorem mem_route_of_safe {ω : ℕ → Bool} {v : ℕ} (hv : I.labels.Safe v) :
    v ∈ (Search.run I.labels.row ω (2 * I.entries.card)).route := by
  by_cases hv0 : v = 0
  · rw [hv0]; exact Search.zero_mem_route
  have hi := Search.inv_run (ω := ω) (k := 2 * I.entries.card) I.labels_symm
  have hb : (Search.run I.labels.row ω (2 * I.entries.card)).branch = [] :=
    branch_eq_nil I.labels_symm (fun e he => I.mem_entries.mpr he) le_rfl
  have hne : (I.labels.row 0).Nonempty := by
    rcases Relation.ReflTransGen.cases_head hv with h | ⟨u, h, -⟩
    · exact absurd h.symm hv0
    · exact ⟨u, h.1⟩
  obtain ⟨u, hu⟩ : ∃ u, u ∈ I.labels.row v := by
    rcases Relation.ReflTransGen.cases_tail hv with h | ⟨u, -, h⟩
    · exact absurd h hv0
    · exact ⟨u, I.labels_symm _ _ h.1⟩
  have h₁ := entry_reachable I.labels_symm I.zero_notMem_labels_fatal hne hv u hu
  have h₂ : ∀ {e : Entry}, Relation.ReflTransGen (fun x y => y ∈ entryGraph I.labels x)
      (0, (I.labels.row 0).min' hne) e →
      e ∈ (Search.run I.labels.row ω (2 * I.entries.card)).seen := by
    intro e he
    induction he with
    | refl =>
        refine seen_subset_run _ ?_
        simp [Search.init, hne]
    | tail _ h ih =>
        rw [mem_entryGraph] at h
        exact hi.closed _ ih (by simp [hb]) _ h.2
  exact hi.seen_route _ (h₂ h₁)

/-- The strategy finishes within `2 |E|` moves: the walker is captured, or it has visited all
vertices of `K`. -/
theorem search_moves (ω : ℕ → Bool) : ∃ m ≤ 2 * I.graph.edgeFinset.card,
    (I.walk (search ω) m).status = .captured ∨ ∀ v ∈ I.safe, v ∈ (I.walk (search ω) m).route := by
  have h0 := I.zero_notMem_labels_fatal
  by_cases hc : ∃ k, ∃ v ∈ (Search.run I.labels.row ω k).route, v ∈ I.labels.fatal
  · -- the first moment when the route of the search contains a fatal vertex
    obtain ⟨x, hx, hxC⟩ := Nat.find_spec hc
    have hmin := fun {j} => Nat.find_min hc (m := j)
    generalize Nat.find hc = k at hx hmin
    cases k with
    | zero =>
        rw [Search.run, Search.init_route, List.mem_singleton] at hx
        exact absurd (hx ▸ hxC) h0
    | succ k =>
        have hsafe : ∀ v ∈ (Search.run I.labels.row ω k).route, v ∉ I.labels.fatal :=
          fun v hv h => hmin (Nat.lt_succ_self k) ⟨v, hv, h⟩
        have hlen := I.route_length_le ω (k + 1)
        rcases Search.route_step (b := ω k) (Search.inv_run (ω := ω) (k := k) I.labels_symm)
          with h | ⟨v, r, w, h₁, h₂, h₃⟩
        · rw [Search.run, h] at hx; exact absurd hxC (hsafe x hx)
        · have hnext : (Search.run I.labels.row ω (k + 1)).route =
              w :: (Search.run I.labels.row ω k).route := by rw [h₁]; exact h₂
          have hw : w ∈ I.labels.fatal := by
            rw [hnext] at hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hxC
            · exact absurd hxC (hsafe x hx)
          have hσ := search_next hnext
          obtain ⟨us, hus, hr⟩ := I.run_labels (search_run I.labels_symm hsafe)
          rw [hnext, hus, List.length_cons, List.length_map] at hlen
          have hwalk := I.run_walk (search ω) hr
          refine ⟨us.length, by omega, .inl ?_⟩
          cases us with
          | nil => exact absurd rfl hr.ne_nil
          | cons v' us =>
              rw [hus] at hσ h₁
              have hview : I.labels.view ((v' :: us).map Fin.val) = I.history (v' :: us) := by
                simp only [World.view, history, List.map_map]
                exact List.map_congr_left fun u _ => by simp [labels_row]
              rw [hview] at hσ
              have hv : v = (v' : ℕ) := (List.cons.inj h₁).1.symm
              rw [hv, mem_labels_row] at h₃
              obtain ⟨_, hwn, hadj⟩ := h₃
              have hwC : (⟨w, hwn⟩ : Fin n) ∈ I.fatal := I.mem_labels_fatal.mp hw
              have hlen' : (v' :: us).length = ((v' :: us).length - 1) + 1 := by simp
              rw [hlen', walk, Function.iterate_succ_apply', ← walk, hwalk]
              unfold step
              simp only [hσ]
              rw [dite_eq_left ⟨hwn, hadj⟩, ite_eq_left hwC]
  · push Not at hc
    have hsafe := hc (2 * I.entries.card)
    obtain ⟨us, hus, hr⟩ := I.run_labels (search_run I.labels_symm hsafe)
    have hlen := I.route_length_le ω (2 * I.entries.card)
    rw [hus, List.length_map] at hlen
    refine ⟨us.length - 1, by omega, .inr fun v hv => ?_⟩
    rw [I.run_walk (search ω) hr]
    have := I.mem_route_of_safe (ω := ω) (I.safe_labels.mpr hv)
    rw [hus] at this
    obtain ⟨v', hv', h⟩ := List.mem_map.mp this
    exact Fin.ext h ▸ hv'

/-! ### Coverage -/

theorem visitProb_nonneg (μ : RandomStrategy) (v : Fin n) : 0 ≤ I.visitProb μ v :=
  measureReal_nonneg

theorem visitProb_le_one (μ : RandomStrategy) (v : Fin n) : I.visitProb μ v ≤ 1 :=
  measureReal_le_one

theorem visitProb_source (μ : RandomStrategy) : I.visitProb μ I.source = 1 := by
  have : {σ | I.source ∈ I.visited σ} = Set.univ := by ext σ; simp [source_mem_visited]
  rw [visitProb, this, probReal_univ]

theorem integrable_visited (μ : RandomStrategy) (v : Fin n) :
    Integrable (Set.indicator {σ : Strategy | v ∈ I.visited σ} 1 : Strategy → ℝ)
      (μ : Measure Strategy) :=
  (integrable_const (1 : ℝ)).indicator (I.measurableSet_visited v)

/-- If every vertex `v` has the reward `r v`, then the expected sum of the rewards of the visited
vertices is given by the probabilities of the visits. -/
theorem integral_reward (μ : RandomStrategy) (r : Fin n → ℝ) :
    ∫ σ, ∑ v ∈ I.visited σ, r v ∂(μ : Measure Strategy) =
      ∑ v ∈ I.safe, r v * I.visitProb μ v := by
  have h : ∀ σ, ∑ v ∈ I.visited σ, r v = ∑ v ∈ I.safe,
      r v * Set.indicator {σ : Strategy | v ∈ I.visited σ} (1 : Strategy → ℝ) σ := by
    intro σ
    rw [← Finset.sum_subset (I.visited_subset_safe σ) fun v _ hv => by simp [hv]]
    exact Finset.sum_congr rfl fun v hv => by simp [hv]
  simp only [h]
  rw [integral_finsetSum _ fun v _ => (I.integrable_visited μ v).const_mul _]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [integral_const_mul, integral_indicator_one (I.measurableSet_visited v)]
  rfl

/-- The expected score is the average of the probabilities of the visits. -/
theorem score_eq (μ : RandomStrategy) :
    I.score μ = (∑ v ∈ I.safe, I.visitProb μ v) / I.safe.card := by
  have h := I.integral_reward μ fun _ => 1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at h
  rw [score, integral_div, h]

theorem card_safe_pos : 0 < I.safe.card := Finset.card_pos.mpr ⟨_, I.source_mem_safe⟩

theorem card_safe_le : I.safe.card ≤ n - I.fatal.card := by
  have h : Disjoint I.safe I.fatal := by
    rw [Finset.disjoint_left]
    intro v hv
    simp only [safe, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨p, hp⟩ := hv
    exact hp v p.end_mem_support
  have := (Finset.card_union_of_disjoint h).symm.trans_le (Finset.card_le_univ _)
  rw [Fintype.card_fin] at this
  omega

/-- The lower bound for the expected score of the strategy. -/
theorem le_score : (1 / 2 : ℝ) ^ I.boundary + (1 - (1 / 2) ^ I.boundary) / I.safe.card ≤
    I.score dfs := by
  have hK : (0 : ℝ) < I.safe.card := by exact_mod_cast I.card_safe_pos
  rw [score_eq, le_div_iff₀ hK, add_mul, div_mul_cancel₀ _ hK.ne',
    ← Finset.add_sum_erase _ _ I.source_mem_safe, visitProb_source]
  have h := Finset.card_nsmul_le_sum (I.safe.erase I.source) (fun v => I.visitProb dfs v)
    ((1 / 2 : ℝ) ^ I.boundary) fun v hv => I.le_visitProb (Finset.mem_of_mem_erase hv)
  have hcard : ((I.safe.erase I.source).card : ℝ) = I.safe.card - 1 := by
    rw [Finset.card_erase_of_mem I.source_mem_safe, Nat.cast_sub I.card_safe_pos]; simp
  rw [nsmul_eq_mul, hcard] at h
  linarith

end Instance

end FatalVertices
