import FatalVertices.Coins
import FatalVertices.Replay

/-!
# The guarantee of the strategy (Lemma 2.1 for the walk)

We stop the search as soon as it has visited a given entry `t` of a safe vertex or an entry of a
fatal vertex. By `potential_step` the potential does not decrease on average, so that the search
gets to `t` first with probability at least `2 ^ (-m)`, where `m` is the number of the entries of
fatal vertices that can be reached (`le_measure_visits`).
-/

open MeasureTheory
open scoped Classical

namespace FatalVertices

instance : MeasurableSpace Search := ⊤

instance : Countable Search := by
  refine Function.Injective.countable (f := fun s : Search => (s.route, s.branch, s.seen)) ?_
  rintro ⟨⟩ ⟨⟩ h
  simpa using h

instance : MeasurableSingletonClass Search := ⟨fun _ => trivial⟩

variable {W : World ℕ} {t e e' : Entry} {T : Finset Entry} {s : Search} {b : Bool} {ω : ℕ → Bool}
  {k : ℕ}

/-- The graph of the entries, in which the entries of fatal vertices are leaves. -/
noncomputable def entryGraph (W : World ℕ) (e : Entry) : Finset Entry :=
  if e.1 ∉ W.fatal ∧ e.2 ∈ W.row e.1 then (entryNeighbors W.row e).toFinset else ∅

/-- The marked leaves are the entries of the fatal vertices. -/
noncomputable def markedEntries (W : World ℕ) (T : Finset Entry) : Finset Entry :=
  T.filter fun e => e.1 ∈ W.fatal

/-- The search has visited `t` or a fatal vertex. -/
def Over (W : World ℕ) (t : Entry) (s : Search) : Prop :=
  t ∈ s.seen ∨ ∃ e ∈ s.seen, e.1 ∈ W.fatal

/-- A step of the search, which stops when it has visited `t` or a fatal vertex. -/
noncomputable def stepUntil (W : World ℕ) (t : Entry) (b : Bool) (s : Search) : Search :=
  if Over W t s then s else Search.step W.row b s

/-- The value of a state: `1` if `t` has been visited, `0` if the search has been captured, and
otherwise the potential. -/
noncomputable def searchValue (W : World ℕ) (T : Finset Entry) (t : Entry) (s : Search) : ℝ :=
  if t ∈ s.seen then 1 else if ∃ e ∈ s.seen, e.1 ∈ W.fatal then 0
  else potential (entryGraph W) (markedEntries W T) t s.branch {e | e ∉ s.seen}

theorem searchValue_nonneg : 0 ≤ searchValue W T t s := by
  unfold searchValue
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact potential_nonneg _ _

theorem searchValue_le_one : searchValue W T t s ≤ 1 := by
  unfold searchValue
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · exact potential_le_one _ _

theorem mem_entryGraph : e' ∈ entryGraph W e ↔
    (e.1 ∉ W.fatal ∧ e.2 ∈ W.row e.1) ∧ e' ∈ entryNeighbors W.row e := by
  unfold entryGraph
  split_ifs with h
  · simp [h]
  · simp only [Finset.notMem_empty, false_iff]; exact fun h' => h h'.1

theorem mem_markedEntries (hT : ∀ e : Entry, e.2 ∈ W.row e.1 → e ∈ T) (he : e.2 ∈ W.row e.1) :
    e ∈ markedEntries W T ↔ e.1 ∈ W.fatal := by
  simp [markedEntries, hT e he]

theorem entryGraph_symm (hsymm : ∀ u v, u ∈ W.row v → v ∈ W.row u)
    (hT : ∀ e : Entry, e.2 ∈ W.row e.1 → e ∈ T) (h : e' ∈ entryGraph W e)
    (he' : e' ∉ markedEntries W T) : e ∈ entryGraph W e' := by
  rw [mem_entryGraph] at h ⊢
  have hr := mem_row_of_mem_entryNeighbors hsymm h.1.2 h.2
  exact ⟨⟨fun hC => he' ((mem_markedEntries hT hr).mpr hC), hr⟩, entryNeighbors_symm h.1.2 h.2⟩

theorem entryGraph_leaf (he : e ∈ markedEntries W T) : entryGraph W e = ∅ := by
  simp only [markedEntries, Finset.mem_filter] at he
  simp [entryGraph, he.2]

theorem entryGraph_unique {m x y : Entry} (hm : m ∈ markedEntries W T)
    (hx : m ∈ entryGraph W x) (hy : m ∈ entryGraph W y) : x = y := by
  simp only [markedEntries, Finset.mem_filter] at hm
  rw [mem_entryGraph] at hx hy
  have key : ∀ x : Entry, x.1 ∉ W.fatal → m ∈ entryNeighbors W.row x → x = (m.2, m.1) := by
    intro x hx h
    rcases mem_entryNeighbors.mp h with h | h
    · exact absurd (h.1 ▸ hm.2) hx
    · exact Prod.ext h.2.symm h.1.symm
  rw [key x hx.1.1 hx.2, key y hy.1.1 hy.2]

/-- The value after a step to the entry `y`. -/
theorem searchValue_enter {seen : Finset Entry} {y : Entry} {st : List Entry} {r : List ℕ}
    (hT : ∀ e : Entry, e.2 ∈ W.row e.1 → e ∈ T) (ht : t ∉ seen)
    (hC : ∀ e ∈ seen, e.1 ∉ W.fatal) (hy : y.2 ∈ W.row y.1) :
    searchValue W T t ⟨r, y :: st, insert y seen⟩ =
      stepValue (entryGraph W) (markedEntries W T) t st {e | e ∉ seen} y := by
  have h₁ : t ∈ insert y seen ↔ y = t := by
    rw [Finset.mem_insert]
    exact ⟨fun h => (h.resolve_right ht).symm, fun h => .inl h.symm⟩
  have h₂ : (∃ e ∈ insert y seen, e.1 ∈ W.fatal) ↔ y ∈ markedEntries W T := by
    rw [mem_markedEntries hT hy]
    simp only [Finset.mem_insert]
    constructor
    · rintro ⟨f, rfl | hf, hfC⟩
      · exact hfC
      · exact absurd hfC (hC f hf)
    · exact fun h => ⟨y, .inl rfl, h⟩
  have h₃ : ({e | e ∉ insert y seen} : Set Entry) = {e | e ∉ seen} \ {y} := by
    ext f
    simp only [Finset.mem_insert, not_or, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
    tauto
  simp only [searchValue, stepValue, h₁, h₂, h₃]
  split_ifs <;> rfl

/-- The value of a state in which the search goes on. -/
theorem searchValue_of_not_over (ho : ¬ Over W t s) : searchValue W T t s =
    potential (entryGraph W) (markedEntries W T) t s.branch {e | e ∉ s.seen} := by
  have ht : t ∉ s.seen := fun h => ho (.inl h)
  have hC : ¬ ∃ e ∈ s.seen, e.1 ∈ W.fatal := fun h => ho (.inr h)
  simp [searchValue, ht, hC]

/-- If the coin `b` is `true`, then the search enters the first one of the unvisited neighbours,
and otherwise the last one. -/
theorem Search.step_enter {ρ : ℕ → Finset ℕ} {route : List ℕ} {st : List Entry}
    {seen : Finset Entry} (hne : choices ρ seen e ≠ []) :
    step ρ b ⟨route, e :: st, seen⟩ =
      let y := if b then (choices ρ seen e).head hne else (choices ρ seen e).getLast hne
      ⟨goTo route e y, y :: e :: st, insert y seen⟩ := by
  cases b with
  | true => simp [step, List.head?_eq_some_head hne]
  | false => simp [step, List.getLast?_eq_some_getLast hne]

theorem List.eq_head_or_getLast {α : Type*} {l : List α} (hne : l ≠ []) (hl : l.length ≤ 2) {x : α}
    (hx : x ∈ l) : x = l.head hne ∨ x = l.getLast hne := by
  match l, hl with
  | [a], _ => left; simpa using hx
  | [a, b], _ => simpa using hx
  | _ :: _ :: _ :: _, h => simp at h

theorem searchValue_step (hsymm : ∀ u v, u ∈ W.row v → v ∈ W.row u)
    (hT : ∀ e : Entry, e.2 ∈ W.row e.1 → e ∈ T) (hs : Search.Inv W.row s) :
    2 * searchValue W T t s ≤
      searchValue W T t (stepUntil W t true s) + searchValue W T t (stepUntil W t false s) := by
  by_cases ho : Over W t s
  · simp only [stepUntil, ho, ite_true]; linarith
  have hv := searchValue_of_not_over (T := T) ho
  have ht : t ∉ s.seen := fun h => ho (.inl h)
  have hC : ∀ e ∈ s.seen, e.1 ∉ W.fatal := fun e he h => ho (.inr ⟨e, he, h⟩)
  simp only [stepUntil, ho, ite_false]
  obtain ⟨route, branch, seen⟩ := s
  cases branch with
  | nil =>
      have : ∀ b, Search.step W.row b ⟨route, [], seen⟩ = ⟨route, [], seen⟩ := fun b => rfl
      rw [this, this]; linarith
  | cons e st =>
    have he : e ∈ seen := hs.branch_seen e (by simp)
    have hgood : e.1 ∉ W.fatal ∧ e.2 ∈ W.row e.1 := ⟨hC e he, hs.row e he⟩
    have hnb : ∀ y, y ∈ Search.choices W.row seen e ↔
        y ∈ entryGraph W e ∧ y ∈ ({e | e ∉ seen} : Set Entry) := fun y => by
      rw [Search.mem_choices, mem_entryGraph]
      simp only [hgood, not_false_eq_true, and_self, true_and, Set.mem_ofPred_eq]
    by_cases hc : Search.choices W.row seen e = []
    · -- the search goes back
      have hpop : potential (entryGraph W) (markedEntries W T) t (e :: st) {e | e ∉ seen} =
          potential (entryGraph W) (markedEntries W T) t st {e | e ∉ seen} := by
        refine potential_pop (fun y hy hyU => ?_) st
        have := (hnb y).mpr ⟨hy, hyU⟩
        rw [hc] at this; simp at this
      have hstep : ∀ b, ∃ r, Search.step W.row b ⟨route, e :: st, seen⟩ = ⟨r, st, seen⟩ := by
        intro b
        have : (if b then (Search.choices W.row seen e).head?
            else (Search.choices W.row seen e).getLast?) = none := by
          rw [hc]; cases b <;> rfl
        cases st with
        | nil => exact ⟨_, by simp [Search.step, this]; rfl⟩
        | cons e' st => exact ⟨_, by simp [Search.step, this]; rfl⟩
      obtain ⟨r₁, h₁⟩ := hstep true
      obtain ⟨r₂, h₂⟩ := hstep false
      have hval : ∀ r, searchValue W T t ⟨r, st, seen⟩ =
          potential (entryGraph W) (markedEntries W T) t st {e | e ∉ seen} := fun r =>
        searchValue_of_not_over ho
      rw [h₁, h₂, hval, hval, hv]
      simp only
      rw [hpop]; linarith
    · -- the search enters the first or the last unvisited neighbour
      have hlen : (Search.choices W.row seen e).length ≤ 2 := hs.two e (by simp)
      have h₁ := List.head_mem hc
      have h₂ := List.getLast_mem hc
      have hrow : ∀ y ∈ Search.choices W.row seen e, y.2 ∈ W.row y.1 := fun y hy =>
        mem_row_of_mem_entryNeighbors hsymm hgood.2 (Search.mem_choices.mp hy).1
      rw [Search.step_enter hc, Search.step_enter hc, hv]
      simp only [ite_true, Bool.false_eq_true, ite_false]
      rw [searchValue_enter hT ht hC (hrow _ h₁), searchValue_enter hT ht hC (hrow _ h₂)]
      exact potential_step (fun x y => entryGraph_symm hsymm hT) (fun m => entryGraph_leaf)
        (fun m hm x y => entryGraph_unique hm) (by simpa using he) ((hnb _).mp h₁).1
        ((hnb _).mp h₁).2 ((hnb _).mp h₂).1 ((hnb _).mp h₂).2
        fun y hy hyU => List.eq_head_or_getLast hc hlen ((hnb y).mpr ⟨hy, hyU⟩)

/-! ### The stopped search -/

/-- The search, stopped when it has visited `t` or a fatal vertex. -/
noncomputable def runUntil (W : World ℕ) (t : Entry) (ω : ℕ → Bool) (k : ℕ) : Search :=
  process (stepUntil W t) (Search.init W.row) ω k

theorem runUntil_succ : runUntil W t ω (k + 1) = stepUntil W t (ω k) (runUntil W t ω k) := rfl

theorem runUntil_eq (k : ℕ) : ∃ j ≤ k, runUntil W t ω k = Search.run W.row ω j ∧
    (j = k ∨ Over W t (runUntil W t ω k)) := by
  induction k with
  | zero => exact ⟨0, le_rfl, rfl, .inl rfl⟩
  | succ k ih =>
      obtain ⟨j, hj, h₁, h₂⟩ := ih
      by_cases ho : Over W t (runUntil W t ω k)
      · have : runUntil W t ω (k + 1) = runUntil W t ω k := by
          rw [runUntil_succ, stepUntil, ite_eq_left ho]
        exact ⟨j, by omega, by rw [this, h₁], .inr (by rw [this]; exact ho)⟩
      · obtain rfl := h₂.resolve_right ho
        exact ⟨j + 1, le_rfl, by rw [runUntil_succ, stepUntil, ite_eq_right ho, h₁]; rfl, .inl rfl⟩

/-- If the stopped search has visited `t`, then it has not visited a fatal vertex. -/
theorem runUntil_safe (h0 : 0 ∉ W.fatal) (ht : t.1 ∉ W.fatal) (h : t ∈ (runUntil W t ω k).seen) :
    ∀ e ∈ (runUntil W t ω k).seen, e.1 ∉ W.fatal := by
  induction k with
  | zero =>
      intro e he
      simp only [runUntil, process, Search.init] at he
      split_ifs at he with h₀
      · rw [Finset.mem_singleton.mp he]; exact h0
      · simp at he
  | succ k ih =>
      by_cases ho : Over W t (runUntil W t ω k)
      · rw [runUntil_succ, stepUntil, ite_eq_left ho] at h ⊢
        exact ih h
      · have h₁ : t ∉ (runUntil W t ω k).seen := fun h => ho (.inl h)
        have h₂ : ∀ e ∈ (runUntil W t ω k).seen, e.1 ∉ W.fatal := fun e he h => ho (.inr ⟨e, he, h⟩)
        rw [runUntil_succ, stepUntil, ite_eq_right ho] at h ⊢
        rcases Search.step_cases W.row (ω k) (runUntil W t ω k) with
          ⟨-, h'⟩ | ⟨e, st, -, e', -, h'⟩ |
          ⟨e, -, -, h'⟩ | ⟨e, e', st, -, -, h'⟩ <;> rw [h'] at h ⊢
        · exact h₂
        · intro f hf
          rcases Finset.mem_insert.mp hf with rfl | hf
          · rw [← (Finset.mem_insert.mp h).resolve_right h₁]; exact ht
          · exact h₂ f hf
        · exact h₂
        · exact h₂

/-- If the stopped search has visited the entry `t`, then the walker visits its vertex. -/
theorem visits_of_mem_seen (hsymm : ∀ u v, u ∈ W.row v → v ∈ W.row u) (h0 : 0 ∉ W.fatal)
    (ht : t.1 ∉ W.fatal) (h : t ∈ (runUntil W t ω k).seen) : W.Visits (search ω) 0 t.1 := by
  have hsafe := runUntil_safe h0 ht h
  obtain ⟨j, -, hj, -⟩ := runUntil_eq (W := W) (t := t) (ω := ω) k
  rw [hj] at h hsafe
  have hi := Search.inv_run (ω := ω) (k := j) hsymm
  refine (search_run hsymm fun v hv => ?_).visits (hi.seen_route t h)
  rcases hi.route_seen v hv with rfl | ⟨u, hu⟩
  · exact h0
  · exact hsafe _ hu

/-- **Lemma 2.1 for the walk.** The probability of visiting the vertex of `t` is at least the
value of the first state. -/
theorem searchValue_init_le (hsymm : ∀ u v, u ∈ W.row v → v ∈ W.row u)
    (hT : ∀ e : Entry, e.2 ∈ W.row e.1 → e ∈ T) (h0 : 0 ∉ W.fatal) (ht : t.1 ∉ W.fatal) :
    searchValue W T t (Search.init W.row) ≤
      coins.real {ω | W.Visits (search ω) 0 t.1} := by
  have h₁ := le_integral_process (f := stepUntil W t) (s₀ := Search.init W.row)
    (Search.Inv W.row) Search.inv_init
    (fun b s hs => by
      unfold stepUntil; split_ifs
      · exact hs
      · exact Search.inv_step hsymm hs)
    (V := searchValue W T t) (fun _ => searchValue_nonneg) (fun _ => searchValue_le_one)
    (fun s hs => searchValue_step hsymm hT hs) (2 * T.card)
  refine h₁.trans ?_
  -- at the end the value is one or zero
  have h₂ : ∀ ω, searchValue W T t (process (stepUntil W t) (Search.init W.row) ω (2 * T.card)) =
      Set.indicator {ω | t ∈ (runUntil W t ω (2 * T.card)).seen} 1 ω := by
    intro ω
    change searchValue W T t (runUntil W t ω (2 * T.card)) = _
    by_cases hmem : t ∈ (runUntil W t ω (2 * T.card)).seen
    · rw [Set.indicator_of_mem (by exact hmem)]
      simp [searchValue, hmem]
    · rw [Set.indicator_of_notMem (by exact hmem)]
      obtain ⟨j, -, hj, hj'⟩ := runUntil_eq (W := W) (t := t) (ω := ω) (2 * T.card)
      by_cases ho : Over W t (runUntil W t ω (2 * T.card))
      · simp [searchValue, hmem, ho.resolve_left hmem]
      · obtain rfl := hj'.resolve_right ho
        rw [searchValue_of_not_over ho, hj, branch_eq_nil hsymm hT le_rfl]
        rfl
  have hm : MeasurableSet {ω | t ∈ (runUntil W t ω (2 * T.card)).seen} :=
    measurable_process (stepUntil W t) (Search.init W.row) (2 * T.card)
      (MeasurableSpace.measurableSet_top (s := {s : Search | t ∈ s.seen}))
  simp only [h₂]
  rw [integral_indicator_one hm]
  exact measureReal_mono fun ω hω => visits_of_mem_seen hsymm h0 ht hω

/-! ### The value at the beginning -/

/-- The labels of the vertices of `K`. -/
def World.Safe (W : World ℕ) : ℕ → Prop :=
  Relation.ReflTransGen (fun u v => v ∈ W.row u ∧ v ∉ W.fatal) 0

theorem World.Safe.notMem_fatal {v : ℕ} (h : W.Safe v) (h0 : 0 ∉ W.fatal) : v ∉ W.fatal := by
  cases h with
  | refl => exact h0
  | tail _ h => exact h.2

/-- All entries of a safe vertex are connected to its first entry. -/
theorem entries_connected {v : ℕ} (hv : v ∉ W.fatal) (hne : (W.row v).Nonempty) :
    ∀ u ∈ W.row v,
      Relation.ReflTransGen (fun x y => y ∈ entryGraph W x) (v, (W.row v).min' hne) (v, u) ∧
      Relation.ReflTransGen (fun x y => y ∈ entryGraph W x) (v, u) (v, (W.row v).min' hne) := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro hu
    cases hb : before (W.row v) u with
    | none =>
        have hmin : (W.row v).min' hne = u := by
          refine le_antisymm (Finset.min'_le _ _ hu) (Finset.le_min' _ _ _ fun x hx => ?_)
          by_contra hc
          have : ((W.row v).filter (· < u)).Nonempty := ⟨x, by simp [hx, not_le.mp hc]⟩
          simp [before, this] at hb
        rw [hmin]; exact ⟨.refl, .refl⟩
    | some w =>
        have hw := before_eq_some.mp hb
        obtain ⟨h₁, h₂⟩ := ih w hw.2.1 hw.1
        constructor
        · refine h₁.tail (mem_entryGraph.mpr
            ⟨⟨hv, hw.1⟩, mem_entryNeighbors.mpr (.inl ⟨rfl, .inr ?_⟩)⟩)
          exact after_of_before hu hb
        · have h₃ : (v, w) ∈ entryGraph W (v, u) :=
            mem_entryGraph.mpr ⟨⟨hv, hu⟩, mem_entryNeighbors.mpr (.inl ⟨rfl, .inl hb⟩)⟩
          exact .head h₃ h₂

/-- All entries of the vertices of `K` can be reached from the first entry of the source. -/
theorem entry_reachable (hsymm : ∀ u v, u ∈ W.row v → v ∈ W.row u) (h0 : 0 ∉ W.fatal)
    (hne : (W.row 0).Nonempty) {v : ℕ} (hv : W.Safe v) : ∀ u ∈ W.row v,
      Relation.ReflTransGen (fun x y => y ∈ entryGraph W x) (0, (W.row 0).min' hne) (v, u) := by
  induction hv with
  | refl => intro u hu; exact (entries_connected h0 hne u hu).1
  | @tail v w hv hw ih =>
      intro u hu
      have h₁ := ih w hw.1
      have hvC := World.Safe.notMem_fatal hv h0
      have h₂ : (w, v) ∈ entryGraph W (v, w) :=
        mem_entryGraph.mpr ⟨⟨hvC, hw.1⟩, mem_entryNeighbors.mpr (.inr ⟨rfl, rfl⟩)⟩
      have hne' : (W.row w).Nonempty := ⟨u, hu⟩
      exact (h₁.tail h₂).trans ((entries_connected hw.2 hne' v (hsymm _ _ hw.1)).2.trans
        (entries_connected hw.2 hne' u hu).1)

/-- The marked leaves that can be reached belong to edges between `K` and the fatal vertices. -/
theorem reach_boundary {U : Set Entry} {x m : Entry} (hx : W.Safe x.1)
    (h : Reach (entryGraph W) U x m) : W.Safe m.1 ∨ m.1 ∈ W.fatal ∧ W.Safe m.2 := by
  have key : ∀ {x y : Entry}, (W.Safe x.1 ∨ x.1 ∈ W.fatal ∧ W.Safe x.2) → y ∈ entryGraph W x →
      W.Safe y.1 ∨ y.1 ∈ W.fatal ∧ W.Safe y.2 := by
    intro x y hx hy
    rw [mem_entryGraph] at hy
    have hx := hx.resolve_right fun h => hy.1.1 h.1
    rcases mem_entryNeighbors.mp hy.2 with h | h
    · rw [h.1]; exact .inl hx
    · rw [h.1, h.2]
      by_cases hC : x.2 ∈ W.fatal
      · exact .inr ⟨hC, hx⟩
      · exact .inl (hx.tail ⟨hy.1.2, hC⟩)
  induction h with
  | single h => exact key (.inl hx) h.1
  | tail _ h ih => exact key ih h.1

/-- The value at the beginning is at least `2 ^ (-d)`. -/
theorem le_searchValue_init (hsymm : ∀ u v, u ∈ W.row v → v ∈ W.row u) (h0 : 0 ∉ W.fatal)
    (ht : W.Safe t.1) (ht' : t.2 ∈ W.row t.1) (hne : (W.row 0).Nonempty) :
    (1 / 2 : ℝ) ^ (T.filter fun e => e.1 ∈ W.fatal ∧ W.Safe e.2).card ≤
      searchValue W T t (Search.init W.row) := by
  have hinit : Search.init W.row = ⟨[0], [(0, (W.row 0).min' hne)], {(0, (W.row 0).min' hne)}⟩ := by
    simp [Search.init, hne]
  set e₀ : Entry := (0, (W.row 0).min' hne) with he₀
  have hle : ∀ m : ℕ, (1 / 2 : ℝ) ^ m ≤ 1 := fun m => pow_le_one₀ (by norm_num) (by norm_num)
  rw [hinit]
  by_cases hte : t = e₀
  · have : searchValue W T t ⟨[0], [e₀], {e₀}⟩ = 1 := by simp [searchValue, hte]
    rw [this]; exact hle _
  · have ho : ¬ Over W t ⟨[0], [e₀], {e₀}⟩ := by
      rintro (h | ⟨e, he, hC⟩)
      · exact hte (by simpa using h)
      · rw [Finset.mem_singleton.mp he] at hC; exact h0 hC
    rw [searchValue_of_not_over ho]
    have hU : ({e | e ∉ ({e₀} : Finset Entry)} : Set Entry) = Set.univ \ {e₀} := by
      ext e; simp
    have hr : Reach (entryGraph W) Set.univ e₀ t := by
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp
        (entry_reachable hsymm h0 hne ht t.2 ht') with h | h
      · exact absurd h hte
      · have : ∀ {y}, Relation.TransGen (fun x y => y ∈ entryGraph W x) e₀ y →
            Reach (entryGraph W) Set.univ e₀ y := by
          intro y h
          induction h with
          | single h => exact .single ⟨h, trivial⟩
          | tail _ h ih => exact ih.tail ⟨h, trivial⟩
        exact this h
    have hr' := hr.part_of.resolve_left hte
    simp only
    rw [hU, potential, ite_eq_left hr']
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.card_le_card fun m hm => ?_)
    simp only [marks, markedEntries, Finset.mem_filter] at hm ⊢
    refine ⟨hm.1.1, hm.1.2, ?_⟩
    rcases reach_boundary (x := e₀) .refl hm.2 with h | h
    · exact absurd hm.1.2 (h.notMem_fatal h0)
    · exact h.2

end FatalVertices
