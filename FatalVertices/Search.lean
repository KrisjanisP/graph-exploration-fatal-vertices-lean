import FatalVertices.Walk
import FatalVertices.Potential

/-!
# The strategy (Algorithm 1)

A vertex `v` with the neighbours `u₁ < ⋯ < u_r` is replaced by the path of the entries
`(v, u₁), …, (v, u_r)`, and the entries `(v, u)` and `(u, v)` are joined. The walker performs a
depth-first search on the entries. A step between two entries of the same vertex is made in
memory only, and a step between `(v, u)` and `(u, v)` crosses the edge `vu`. An entry has at
most two unvisited neighbours when the search is there, so that a coin decides where to go.

The search is defined for arbitrary rows. The walker knows only the rows of the vertices at
which it has been, and this is sufficient (`run_congr`, `search_run`).
-/

open scoped Classical

namespace FatalVertices

/-- An entry `(v, u)` belongs to the vertex `v` and to its neighbour `u`. -/
abbrev Entry := ℕ × ℕ

/-- The label before `u` in a row. -/
def before (R : Finset ℕ) (u : ℕ) : Option ℕ :=
  if h : (R.filter (· < u)).Nonempty then some ((R.filter (· < u)).max' h) else none

/-- The label after `u` in a row. -/
def after (R : Finset ℕ) (u : ℕ) : Option ℕ :=
  if h : (R.filter (u < ·)).Nonempty then some ((R.filter (u < ·)).min' h) else none

/-- The neighbours of the entry `(v, u)`: the entries before and after it on the path of `v`,
and the entry `(u, v)`. -/
def entryNeighbors (ρ : ℕ → Finset ℕ) (e : Entry) : List Entry :=
  ((before (ρ e.1) e.2).toList ++ (after (ρ e.1) e.2).toList).map (fun w => (e.1, w)) ++
    [(e.2, e.1)]

/-- The state of the search: the vertices at which the walker has been, the most recent one
first; the entries on the current branch, the current one first; and the visited entries. -/
structure Search where
  route : List ℕ
  branch : List Entry
  seen : Finset Entry

namespace Search

/-- The walker crosses an edge only if the next entry belongs to another vertex. -/
def goTo (route : List ℕ) (e e' : Entry) : List ℕ := if e'.1 = e.1 then route else e'.1 :: route

/-- The unvisited neighbours of an entry. -/
def choices (ρ : ℕ → Finset ℕ) (seen : Finset Entry) (e : Entry) : List Entry :=
  (entryNeighbors ρ e).filter fun e' => decide (e' ∉ seen)

/-- One step of the search. If the current entry has unvisited neighbours, the coin `b` selects
the first or the last one of them, and otherwise the search goes back. -/
def step (ρ : ℕ → Finset ℕ) (b : Bool) (s : Search) : Search :=
  match s.branch with
  | [] => s
  | e :: st =>
      match if b then (choices ρ s.seen e).head? else (choices ρ s.seen e).getLast? with
      | some e' => ⟨goTo s.route e e', e' :: e :: st, insert e' s.seen⟩
      | none =>
          match st with
          | [] => ⟨s.route, [], s.seen⟩
          | e' :: st' => ⟨goTo s.route e e', e' :: st', s.seen⟩

/-- The search starts at the first entry of the source. -/
def init (ρ : ℕ → Finset ℕ) : Search :=
  if h : (ρ 0).Nonempty then ⟨[0], [(0, (ρ 0).min' h)], {(0, (ρ 0).min' h)}⟩ else ⟨[0], [], ∅⟩

/-- The state after `k` steps, where the coins are given by `ω`. -/
def run (ρ : ℕ → Finset ℕ) (ω : ℕ → Bool) : ℕ → Search
  | 0 => init ρ
  | k + 1 => step ρ (ω k) (run ρ ω k)

end Search

/-- The rows that occur in a history. -/
def History.rows (h : History) (v : ℕ) : Finset ℕ :=
  ((h.find? fun e => e.1 = v).map Prod.snd).getD ∅

/-- The strategy: the walker repeats the search with the rows that it knows and moves to the next
vertex on the route. -/
noncomputable def search (ω : ℕ → Bool) : Strategy := fun h =>
  if H : ∃ w k, (Search.run h.rows ω k).route = w :: h.map Prod.fst then some H.choose else none

/-! ### Neighbouring entries -/

section Entries

variable {R : Finset ℕ} {u w v : ℕ} {ρ : ℕ → Finset ℕ} {e e' : Entry}

theorem before_eq_some : before R u = some w ↔ w ∈ R ∧ w < u ∧ ∀ x ∈ R, x < u → x ≤ w := by
  unfold before
  split_ifs with h
  · rw [Option.some.injEq, Finset.max'_eq_iff]
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩; exact ⟨h₁, h₂, fun x hx hxu => h₃ x ⟨hx, hxu⟩⟩
    · rintro ⟨h₁, h₂, h₃⟩; exact ⟨⟨h₁, h₂⟩, fun x hx => h₃ x hx.1 hx.2⟩
  · simp only [false_iff]
    rintro ⟨h₁, h₂, -⟩
    exact h ⟨w, by simp [h₁, h₂]⟩

theorem after_eq_some : after R u = some w ↔ w ∈ R ∧ u < w ∧ ∀ x ∈ R, u < x → w ≤ x := by
  unfold after
  split_ifs with h
  · rw [Option.some.injEq, Finset.min'_eq_iff]
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩; exact ⟨h₁, h₂, fun x hx hxu => h₃ x ⟨hx, hxu⟩⟩
    · rintro ⟨h₁, h₂, h₃⟩; exact ⟨⟨h₁, h₂⟩, fun x hx => h₃ x hx.1 hx.2⟩
  · simp only [false_iff]
    rintro ⟨h₁, h₂, -⟩
    exact h ⟨w, by simp [h₁, h₂]⟩

theorem after_of_before (hu : u ∈ R) (h : before R u = some w) : after R w = some u := by
  rw [before_eq_some] at h
  rw [after_eq_some]
  refine ⟨hu, h.2.1, fun x hx hwx => ?_⟩
  by_contra hc
  exact absurd (h.2.2 x hx (not_le.mp hc)) (not_le.mpr hwx)

theorem before_of_after (hu : u ∈ R) (h : after R u = some w) : before R w = some u := by
  rw [after_eq_some] at h
  rw [before_eq_some]
  refine ⟨hu, h.2.1, fun x hx hxw => ?_⟩
  by_contra hc
  exact absurd (h.2.2 x hx (not_le.mp hc)) (not_le.mpr hxw)

theorem mem_entryNeighbors : e' ∈ entryNeighbors ρ e ↔
    (e'.1 = e.1 ∧ (before (ρ e.1) e.2 = some e'.2 ∨ after (ρ e.1) e.2 = some e'.2)) ∨
      (e'.1 = e.2 ∧ e'.2 = e.1) := by
  obtain ⟨v', u'⟩ := e'
  simp only [entryNeighbors, List.mem_append, List.mem_map, Option.mem_toList,
    Prod.mk.injEq, List.mem_singleton]
  constructor
  · rintro (⟨w, hw, rfl, rfl⟩ | h)
    · exact .inl ⟨rfl, hw⟩
    · exact .inr h
  · rintro (⟨rfl, h⟩ | h)
    · exact .inl ⟨u', h, rfl, rfl⟩
    · exact .inr h

theorem entryNeighbors_length : (entryNeighbors ρ e).length ≤ 3 := by
  have h : ∀ o : Option ℕ, o.toList.length ≤ 1 := by rintro (_ | _) <;> simp
  have h₁ := h (before (ρ e.1) e.2)
  have h₂ := h (after (ρ e.1) e.2)
  simp only [entryNeighbors, List.length_append, List.length_map, List.length_singleton]
  omega

/-- The first entry of a vertex has at most two neighbours. -/
theorem entryNeighbors_length_first (h : (ρ v).Nonempty) :
    (entryNeighbors ρ (v, (ρ v).min' h)).length ≤ 2 := by
  have h₁ : before (ρ v) ((ρ v).min' h) = none := by
    rw [Option.eq_none_iff_forall_ne_some]
    intro w hw
    rw [before_eq_some] at hw
    exact absurd (Finset.min'_le _ _ hw.1) (not_le.mpr hw.2.1)
  have h₂ : (after (ρ v) ((ρ v).min' h)).toList.length ≤ 1 := by
    cases after (ρ v) ((ρ v).min' h) <;> simp
  simp only [entryNeighbors, h₁, List.length_append, List.length_map, List.length_singleton,
    Option.toList_none, List.length_nil]
  omega

theorem mem_row_of_mem_entryNeighbors (hsymm : ∀ u v, u ∈ ρ v → v ∈ ρ u) (he : e.2 ∈ ρ e.1)
    (h : e' ∈ entryNeighbors ρ e) : e'.2 ∈ ρ e'.1 := by
  rcases mem_entryNeighbors.mp h with ⟨h₁, h₂ | h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁]; exact (before_eq_some.mp h₂).1
  · rw [h₁]; exact (after_eq_some.mp h₂).1
  · rw [h₁, h₂]; exact hsymm _ _ he

theorem entryNeighbors_symm (he : e.2 ∈ ρ e.1) (h : e' ∈ entryNeighbors ρ e) :
    e ∈ entryNeighbors ρ e' := by
  rw [mem_entryNeighbors] at h ⊢
  rcases h with ⟨h₁, h₂ | h₂⟩ | ⟨h₁, h₂⟩
  · exact .inl ⟨h₁.symm, .inr (h₁ ▸ after_of_before he h₂)⟩
  · exact .inl ⟨h₁.symm, .inl (h₁ ▸ before_of_after he h₂)⟩
  · exact .inr ⟨h₂.symm, h₁.symm⟩

end Entries

/-! ### Steps of the search -/

namespace Search

variable {ρ ρ' : ℕ → Finset ℕ} {s : Search} {b : Bool} {ω : ℕ → Bool} {e e' : Entry} {j k : ℕ}

theorem mem_choices {seen : Finset Entry} :
    e' ∈ choices ρ seen e ↔ e' ∈ entryNeighbors ρ e ∧ e' ∉ seen := by simp [choices]

/-- A step enters an unvisited neighbour of the current entry, or it goes back. -/
theorem step_cases (ρ : ℕ → Finset ℕ) (b : Bool) (s : Search) :
    (s.branch = [] ∧ step ρ b s = s) ∨
    (∃ e st, s.branch = e :: st ∧ ∃ e' ∈ choices ρ s.seen e,
      step ρ b s = ⟨goTo s.route e e', e' :: e :: st, insert e' s.seen⟩) ∨
    (∃ e, s.branch = [e] ∧ choices ρ s.seen e = [] ∧ step ρ b s = ⟨s.route, [], s.seen⟩) ∨
    (∃ e e' st, s.branch = e :: e' :: st ∧ choices ρ s.seen e = [] ∧
      step ρ b s = ⟨goTo s.route e e', e' :: st, s.seen⟩) := by
  obtain ⟨route, branch, seen⟩ := s
  cases branch with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons e st =>
      right
      cases h : (if b then (choices ρ seen e).head? else (choices ρ seen e).getLast?) with
      | some e' =>
          refine .inl ⟨e, st, rfl, e', ?_, by simp [step, h]⟩
          cases b with
          | false => exact List.mem_of_getLast? (by simpa using h)
          | true => exact List.mem_of_head? (by simpa using h)
      | none =>
          have hc : choices ρ seen e = [] := by
            cases b with
            | false => simpa using h
            | true => simpa using h
          right
          cases st with
          | nil => exact .inl ⟨e, rfl, hc, by simp [step, h]⟩
          | cons e' st => exact .inr ⟨e, e', st, rfl, hc, by simp [step, h]⟩

/-- A step uses only the row of the vertex of the current entry. -/
theorem step_congr (h : ∀ e st, s.branch = e :: st → ρ e.1 = ρ' e.1) :
    step ρ b s = step ρ' b s := by
  obtain ⟨route, branch, seen⟩ := s
  cases branch with
  | nil => rfl
  | cons e st =>
      have : choices ρ seen e = choices ρ' seen e := by
        simp only [choices, entryNeighbors, h e st rfl]
      simp only [step, this]

theorem suffix_goTo (route : List ℕ) (e e' : Entry) : route <:+ goTo route e e' := by
  unfold goTo; split_ifs
  · exact List.suffix_rfl
  · exact List.suffix_cons _ _

theorem route_suffix_step : s.route <:+ (step ρ b s).route := by
  rcases step_cases ρ b s with
    ⟨-, h⟩ | ⟨e, st, -, e', -, h⟩ | ⟨e, -, -, h⟩ | ⟨e, e', st, -, -, h⟩ <;>
    rw [h]
  · exact suffix_goTo _ _ _
  · exact suffix_goTo _ _ _

theorem route_suffix_run (hjk : j ≤ k) : (run ρ ω j).route <:+ (run ρ ω k).route := by
  induction k, hjk using Nat.le_induction with
  | base => exact List.suffix_rfl
  | succ k _ ih => exact ih.trans route_suffix_step

theorem init_route : (init ρ).route = [0] := by unfold init; split_ifs <;> rfl

theorem zero_mem_route : 0 ∈ (run ρ ω k).route := by
  have := route_suffix_run (ρ := ρ) (ω := ω) (Nat.zero_le k)
  rw [run, init_route] at this
  exact this.subset (by simp)

/-- The walker is at the vertex of the current entry. -/
def Located (s : Search) : Prop := ∀ e st, s.branch = e :: st → ∃ r, s.route = e.1 :: r

theorem located_goTo {r : List ℕ} : ∃ r', goTo (e.1 :: r) e e' = e'.1 :: r' := by
  unfold goTo; split_ifs with h
  · exact ⟨r, by rw [h]⟩
  · exact ⟨_, rfl⟩

theorem located_run : Located (run ρ ω k) := by
  induction k with
  | zero =>
      intro e st h
      simp only [run, init] at h ⊢
      split_ifs at h ⊢ with h₀
      simp only [List.cons.injEq] at h
      exact ⟨[], by rw [← h.1]⟩
  | succ k ih =>
      intro f st' hf
      rw [run] at hf ⊢
      rcases step_cases ρ (ω k) (run ρ ω k) with ⟨-, h⟩ | ⟨e, st, hb, e', -, h⟩ | ⟨e, -, -, h⟩ |
        ⟨e, e', st, hb, -, h⟩ <;> rw [h] at hf ⊢
      · exact ih f st' hf
      · obtain ⟨r, hr⟩ := ih _ _ hb
        simp only [List.cons.injEq] at hf
        rw [hr, ← hf.1]; exact located_goTo
      · simp at hf
      · obtain ⟨r, hr⟩ := ih _ _ hb
        simp only [List.cons.injEq] at hf
        rw [hr, ← hf.1]; exact located_goTo

/-- The first `k + 1` steps use only the rows of the vertices visited in the first `k` steps. -/
theorem run_congr (h : ∀ v ∈ (run ρ ω k).route, ρ v = ρ' v) (hj : j ≤ k + 1) :
    run ρ ω j = run ρ' ω j := by
  induction j with
  | zero =>
      have := h 0 zero_mem_route
      simp only [run, init, this]
  | succ j ih =>
      rw [run, run, ← ih (by omega)]
      refine step_congr fun e st he => h _ ?_
      obtain ⟨r, hr⟩ := located_run e st he
      exact (route_suffix_run (show j ≤ k by omega)).subset (by rw [hr]; simp)

/-! ### Invariants -/

/-- The number of the steps between different vertices on the current branch. -/
def links : List Entry → ℕ
  | [] => 0
  | [_] => 0
  | e :: e' :: st => (if e'.1 = e.1 then 0 else 1) + links (e' :: st)

/-- The visited entries `(v, u)` for which `(u, v)` has been visited as well. -/
def both (seen : Finset Entry) : Finset Entry := seen.filter fun e => (e.2, e.1) ∈ seen

/-- What is always true during a search on symmetric rows. -/
structure Inv (ρ : ℕ → Finset ℕ) (s : Search) : Prop where
  chain : s.branch.IsChain fun e e' => e ∈ entryNeighbors ρ e'
  row : ∀ e ∈ s.seen, e.2 ∈ ρ e.1
  branch_seen : ∀ e ∈ s.branch, e ∈ s.seen
  located : Located s
  route_seen : ∀ v ∈ s.route, v = 0 ∨ ∃ u, (v, u) ∈ s.seen
  seen_route : ∀ e ∈ s.seen, e.1 ∈ s.route
  two : ∀ e ∈ s.branch, (choices ρ s.seen e).length ≤ 2
  closed : ∀ e ∈ s.seen, e ∉ s.branch → ∀ e' ∈ entryNeighbors ρ e, e' ∈ s.seen
  count : s.route.length + links s.branch ≤ 1 + (both s.seen).card

theorem mem_goTo {route : List ℕ} {v : ℕ} (h : v ∈ goTo route e e') : v ∈ route ∨ v = e'.1 := by
  unfold goTo at h; split_ifs at h
  · exact .inl h
  · simpa [or_comm] using h

theorem fst_mem_goTo {r : List ℕ} : e'.1 ∈ goTo (e.1 :: r) e e' := by
  obtain ⟨r', h⟩ := located_goTo (e := e) (e' := e') (r := r)
  rw [h]; simp

theorem choices_length_mono {seen seen' : Finset Entry} (h : seen ⊆ seen') :
    (choices ρ seen' e).length ≤ (choices ρ seen e).length := by
  unfold choices
  refine List.Sublist.length_le (List.monotone_filter_right _ fun x hx => ?_)
  simp only [decide_eq_true_eq] at hx ⊢
  exact fun hc => hx (h hc)

theorem inv_init : Inv ρ (init ρ) := by
  unfold init
  split_ifs with h
  · refine ⟨by simp, by simp [Finset.min'_mem], by simp, ?_, by simp, by simp, ?_, by simp,
      by simp [links]⟩
    · intro e st he
      simp only [List.cons.injEq] at he
      exact ⟨[], by rw [← he.1]⟩
    · intro e he
      simp only [List.mem_singleton] at he
      subst he
      exact (List.length_filter_le _ _).trans (entryNeighbors_length_first h)
  · exact ⟨by simp, by simp, by simp, by simp [Located], by simp, by simp, by simp, by simp,
      by simp [links]⟩

theorem inv_step (hsymm : ∀ u v, u ∈ ρ v → v ∈ ρ u) (hs : Inv ρ s) : Inv ρ (step ρ b s) := by
  rcases step_cases ρ b s with ⟨-, h⟩ | ⟨e, st, hb, e', he', h⟩ | ⟨e, hb, hc, h⟩ |
    ⟨e, e', st, hb, hc, h⟩ <;> rw [h]
  · exact hs
  · -- the search enters `e'`
    rw [mem_choices] at he'
    have he : e ∈ s.seen := hs.branch_seen e (by simp [hb])
    have hrow := hs.row e he
    obtain ⟨r, hr⟩ := hs.located e st hb
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := hs.chain
      rw [hb] at this
      exact List.isChain_cons_cons.mpr ⟨he'.1, this⟩
    · intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf
      · exact mem_row_of_mem_entryNeighbors hsymm hrow he'.1
      · exact hs.row f hf
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hs.branch_seen f (by rw [hb]; exact hf))
    · intro f st' hf
      simp only [List.cons.injEq] at hf
      rw [hr, ← hf.1]; exact located_goTo
    · intro v hv
      rcases mem_goTo hv with hv | rfl
      · exact (hs.route_seen v hv).imp id fun ⟨u, hu⟩ => ⟨u, Finset.mem_insert_of_mem hu⟩
      · exact .inr ⟨e'.2, Finset.mem_insert_self _ _⟩
    · intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf
      · rw [hr]; exact fst_mem_goTo
      · exact (suffix_goTo _ _ _).subset (hs.seen_route f hf)
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · -- the entry from which the search has come is not available
        have h₁ := entryNeighbors_symm hrow he'.1
        have h₂ : (choices ρ (insert f s.seen) f).length < (entryNeighbors ρ f).length := by
          refine List.length_filter_lt_length_iff_exists.mpr ⟨e, h₁, ?_⟩
          simp [he]
        have h₃ := entryNeighbors_length (ρ := ρ) (e := f)
        simp only
        omega
      · exact (choices_length_mono (Finset.subset_insert _ _)).trans
          (hs.two f (by rw [hb]; exact hf))
    · intro f hf hfb f' hf'
      simp only [List.mem_cons, not_or] at hfb
      rcases Finset.mem_insert.mp hf with rfl | hf
      · exact absurd rfl hfb.1
      · refine Finset.mem_insert_of_mem (hs.closed f hf ?_ f' hf')
        rw [hb]; simp [hfb.2.1, hfb.2.2]
    · have hcount := hs.count
      rw [hb] at hcount
      by_cases h₁ : e'.1 = e.1
      · have : (both s.seen).card ≤ (both (insert e' s.seen)).card :=
          Finset.card_le_card fun f hf => by
            simp only [both, Finset.mem_filter, Finset.mem_insert] at hf ⊢
            exact ⟨.inr hf.1, .inr hf.2⟩
        simp only [goTo, links, h₁, ite_true]
        omega
      · have h₂ : e'.1 = e.2 ∧ e'.2 = e.1 :=
          (mem_entryNeighbors.mp he'.1).resolve_left fun h => h₁ h.1
        have h₃ : (both s.seen).card + 2 ≤ (both (insert e' s.seen)).card := by
          have hne : e' ≠ e := fun h => he'.2 (h ▸ he)
          have hsw : (e.2, e.1) = e' := Prod.ext h₂.1.symm h₂.2.symm
          have hsw' : (e'.2, e'.1) = e := Prod.ext h₂.2 h₂.1
          have h₄ : e' ∉ insert e (both s.seen) := by
            simp only [both, Finset.mem_insert, Finset.mem_filter, not_or, not_and]
            exact ⟨hne, fun h => absurd h he'.2⟩
          have h₅ : e ∉ both s.seen := by
            simp only [both, Finset.mem_filter, not_and, hsw]
            exact fun _ => he'.2
          have h₆ : insert e' (insert e (both s.seen)) ⊆ both (insert e' s.seen) := by
            intro f hf
            simp only [both, Finset.mem_insert, Finset.mem_filter] at hf ⊢
            rcases hf with rfl | rfl | hf
            · exact ⟨.inl rfl, .inr (hsw' ▸ he)⟩
            · exact ⟨.inr he, .inl hsw⟩
            · exact ⟨.inr hf.1, .inr hf.2⟩
          have := Finset.card_le_card h₆
          rwa [Finset.card_insert_of_notMem h₄, Finset.card_insert_of_notMem h₅] at this
        have h₇ : e.1 ≠ e'.1 := Ne.symm h₁
        simp only [goTo, links, h₁, h₇, ite_false, List.length_cons]
        omega
  · -- the search returns to the source and stops
    have hcount := hs.count
    refine ⟨by simp, hs.row, by simp, by simp [Located], hs.route_seen, hs.seen_route, by simp,
      ?_, ?_⟩
    · intro f hf _ f' hf'
      by_cases hfe : f = e
      · subst hfe
        by_contra hc'
        have : f' ∈ choices ρ s.seen f := mem_choices.mpr ⟨hf', hc'⟩
        rw [hc] at this; simp at this
      · exact hs.closed f hf (by rw [hb]; simpa using hfe) f' hf'
    · simp only [links]
      omega
  · -- the search goes back to `e'`
    obtain ⟨r, hr⟩ := hs.located e _ hb
    have he'b : e' ∈ s.branch := by simp [hb]
    refine ⟨?_, hs.row, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := hs.chain
      rw [hb] at this
      exact (List.isChain_cons_cons.mp this).2
    · intro f hf; exact hs.branch_seen f (by rw [hb]; exact List.mem_cons_of_mem _ hf)
    · intro f st' hf
      simp only [List.cons.injEq] at hf
      rw [hr, ← hf.1]; exact located_goTo
    · intro v hv
      rcases mem_goTo hv with hv | rfl
      · exact hs.route_seen v hv
      · exact .inr ⟨e'.2, hs.branch_seen e' he'b⟩
    · intro f hf
      exact (suffix_goTo _ _ _).subset (hs.seen_route f hf)
    · intro f hf; exact hs.two f (by rw [hb]; exact List.mem_cons_of_mem _ hf)
    · intro f hf hfb f' hf'
      by_cases hfe : f = e
      · subst hfe
        by_contra hc'
        have : f' ∈ choices ρ s.seen f := mem_choices.mpr ⟨hf', hc'⟩
        rw [hc] at this; simp at this
      · refine hs.closed f hf ?_ f' hf'
        rw [hb]; simp only [List.mem_cons, not_or] at hfb ⊢; exact ⟨hfe, hfb⟩
    · have hcount := hs.count
      rw [hb] at hcount
      simp only [links] at hcount
      by_cases h₁ : e'.1 = e.1
      · simp only [goTo, h₁, ite_true] at hcount ⊢; omega
      · simp only [goTo, h₁, ite_false, List.length_cons] at hcount ⊢; omega

theorem inv_run (hsymm : ∀ u v, u ∈ ρ v → v ∈ ρ u) : Inv ρ (run ρ ω k) := by
  induction k with
  | zero => exact inv_init
  | succ k ih => exact inv_step hsymm ih

end Search

end FatalVertices
