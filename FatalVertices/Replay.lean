import FatalVertices.Search

/-!
# The strategy carries out the search

The walker knows only the rows of the vertices at which it has been. We show that its walk is
nevertheless the route of the search that uses all rows, until it enters a fatal vertex
(`search_run`). We also show that the search stops after a number of steps that is bounded by
the number of the entries (`branch_eq_nil`).
-/

open scoped Classical

namespace FatalVertices

variable {W : World ℕ} {ω : ℕ → Bool} {j k : ℕ} {vs : List ℕ} {v w : ℕ}

theorem rows_view (hv : v ∈ vs) : History.rows (W.view vs) v = W.row v := by
  induction vs with
  | nil => simp at hv
  | cons u vs ih =>
      by_cases h : u = v
      · subst h; simp [History.rows, World.view]
      · have hv' : v ∈ vs := (List.mem_cons.mp hv).resolve_left (Ne.symm h)
        have := ih hv'
        simp only [History.rows, World.view, List.map_cons] at this ⊢
        rw [List.find?_cons_of_neg (by simpa using h)]
        exact this

/-- The next vertex does not depend on the choices in the definition of `search`: two routes of the
same length of one search are equal. -/
theorem search_eq_some {h : History} : search ω h = some w ↔
    ∃ k, (Search.run h.rows ω k).route = w :: h.map Prod.fst := by
  have key : ∀ {i j}, i ≤ j → ∀ {a b}, (Search.run h.rows ω i).route = a :: h.map Prod.fst →
      (Search.run h.rows ω j).route = b :: h.map Prod.fst → a = b := by
    intro i j hij a b ha hb
    have hs := Search.route_suffix_run (ρ := h.rows) (ω := ω) hij
    rw [ha, hb] at hs
    exact (List.cons.inj (hs.eq_of_length (by simp))).1
  have key' : ∀ {i j a b}, (Search.run h.rows ω i).route = a :: h.map Prod.fst →
      (Search.run h.rows ω j).route = b :: h.map Prod.fst → a = b := by
    intro i j a b ha hb
    rcases le_total i j with hle | hle
    · exact key hle ha hb
    · exact (key hle hb ha).symm
  unfold search
  by_cases H : ∃ w k, (Search.run h.rows ω k).route = w :: h.map Prod.fst
  · rw [dite_eq_left H, Option.some.injEq]
    obtain ⟨k', hk'⟩ := H.choose_spec
    constructor
    · rintro rfl; exact ⟨k', hk'⟩
    · rintro ⟨k, hk⟩; exact key' hk' hk
  · rw [dite_eq_right H]
    simp only [false_iff, reduceCtorEq]
    rintro ⟨k, hk⟩; exact H ⟨w, k, hk⟩

/-- The strategy finds the next vertex on the route of the search. -/
theorem search_next (h : (Search.run W.row ω (k + 1)).route = w :: (Search.run W.row ω k).route) :
    search ω (W.view (Search.run W.row ω k).route) = some w := by
  have hfst : ∀ vs, (W.view vs).map Prod.fst = vs := fun vs => by
    simp [World.view, List.map_map, Function.comp_def]
  rw [search_eq_some]
  refine ⟨k + 1, ?_⟩
  rw [hfst, ← h]
  exact congrArg Search.route (Search.run_congr (fun v hv => (rows_view hv).symm) le_rfl).symm

/-- A step of the search leaves the route unchanged, or the walker moves to a neighbour. -/
theorem Search.route_step {ρ : ℕ → Finset ℕ} {s : Search} {b : Bool} (hs : Inv ρ s) :
    (step ρ b s).route = s.route ∨
      ∃ v r w, s.route = v :: r ∧ (step ρ b s).route = w :: v :: r ∧ w ∈ ρ v := by
  rcases step_cases ρ b s with ⟨-, h⟩ | ⟨e, st, hb, e', he', h⟩ | ⟨e, -, -, h⟩ |
    ⟨e, e', st, hb, -, h⟩ <;> rw [h]
  · exact .inl rfl
  · by_cases h₁ : e'.1 = e.1
    · exact .inl (by simp [goTo, h₁])
    · obtain ⟨r, hr⟩ := hs.located e st hb
      have h₂ : e'.1 = e.2 ∧ e'.2 = e.1 :=
        (mem_entryNeighbors.mp (mem_choices.mp he').1).resolve_left fun h => h₁ h.1
      refine .inr ⟨e.1, r, e'.1, hr, by simp [goTo, h₁, hr], ?_⟩
      rw [h₂.1]; exact hs.row e (hs.branch_seen e (by simp [hb]))
  · exact .inl rfl
  · by_cases h₁ : e'.1 = e.1
    · exact .inl (by simp [goTo, h₁])
    · obtain ⟨r, hr⟩ := hs.located e _ hb
      have hc := hs.chain
      rw [hb] at hc
      have h₂ : e.1 = e'.2 ∧ e.2 = e'.1 :=
        (mem_entryNeighbors.mp (List.isChain_cons_cons.mp hc).1).resolve_left fun h => h₁ h.1.symm
      refine .inr ⟨e.1, r, e'.1, hr, by simp [goTo, h₁, hr], ?_⟩
      rw [← h₂.2]; exact hs.row e (hs.branch_seen e (by simp [hb]))

/-- As long as the route of the search contains only safe vertices, the walker follows it. -/
theorem search_run (hsymm : ∀ u v, u ∈ W.row v → v ∈ W.row u)
    (h : ∀ v ∈ (Search.run W.row ω k).route, v ∉ W.fatal) :
    W.Run (search ω) 0 (Search.run W.row ω k).route := by
  induction k with
  | zero => rw [Search.run, Search.init_route]; exact .start
  | succ k ih =>
      have hsub := (Search.route_suffix_run (ρ := W.row) (ω := ω) (Nat.le_succ k)).subset
      have ih := ih fun v hv => h v (hsub hv)
      rcases Search.route_step (b := ω k) (Search.inv_run (ω := ω) (k := k) hsymm) with
        h₁ | ⟨v, r, w, h₁, h₂, h₃⟩
      · rw [Search.run, h₁]; exact ih
      · have hnext : (Search.run W.row ω (k + 1)).route = w :: (Search.run W.row ω k).route := by
          rw [h₁]; exact h₂
        have := search_next hnext
        rw [hnext] at h ⊢
        rw [h₁] at ih this h ⊢
        exact .move ih this h₃ (h w (by simp))

/-- The search stops after a bounded number of steps. -/
theorem branch_eq_nil (hsymm : ∀ u v, u ∈ W.row v → v ∈ W.row u) {T : Finset Entry}
    (hT : ∀ e : Entry, e.2 ∈ W.row e.1 → e ∈ T) (hk : 2 * T.card ≤ k) :
    (Search.run W.row ω k).branch = [] := by
  have key : ∀ k, (Search.run W.row ω k).branch = [] ∨
      2 * (Search.run W.row ω k).seen.card = k + 1 + (Search.run W.row ω k).branch.length := by
    intro k
    induction k with
    | zero =>
        simp only [Search.run, Search.init]
        split_ifs <;> simp
    | succ k ih =>
        rw [Search.run]
        rcases Search.step_cases W.row (ω k) (Search.run W.row ω k) with ⟨hb, h⟩ |
          ⟨e, st, hb, e', he', h⟩ | ⟨e, -, -, h⟩ | ⟨e, e', st, hb, -, h⟩ <;> rw [h]
        · exact .inl hb
        · right
          have := ih.resolve_left (by simp [hb])
          rw [hb] at this
          rw [Finset.card_insert_of_notMem (Search.mem_choices.mp he').2]
          simp only [List.length_cons] at this ⊢
          omega
        · exact .inl rfl
        · right
          have := ih.resolve_left (by simp [hb])
          rw [hb] at this
          simp only [List.length_cons] at this ⊢
          omega
  refine (key k).resolve_right fun h => ?_
  have : (Search.run W.row ω k).seen.card ≤ T.card :=
    Finset.card_le_card fun e he => hT e ((Search.inv_run hsymm).row e he)
  omega

end FatalVertices
