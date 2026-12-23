import FatalVertices.Model

/-!
# Walks of a deterministic strategy

For the proofs it is convenient to describe a walk by the set of its routes.
`World.Run σ s vs` says that at some moment the walker is alive and has followed
the route `vs`, where the most recent vertex comes first. We show that the walk
of a strategy on two graphs is the same as long as the walker stays in a set in
which the two graphs look the same (`common_exit`), and that walks on
isomorphic parts of two graphs correspond to each other (`Run.map`).
-/

open scoped Classical

namespace FatalVertices

/-- What determines a walk: the row of every vertex and the set of the fatal
vertices. -/
structure World (V : Type*) where
  row : V → Finset V
  fatal : Set V

/-- A deterministic strategy for walks on `V`. -/
abbrev Policy (V : Type*) := List (V × Finset V) → Option V

namespace World

variable {V V' : Type*} {W W' W₁ W₂ : World V} {σ : Policy V} {s v w : V} {us vs : List V}
  {A : Set V}

/-- What the walker has seen on a route. -/
def view (W : World V) (vs : List V) : List (V × Finset V) := vs.map fun v => (v, W.row v)

/-- At some moment the walker is alive and has followed the route `vs`. -/
inductive Run (W : World V) (σ : Policy V) (s : V) : List V → Prop
  | start : Run W σ s [s]
  | move {v : V} {vs : List V} {w : V} : Run W σ s (v :: vs) → σ (W.view (v :: vs)) = some w →
      w ∈ W.row v → w ∉ W.fatal → Run W σ s (w :: v :: vs)

/-- The walker visits `v`. -/
def Visits (W : World V) (σ : Policy V) (s v : V) : Prop := ∃ vs, W.Run σ s (v :: vs)

theorem Run.ne_nil (h : W.Run σ s vs) : vs ≠ [] := by cases h <;> simp

theorem Run.inv (h : W.Run σ s (w :: v :: vs)) :
    W.Run σ s (v :: vs) ∧ σ (W.view (v :: vs)) = some w ∧ w ∈ W.row v ∧ w ∉ W.fatal := by
  cases h with
  | move h₁ h₂ h₃ h₄ => exact ⟨h₁, h₂, h₃, h₄⟩

theorem Run.start_suffix (h : W.Run σ s vs) : [s] <:+ vs := by
  induction h with
  | start => exact List.suffix_rfl
  | move _ _ _ _ ih => exact ih.trans (List.suffix_cons _ _)

theorem Run.of_suffix (h : W.Run σ s vs) (hu : us <:+ vs) (h0 : us ≠ []) : W.Run σ s us := by
  induction h with
  | start =>
      rcases List.suffix_cons_iff.mp hu with rfl | hu
      · exact .start
      · exact absurd (List.suffix_nil.mp hu) h0
  | move h₁ h₂ h₃ h₄ ih =>
      rcases List.suffix_cons_iff.mp hu with rfl | hu
      · exact .move h₁ h₂ h₃ h₄
      · exact ih hu

theorem Run.visits (h : W.Run σ s vs) (hv : v ∈ vs) : W.Visits σ s v := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hv
  exact ⟨l₂, h.of_suffix ⟨l₁, rfl⟩ (by simp)⟩

/-- A deterministic strategy has only one walk. -/
theorem Run.comparable (h : W.Run σ s vs) (h' : W.Run σ s us) : vs <:+ us ∨ us <:+ vs := by
  induction h with
  | start => exact .inl h'.start_suffix
  | @move v vs w h₁ h₂ h₃ h₄ ih =>
      rcases ih with ih | ih
      · obtain ⟨l, rfl⟩ := ih
        rcases List.eq_nil_or_concat l with rfl | ⟨l, x, rfl⟩
        · exact .inr (List.suffix_cons _ _)
        · have hx : x :: v :: vs <:+ l.concat x ++ v :: vs := ⟨l, by simp⟩
          have := (h'.of_suffix hx (by simp)).inv.2.1
          rw [h₂] at this
          cases this
          exact .inl hx
      · exact .inr (ih.trans (List.suffix_cons _ _))

/-- The walk on `W` is mapped to the walk on `W'`, as long as the walker leaves
only vertices of `A`. -/
theorem Run.map {W' : World V'} {σ' : Policy V'} {f : V → V'}
    (hrow : ∀ v ∈ A, W'.row (f v) = (W.row v).image f)
    (hfatal : ∀ v ∈ A, ∀ w ∈ W.row v, f w ∈ W'.fatal → w ∈ W.fatal)
    (hσ : ∀ vs, (∀ v ∈ vs, v ∈ A) → ∀ w, σ (W.view vs) = some w →
      σ' (W'.view (vs.map f)) = some (f w))
    (h : W.Run σ s vs) (hA : ∀ v ∈ vs.tail, v ∈ A) : W'.Run σ' (f s) (vs.map f) := by
  induction h with
  | start => exact .start
  | @move v vs w h₁ h₂ h₃ h₄ ih =>
      simp only [List.tail_cons] at hA
      have hv : v ∈ A := hA v (by simp)
      refine .move (ih fun u hu => hA u (List.mem_cons_of_mem _ hu))
        (hσ _ hA _ h₂) ?_ fun hw => h₄ (hfatal v hv w h₃ hw)
      rw [hrow v hv]
      exact Finset.mem_image_of_mem _ h₃

theorem view_congr (hrow : ∀ v ∈ vs, W₁.row v = W₂.row v) : W₁.view vs = W₂.view vs :=
  List.map_congr_left fun v hv => by rw [hrow v hv]

/-- Two worlds that look the same on `A` have the same walk as long as the walker
leaves only vertices of `A`. -/
theorem Run.congr (hrow : ∀ v ∈ A, W₁.row v = W₂.row v)
    (hfatal : ∀ v ∈ A, ∀ w ∈ W₁.row v, w ∈ W₂.fatal → w ∈ W₁.fatal)
    (h : W₁.Run σ s vs) (hA : ∀ v ∈ vs.tail, v ∈ A) : W₂.Run σ s vs := by
  have := Run.map (W := W₁) (W' := W₂) (σ := σ) (σ' := σ) (f := id) (A := A)
    (fun v hv => by simp [hrow v hv]) hfatal
    (fun vs hvs w hw => by
      rw [List.map_id, ← view_congr fun v hv => hrow v (hvs v hv)]; exact hw) h hA
  simpa using this

/-- The first step out of `A`. -/
theorem Run.exit (h : W.Run σ s vs) (hs : s ∈ A) (hx : ∃ v ∈ vs, v ∉ A) :
    ∃ w v us, w :: v :: us <:+ vs ∧ w ∉ A ∧ ∀ u ∈ v :: us, u ∈ A := by
  induction h with
  | start => obtain ⟨v, hv, hvA⟩ := hx; simp at hv; exact absurd (hv ▸ hs) hvA
  | @move v vs w h₁ h₂ h₃ h₄ ih =>
      by_cases hA : ∀ u ∈ v :: vs, u ∈ A
      · obtain ⟨x, hx, hxA⟩ := hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨x, v, vs, List.suffix_rfl, hxA, hA⟩
        · exact absurd (hA x hx) hxA
      · push Not at hA
        obtain ⟨w', v', us, hs', h'⟩ := ih hA
        exact ⟨w', v', us, hs'.trans (List.suffix_cons _ _), h'⟩

/-- Suppose that two worlds look the same on `A`. If a strategy leaves `A` alive
in both of them, then it leaves `A` through the same vertex, and this vertex is
not fatal in either of them. -/
theorem common_exit (hs : s ∈ A) (hrow : ∀ v ∈ A, W₁.row v = W₂.row v)
    (hfatal : ∀ v ∈ A, v ∈ W₁.fatal ↔ v ∈ W₂.fatal)
    (h₁ : W₁.Run σ s vs) (h₂ : W₂.Run σ s us)
    (x₁ : ∃ v ∈ vs, v ∉ A) (x₂ : ∃ v ∈ us, v ∉ A) :
    ∃ v ∈ A, ∃ w ∉ A, w ∈ W₁.row v ∧ w ∉ W₁.fatal ∧ w ∉ W₂.fatal := by
  obtain ⟨w, v, l, hsuf, hw, hl⟩ := h₁.exit hs x₁
  obtain ⟨w', v', l', hsuf', hw', hl'⟩ := h₂.exit hs x₂
  have r := h₁.of_suffix hsuf (by simp)
  have r' := h₂.of_suffix hsuf' (by simp)
  -- the parts before the exit are walks in the other world as well
  have key : ∀ {W W' : World V}, (∀ v ∈ A, W.row v = W'.row v) →
      (∀ v ∈ A, v ∈ W.fatal ↔ v ∈ W'.fatal) → ∀ {vs}, W.Run σ s vs → (∀ v ∈ vs, v ∈ A) →
      W'.Run σ s vs := by
    intro W W' hrow hfatal vs h hA
    induction h with
    | start => exact .start
    | @move v vs w h₁ h₂ h₃ h₄ ih =>
        have hA' : ∀ u ∈ v :: vs, u ∈ A := fun u hu => hA u (List.mem_cons_of_mem _ hu)
        refine .move (ih hA') ?_ (hrow v (hA' v (by simp)) ▸ h₃)
          fun hw => h₄ ((hfatal w (hA w (by simp))).mpr hw)
        rw [← view_congr fun v hv => hrow v (hA' v hv)]
        exact h₂
  have q := key hrow hfatal r.inv.1 hl
  have q' := key (fun v hv => (hrow v hv).symm) (fun v hv => (hfatal v hv).symm) r'.inv.1 hl'
  have cmp : ∀ {a b : List V} {x : V}, a <:+ x :: b ∨ x :: b <:+ a → (∀ u ∈ a, u ∈ A) → x ∉ A →
      a <:+ b := by
    intro a b x h ha hx
    rcases h with h | h
    · rcases List.suffix_cons_iff.mp h with rfl | h
      · exact absurd (ha x (by simp)) hx
      · exact h
    · exact absurd (ha x (h.subset (by simp))) hx
  have e₁ : v :: l <:+ v' :: l' := cmp (q.comparable r') hl hw'
  have e₂ : v' :: l' <:+ v :: l := cmp (q'.comparable r) hl' hw
  have e : v :: l = v' :: l' := e₁.eq_of_length (le_antisymm e₁.length_le e₂.length_le)
  have hv : ∀ u ∈ v :: l, W₁.row u = W₂.row u := fun u hu => hrow u (hl u hu)
  have hww : w = w' := by
    have a := r.inv.2.1
    have b := r'.inv.2.1
    rw [← e, ← view_congr hv, a] at b
    exact Option.some.inj b
  exact ⟨v, hl v (by simp), w, hw, r.inv.2.2.1, r.inv.2.2.2, hww ▸ r'.inv.2.2.2⟩

end World

/-! ### The walks of the model -/

/-- A strategy, seen as a strategy for walks on `Fin n`. -/
noncomputable def Strategy.policy (σ : Strategy) (n : ℕ) : Policy (Fin n) := fun h =>
  (σ (h.map fun p => ((p.1 : ℕ), p.2.map Fin.valEmbedding))).bind fun w =>
    if h : w < n then some ⟨w, h⟩ else none

namespace Instance

variable {n : ℕ} (I : Instance n) (σ : Strategy)

/-- An instance as a world. -/
noncomputable def world : World (Fin n) where
  row v := I.graph.neighborFinset v
  fatal := {v | v ∈ I.fatal}

theorem policy_view (vs : List (Fin n)) (u : Fin n) :
    σ.policy n (I.world.view vs) = some u ↔ σ (I.history vs) = some (u : ℕ) := by
  have : (I.world.view vs).map (fun p => ((p.1 : ℕ), p.2.map Fin.valEmbedding)) = I.history vs := by
    simp [World.view, history, world, row]
  unfold Strategy.policy
  rw [this]
  cases h : σ (I.history vs) with
  | none => simp
  | some w =>
      by_cases hw : w < n
      · simp [hw, Fin.ext_iff]
      · have := u.isLt
        simp only [Option.bind_some, hw, dite_false, Option.some.injEq]
        constructor
        · intro h; cases h
        · intro h; omega

theorem run_step {x : State n} (hx : I.world.Run (σ.policy n) I.source x.route) :
    I.world.Run (σ.policy n) I.source (I.step σ x).route := by
  obtain ⟨route, status⟩ := x
  match route, status, hx with
  | [], _, hx => exact absurd rfl hx.ne_nil
  | v :: vs, .stopped, hx => exact hx
  | v :: vs, .captured, hx => exact hx
  | v :: vs, .walking, hx =>
      unfold step
      cases h : σ (I.history (v :: vs)) with
      | none => simpa [h] using hx
      | some w =>
          simp only [h]
          split_ifs with h₁ h₂
          · exact hx
          · refine .move hx ((I.policy_view σ _ _).mpr ?_) ?_ h₂
            · simpa using h
            · simpa [world] using h₁.2
          · exact hx

theorem walk_run (m : ℕ) : I.world.Run (σ.policy n) I.source (I.walk σ m).route := by
  induction m with
  | zero => exact .start
  | succ m ih => rw [walk, Function.iterate_succ_apply']; exact I.run_step σ ih

theorem run_walk {vs : List (Fin n)} (h : I.world.Run (σ.policy n) I.source vs) :
    I.walk σ (vs.length - 1) = ⟨vs, .walking⟩ := by
  induction h with
  | start => rfl
  | @move v vs w h₁ h₂ h₃ h₄ ih =>
      have : (w :: v :: vs).length - 1 = ((v :: vs).length - 1) + 1 := by simp
      rw [this, walk, Function.iterate_succ_apply', ← walk, ih]
      have hw := (I.policy_view σ _ _).mp h₂
      have hadj : ∃ hw : (w : ℕ) < n, I.graph.Adj v ⟨w, hw⟩ := ⟨w.isLt, by simpa [world] using h₃⟩
      have hf : (⟨(w : ℕ), hadj.1⟩ : Fin n) ∉ I.fatal := h₄
      unfold step
      simp only [hw]
      rw [dite_eq_left hadj, ite_eq_right hf]

theorem mem_visited {v : Fin n} :
    v ∈ I.visited σ ↔ I.world.Visits (σ.policy n) I.source v := by
  simp only [visited, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨m, hm⟩
    exact (I.walk_run σ m).visits hm
  · rintro ⟨vs, h⟩
    exact ⟨_, by rw [I.run_walk σ h]; simp⟩

theorem visited_subset_safe : I.visited σ ⊆ I.safe := by
  intro v hv
  obtain ⟨vs, h⟩ := (I.mem_visited σ).mp hv
  have key : ∀ {us : List (Fin n)}, I.world.Run (σ.policy n) I.source us →
      ∀ u ∈ us, u ∈ I.safe := by
    intro us h
    induction h with
    | start =>
        intro u hu
        simp only [List.mem_singleton] at hu
        subst hu
        simp only [safe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨.nil, by simpa using I.source_safe⟩
    | @move v vs w h₁ h₂ h₃ h₄ ih =>
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · have hv := ih v (by simp)
          simp only [safe, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          obtain ⟨p, hp⟩ := hv
          have hadj : I.graph.Adj v u := by simpa [world] using h₃
          refine ⟨p.concat hadj, fun x hx => ?_⟩
          have hx' : x ∈ p.support ∨ x = u := by
            simpa [SimpleGraph.Walk.support_concat] using hx
          rcases hx' with hx | rfl
          · exact hp x hx
          · exact h₄
        · exact ih u hu
  exact key h v (by simp)

theorem source_mem_safe : I.source ∈ I.safe := by
  simp only [safe, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨.nil, by simpa using I.source_safe⟩

theorem source_mem_visited : I.source ∈ I.visited σ :=
  (I.mem_visited σ).mpr ⟨[], .start⟩

end Instance

end FatalVertices
