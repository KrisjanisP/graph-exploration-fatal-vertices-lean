import FatalVertices.Corridors

/-!
# Corridors that share a fatal vertex

The walker sees labels and not positions. If the wrong corridors of a block `J` lead to the
same fatal vertex, then the walker sees the label of this vertex in several corridors. We
compare this graph with the one in which each of these corridors has its own fatal vertex,
but in which the label of the common fatal vertex is given to the tip that is seen first.
The labellings of the two graphs are in this way mapped injectively to each other
(`passes_merge_le`), and the walks agree until the walker has read the last rows of two
corridors of the block.
-/

open scoped Classical

namespace FatalVertices

/-! ### Labels -/

section Pull

variable {P X : Type*} {W W₁ W₂ : World P} {f f₁ : P ↪ X} {σ : Policy X} {s p : P} {vs : List P}

/-- A strategy that works with labels becomes a strategy that works with positions. -/
noncomputable def pull (f : P ↪ X) (σ : Policy X) : Policy P := fun h =>
  (σ (h.map fun e => (f e.1, e.2.map f))).bind fun x =>
    if h : ∃ p, f p = x then some h.choose else none

theorem pull_eq_some {h : List (P × Finset P)} :
    pull f σ h = some p ↔ σ (h.map fun e => (f e.1, e.2.map f)) = some (f p) := by
  unfold pull
  cases σ (h.map fun e => (f e.1, e.2.map f)) with
  | none => simp
  | some x =>
      by_cases hx : ∃ p, f p = x
      · simp only [Option.bind_some, hx, dite_true, Option.some.injEq]
        constructor
        · rintro rfl; exact hx.choose_spec.symm
        · intro h; exact f.injective (hx.choose_spec.trans h)
      · simp only [Option.bind_some, hx, dite_false, Option.some.injEq]
        constructor
        · intro h; cases h
        · intro h; exact absurd ⟨p, h.symm⟩ hx

theorem World.Run.notMem_fatal {σ : Policy P} (h : W.Run σ s vs) (hs : s ∉ W.fatal) :
    ∀ v ∈ vs, v ∉ W.fatal := by
  induction h with
  | start => intro v hv; rw [List.mem_singleton.mp hv]; exact hs
  | move _ _ _ h₄ ih =>
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact h₄
      · exact ih v hv

/-- Two labelled worlds in which the walker sees the same labels. -/
theorem World.Run.relabel (hs : s ∉ W.fatal) (hF : W₁.fatal = W.fatal)
    (hf : ∀ p ∉ W.fatal, f₁ p = f p)
    (hrow : ∀ p ∉ W.fatal, (W₁.row p).map f₁ = (W.row p).map f)
    (h : W.Run (pull f σ) s vs) : W₁.Run (pull f₁ σ) s vs := by
  induction h with
  | start => exact .start
  | @move v vs w h₁ h₂ h₃ h₄ ih =>
      have hv := h₁.notMem_fatal hs
      have hview : (W₁.view (v :: vs)).map (fun e => (f₁ e.1, e.2.map f₁)) =
          (W.view (v :: vs)).map (fun e => (f e.1, e.2.map f)) := by
        simp only [World.view, List.map_map]
        refine List.map_congr_left fun u hu => ?_
        simp only [Function.comp_apply]
        rw [hf u (hv u hu), hrow u (hv u hu)]
      refine .move ih ?_ ?_ (hF ▸ h₄)
      · rw [pull_eq_some, hview, hf w h₄]
        exact pull_eq_some.mp h₂
      · have : f w ∈ (W₁.row v).map f₁ := by
          rw [hrow v (hv v (by simp))]; exact Finset.mem_map_of_mem _ h₃
        obtain ⟨u, hu, hu'⟩ := Finset.mem_map.mp this
        rw [← hf w h₄] at hu'
        exact f₁.injective hu' ▸ hu

end Pull

/-! ### The first visit to one of several vertices -/

section First

variable {P ι : Type*} {W W₁ W₂ : World P} {τ : Policy P} {s : P} {e : ι → P} {J : Finset ι}
  {v v' : ι}

/-- The walker gets to the vertex `e v`, and it has not been at any of the vertices `e i` with
`i ∈ J` before. -/
def First (W : World P) (τ : Policy P) (s : P) (e : ι → P) (J : Finset ι) (v : ι) : Prop :=
  ∃ us, W.Run τ s (e v :: us) ∧ ∀ i ∈ J, e i ∉ us

theorem First.unique (he : Function.Injective e) (hv : v ∈ J) (hv' : v' ∈ J)
    (h : First W τ s e J v) (h' : First W τ s e J v') : v = v' := by
  obtain ⟨us, hr, hus⟩ := h
  obtain ⟨us', hr', hus'⟩ := h'
  rcases hr.comparable hr' with h | h
  · rcases List.suffix_cons_iff.mp h with h | h
    · exact he (List.cons.inj h).1
    · exact absurd (h.subset (by simp)) (hus' v hv)
  · rcases List.suffix_cons_iff.mp h with h | h
    · exact he (List.cons.inj h).1.symm
    · exact absurd (h.subset (by simp)) (hus v' hv')

theorem World.Run.exists_first {vs : List P} (h : W.Run τ s vs) (hx : ∃ i ∈ J, e i ∈ vs) :
    ∃ v ∈ J, First W τ s e J v := by
  induction h with
  | start =>
      obtain ⟨i, hi, h⟩ := hx
      rw [List.mem_singleton] at h
      exact ⟨i, hi, [], h ▸ .start, by simp⟩
  | @move v vs w h₁ h₂ h₃ h₄ ih =>
      by_cases hc : ∃ i ∈ J, e i ∈ v :: vs
      · exact ih hc
      · push Not at hc
        obtain ⟨i, hi, h⟩ := hx
        rcases List.mem_cons.mp h with h | h
        · exact ⟨i, hi, v :: vs, h ▸ .move h₁ h₂ h₃ h₄, hc⟩
        · exact absurd h (hc i hi)

theorem First.visits (h : First W τ s e J v) : W.Visits τ s (e v) := by
  obtain ⟨us, h, -⟩ := h; exact ⟨us, h⟩

end First

/-! ### Merging the fatal vertices of a block -/

variable {D L : ℕ} {β : Fin D → Bool} {ℓ : Fin D → Bool → Fin L} {ρ : Fin D → Fin D}
  {J : Finset (Fin D)} {v v₀ : Fin D}

/-- The wrong corridors of the block `J` lead to the tip of the one at `v`. -/
def merge (ρ : Fin D → Fin D) (J : Finset (Fin D)) (v : Fin D) : Fin D → Fin D :=
  fun i => if i ∈ J then v else ρ i

/-- The tip of the wrong corridor at the fork `v`. -/
def tip (β : Fin D → Bool) (ℓ : Fin D → Bool → Fin L) (v : Fin D) : Pos D L :=
  .cor v (!β v) (ℓ v (!β v)).succ

theorem tip_fatal : IsFatal β ℓ (tip β ℓ v) := by simp [tip, IsFatal]

theorem preTip_injective : Function.Injective (preTip β ℓ) := by
  intro i j h
  simp only [preTip, Pos.cor.injEq] at h
  exact h.1

/-- The two graphs differ only in the last rows of the corridors of the block. -/
theorem row_merge (hJ : ∀ i ∈ J, ρ i = i) {p : Pos D L}
    (hp : ¬ IsFatal β ℓ p) (hpJ : ∀ i ∈ J, i ≠ v → p ≠ preTip β ℓ i) :
    (corridors β ℓ (merge ρ J v)).row p = (corridors β ℓ ρ).row p := by
  ext q
  rw [mem_row, mem_row]
  cases p with
  | src => cases q <;> simp [Arc]
  | cor i a h =>
    cases q with
    | src => simp [Arc]
    | cor j b k =>
      have e₁ : a = (!β i) ∧ (h : ℕ) = ℓ i a → merge ρ J v i = ρ i := by
        rintro ⟨rfl, hh⟩
        by_cases c : i ∈ J
        · have : i = v := by
            by_contra c'
            exact hpJ i c c' (by simp [preTip, Fin.ext_iff, hh])
          rw [merge, ite_eq_left c, hJ i c, this]
        · simp only [merge, c, ite_false]
      have e₂ : ¬(a = (!β i) ∧ (h : ℕ) = ℓ i a + 1) := hp
      simp only [Arc]
      refine or_congr (or_congr Iff.rfl (or_congr ?_ Iff.rfl))
        (or_congr Iff.rfl (or_congr ?_ Iff.rfl))
      · constructor
        · rintro ⟨h₁, h₂, h₃⟩; exact ⟨h₁, h₂, e₁ ⟨h₁, h₂⟩ ▸ h₃⟩
        · rintro ⟨h₁, h₂, h₃⟩; exact ⟨h₁, h₂, (e₁ ⟨h₁, h₂⟩).symm ▸ h₃⟩
      · constructor
        · rintro ⟨-, -, -, h₁, h₂⟩; exact absurd ⟨h₁, h₂⟩ e₂
        · rintro ⟨-, -, -, h₁, h₂⟩; exact absurd ⟨h₁, h₂⟩ e₂

/-- The transposition of two fatal tips turns the graph in which the block leads to the tip
at `v₀` into the graph in which it leads to the tip at `v`. -/
theorem mem_row_swap (hJ' : ∀ i ∉ J, ρ i ∉ J) (hv : v ∈ J) (hv₀ : v₀ ∈ J) {p q : Pos D L}
    (hp : ¬ IsFatal β ℓ p) :
    Equiv.swap (tip β ℓ v₀) (tip β ℓ v) q ∈ (corridors β ℓ (merge ρ J v₀)).row p ↔
      q ∈ (corridors β ℓ (merge ρ J v)).row p := by
  -- a fatal tip occurs in the row of `p` only if a wrong corridor ends there
  have key : ∀ w ∈ J, ∀ u ∈ J, tip β ℓ w ∈ (corridors β ℓ (merge ρ J u)).row p ↔
      w = u ∧ ∃ i ∈ J, p = preTip β ℓ i := by
    intro w hw u hu
    rw [mem_row]
    cases p with
    | src => simp [Arc, tip, preTip]
    | cor i a h =>
        have hp' : ¬(a = (!β i) ∧ (h : ℕ) = ℓ i a + 1) := hp
        have hm : merge ρ J u i = w ↔ i ∈ J ∧ w = u := by
          by_cases c : i ∈ J
          · simp [merge, c, eq_comm]
          · simp only [merge, c, ite_false, false_and, iff_false]
            rintro rfl; exact hJ' i c hw
        simp only [Arc, tip, preTip, Pos.cor.injEq, Fin.ext_iff (a := h), Fin.val_castSucc,
          Fin.val_succ]
        constructor
        · rintro ((⟨rfl, rfl, h₁, h₂⟩ | ⟨rfl, h₁, h₂, -⟩ | ⟨-, -, -, h₁⟩) |
            (⟨rfl, rfl, h₁, h₂⟩ | ⟨-, h₁, -⟩ | ⟨h₁, -⟩))
          · exfalso; rcases h₂ with h₂ | ⟨h₂, -⟩
            · omega
            · simp at h₂
          · exact ⟨(hm.mp h₂.symm).2, i, (hm.mp h₂.symm).1, rfl, rfl, h₁⟩
          · omega
          · exfalso; rcases h₂ with h₂ | ⟨h₂, -⟩
            · omega
            · simp at h₂
          · omega
          · simp at h₁
        · rintro ⟨rfl, i', hi', rfl, rfl, h₁⟩
          exact .inl (.inr (.inl ⟨rfl, h₁, (hm.mpr ⟨hi', rfl⟩).symm, by simp, by simp⟩))
  by_cases h₁ : q = tip β ℓ v₀
  · subst h₁
    rw [Equiv.swap_apply_left, key v hv v₀ hv₀, key v₀ hv₀ v hv, eq_comm]
  by_cases h₂ : q = tip β ℓ v
  · subst h₂
    rw [Equiv.swap_apply_right, key v₀ hv₀ v₀ hv₀, key v hv v hv]
    simp
  rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  -- all other labels are in both rows or in neither
  rw [mem_row, mem_row]
  cases p with
  | src => cases q <;> simp [Arc]
  | cor i a h =>
    cases q with
    | src => simp [Arc]
    | cor j b k =>
      have e₂ : ¬(a = (!β i) ∧ (h : ℕ) = ℓ i a + 1) := hp
      have e₃ : ∀ w, j = w → b = (!β j) → (k : ℕ) = ℓ j b + 1 →
          Pos.cor j b k = tip β ℓ w := by
        rintro w rfl rfl hk; simp [tip, Fin.ext_iff, hk]
      simp only [Arc]
      refine or_congr (or_congr Iff.rfl (or_congr ?_ Iff.rfl))
        (or_congr Iff.rfl (or_congr ?_ Iff.rfl))
      · by_cases c : i ∈ J
        · simp only [merge, c, ite_true]
          constructor
          · rintro ⟨-, -, h₃, h₄, h₅⟩; exact absurd (e₃ _ h₃ h₄ h₅) h₁
          · rintro ⟨-, -, h₃, h₄, h₅⟩; exact absurd (e₃ _ h₃ h₄ h₅) h₂
        · simp only [merge, c, ite_false]
      · constructor
        · rintro ⟨-, -, -, h₁, h₂⟩; exact absurd ⟨h₁, h₂⟩ e₂
        · rintro ⟨-, -, -, h₁, h₂⟩; exact absurd ⟨h₁, h₂⟩ e₂

/-- The walks on the two graphs agree until the walker reads the last row of a corridor of the
block other than the one at `v`. -/
theorem run_merge (hJ : ∀ i ∈ J, ρ i = i) {τ : Policy (Pos D L)} {vs : List (Pos D L)}
    (hA : ∀ p ∈ vs.tail, ∀ i ∈ J, i ≠ v → p ≠ preTip β ℓ i) :
    (corridors β ℓ (merge ρ J v)).Run τ .src vs ↔ (corridors β ℓ ρ).Run τ .src vs := by
  have hsrc : ∀ ρ : Fin D → Fin D, (Pos.src : Pos D L) ∉ (corridors β ℓ ρ).fatal := fun _ h => h
  constructor
  · intro h
    refine h.congr (A := {p | ¬ IsFatal β ℓ p ∧ ∀ i ∈ J, i ≠ v → p ≠ preTip β ℓ i})
      (fun p hp => row_merge hJ hp.1 hp.2) (fun _ _ _ _ h => h) fun p hp => ⟨?_, hA p hp⟩
    exact h.notMem_fatal (hsrc _) p (List.mem_of_mem_tail hp)
  · intro h
    refine h.congr (A := {p | ¬ IsFatal β ℓ p ∧ ∀ i ∈ J, i ≠ v → p ≠ preTip β ℓ i})
      (fun p hp => (row_merge hJ hp.1 hp.2).symm) (fun _ _ _ _ h => h)
      fun p hp => ⟨?_, hA p hp⟩
    exact h.notMem_fatal (hsrc _) p (List.mem_of_mem_tail hp)

theorem first_merge (hJ : ∀ i ∈ J, ρ i = i) {τ : Policy (Pos D L)} {w : Fin D} :
    First (corridors β ℓ (merge ρ J v)) τ .src (preTip β ℓ) J w ↔
      First (corridors β ℓ ρ) τ .src (preTip β ℓ) J w := by
  have : ∀ us : List (Pos D L), (∀ i ∈ J, preTip β ℓ i ∉ us) →
      ∀ p ∈ (preTip β ℓ w :: us).tail, ∀ i ∈ J, i ≠ v → p ≠ preTip β ℓ i := by
    rintro us hus p hp i hi - rfl; exact hus i hi hp
  constructor
  · rintro ⟨us, h, hus⟩; exact ⟨us, (run_merge hJ (this us hus)).mp h, hus⟩
  · rintro ⟨us, h, hus⟩; exact ⟨us, (run_merge hJ (this us hus)).mpr h, hus⟩

/-! ### Labellings -/

/-- The labellings of the positions that give the label `s₀` to the source and do not use the
label `t₀`. -/
def Labelling (D L : ℕ) {X : Type*} (s₀ t₀ : X) :=
  {f : Pos D L ↪ X // f .src = s₀ ∧ ∀ p, f p ≠ t₀}

variable {X : Type*} {s₀ t₀ : X}

noncomputable instance [Fintype X] : Fintype (Labelling D L s₀ t₀) := by
  unfold Labelling; infer_instance

/-- We exchange the labels of the fatal tips at `v₀` and `v`. -/
def Labelling.swap (f : Labelling D L s₀ t₀) (β : Fin D → Bool) (ℓ : Fin D → Bool → Fin L)
    (v₀ v : Fin D) : Labelling D L s₀ t₀ :=
  ⟨(Equiv.swap (tip β ℓ v₀) (tip β ℓ v)).toEmbedding.trans f.1, by
    simp [Equiv.swap_apply_of_ne_of_ne (a := tip β ℓ v₀) (b := tip β ℓ v) (x := .src)
      (by simp [tip]) (by simp [tip]), f.2.1], fun p => f.2.2 _⟩

theorem Labelling.swap_apply (f : Labelling D L s₀ t₀) (p : Pos D L) :
    (f.swap β ℓ v₀ v).1 p = f.1 (Equiv.swap (tip β ℓ v₀) (tip β ℓ v) p) := rfl

theorem Labelling.swap_swap (f : Labelling D L s₀ t₀) :
    (f.swap β ℓ v₀ v).swap β ℓ v₀ v = f := by
  apply Subtype.ext
  ext p
  simp [Labelling.swap_apply]

/-- After the exchange of the labels the walker sees the same labels in the graph in which the
block leads to the tip at `v` as before in the graph in which it leads to the tip at `v₀`. -/
theorem run_swap (hJ' : ∀ i ∉ J, ρ i ∉ J) (hv : v ∈ J) (hv₀ : v₀ ∈ J) (σ : Policy X)
    (f : Labelling D L s₀ t₀) {vs : List (Pos D L)}
    (h : (corridors β ℓ (merge ρ J v₀)).Run (pull f.1 σ) .src vs) :
    (corridors β ℓ (merge ρ J v)).Run (pull (f.swap β ℓ v₀ v).1 σ) .src vs := by
  have hne : ∀ {p : Pos D L}, ¬ IsFatal β ℓ p →
      Equiv.swap (tip β ℓ v₀) (tip β ℓ v) p = p := fun hp =>
    Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact hp tip_fatal)
      (by rintro rfl; exact hp tip_fatal)
  refine World.Run.relabel (W := corridors β ℓ (merge ρ J v₀))
    (W₁ := corridors β ℓ (merge ρ J v)) (fun h => h) rfl (fun p hp => ?_) (fun p hp => ?_) h
  · rw [Labelling.swap_apply, hne hp]
  · ext x
    simp only [Finset.mem_map, Labelling.swap_apply]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, (mem_row_swap hJ' hv hv₀ hp).mpr hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨Equiv.swap (tip β ℓ v₀) (tip β ℓ v) q, ?_, by simp⟩
      rw [← mem_row_swap hJ' hv hv₀ hp]
      simpa using hq

/-- **Merging a block.** The wrong corridors of a block are led to a common fatal vertex. There is
an injective map `Φ` between the labellings, so that every walk on the new graph with the labelling
`f` is a walk on the old graph with the labelling `Φ f`, unless there is a repeat on the old
graph. -/
theorem exists_merge_map (hJ : ∀ i ∈ J, ρ i = i) (hJ' : ∀ i ∉ J, ρ i ∉ J) (hv₀ : v₀ ∈ J)
    (σ : Policy X) :
    ∃ Φ : Labelling D L s₀ t₀ → Labelling D L s₀ t₀, Function.Injective Φ ∧ ∀ f vs,
      (corridors β ℓ (merge ρ J v₀)).Run (pull f.1 σ) .src vs →
        (corridors β ℓ ρ).Run (pull (Φ f).1 σ) .src vs ∨
        ∃ i ∈ J, ∃ i' ∈ J, i ≠ i' ∧ Repeats β ℓ ρ (pull (Φ f).1 σ) i i' := by
  -- the first corridor of the block whose last row is read
  let F (ρ' : Fin D → Fin D) (f : Labelling D L s₀ t₀) (v : Fin D) : Prop :=
    First (corridors β ℓ ρ') (pull f.1 σ) .src (preTip β ℓ) J v
  have huniq : ∀ {ρ' f v v'}, v ∈ J → v' ∈ J → F ρ' f v → F ρ' f v' → v = v' :=
    fun hv hv' h h' => h.unique preTip_injective hv hv' h'
  have hswap : ∀ {f v}, v ∈ J → F (merge ρ J v₀) f v → F ρ (f.swap β ℓ v₀ v) v := by
    rintro f v hv ⟨us, h, hus⟩
    exact (first_merge (v := v) hJ).mp ⟨us, run_swap hJ' hv hv₀ σ f h, hus⟩
  -- the two maps between the labellings
  let Φ : Labelling D L s₀ t₀ → Labelling D L s₀ t₀ := fun f =>
    if h : ∃ v ∈ J, F (merge ρ J v₀) f v then f.swap β ℓ v₀ h.choose else f
  let Ψ : Labelling D L s₀ t₀ → Labelling D L s₀ t₀ := fun f =>
    if h : ∃ v ∈ J, F ρ f v then f.swap β ℓ v₀ h.choose else f
  have hΨ : ∀ f, Ψ (Φ f) = f := by
    intro f
    by_cases h : ∃ v ∈ J, F (merge ρ J v₀) f v
    · have hΦ : Φ f = f.swap β ℓ v₀ h.choose := dite_eq_left h
      have hF := hswap h.choose_spec.1 h.choose_spec.2
      rw [hΦ]
      have h' : ∃ v ∈ J, F ρ (f.swap β ℓ v₀ h.choose) v := ⟨_, h.choose_spec.1, hF⟩
      have : Ψ (f.swap β ℓ v₀ h.choose) = (f.swap β ℓ v₀ h.choose).swap β ℓ v₀ h'.choose :=
        dite_eq_left h'
      rw [this, huniq h'.choose_spec.1 h.choose_spec.1 h'.choose_spec.2 hF, Labelling.swap_swap]
    · have hΦ : Φ f = f := dite_eq_right h
      rw [hΦ]
      refine dite_eq_right ?_
      rintro ⟨v, hv, hF⟩
      exact h ⟨v, hv, (first_merge (v := v₀) hJ).mpr hF⟩
  refine ⟨Φ, Function.LeftInverse.injective hΨ, fun f vs hr => ?_⟩
  by_cases h : ∃ v ∈ J, F (merge ρ J v₀) f v
  · obtain ⟨hv, hF⟩ := h.choose_spec
    have hΦ : Φ f = f.swap β ℓ v₀ h.choose := dite_eq_left h
    rw [hΦ]
    generalize h.choose = v at hv hF
    have hr' := run_swap hJ' hv hv₀ σ f hr
    by_cases hA : ∀ q ∈ vs, ∀ i ∈ J, i ≠ v → q ≠ preTip β ℓ i
    · exact .inl ((run_merge hJ fun q hq => hA q (List.mem_of_mem_tail hq)).mp hr')
    · right
      have hs : ∀ i ∈ J, i ≠ v → (Pos.src : Pos D L) ≠ preTip β ℓ i := fun i _ _ => by simp [preTip]
      obtain ⟨w, u, us, hsuf, hw, hus⟩ := hr'.exit
        (A := {q | ∀ i ∈ J, i ≠ v → q ≠ preTip β ℓ i}) hs (by
          push Not at hA
          obtain ⟨q, hq, i, hi, hiv, h⟩ := hA
          exact ⟨q, hq, fun hc => hc i hi hiv h⟩)
      simp only [Set.mem_ofPred_eq] at hw hus
      push Not at hw
      obtain ⟨i, hi, hiv, rfl⟩ := hw
      refine ⟨v, hv, i, hi, hiv.symm, (hswap hv hF).visits, u :: us, ?_⟩
      exact (run_merge (v := v) (vs := _ :: u :: us) hJ fun q hq => hus q hq).mp
        (hr'.of_suffix hsuf (by simp))
  · have hΦ : Φ f = f := dite_eq_right h
    rw [hΦ]
    refine .inl ((run_merge (v := v₀) hJ ?_).mp hr)
    rintro q hq i hi - rfl
    exact h (hr.exists_first ⟨i, hi, List.mem_of_mem_tail hq⟩)

/-- For every strategy, the number of labellings with which it passes all forks does not increase
by more than the number of labellings with a repeat, if the wrong corridors of a block are led to
a common fatal vertex. -/
theorem card_passes_merge [Fintype X] (hJ : ∀ i ∈ J, ρ i = i) (hJ' : ∀ i ∉ J, ρ i ∉ J)
    (hv₀ : v₀ ∈ J) (σ : Policy X) :
    (Finset.univ.filter fun f : Labelling D L s₀ t₀ =>
        Passes β ℓ (merge ρ J v₀) (pull f.1 σ)).card ≤
      (Finset.univ.filter fun f : Labelling D L s₀ t₀ => Passes β ℓ ρ (pull f.1 σ) ∨
        ∃ i ∈ J, ∃ i' ∈ J, i ≠ i' ∧ Repeats β ℓ ρ (pull f.1 σ) i i').card := by
  obtain ⟨Φ, hΦ, h⟩ := exists_merge_map (β := β) (ℓ := ℓ) (s₀ := s₀) (t₀ := t₀) hJ hJ' hv₀ σ
  refine Finset.card_le_card_of_injOn Φ (fun f hf => ?_) hΦ.injOn
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
  obtain ⟨p, hp, vs, hr⟩ := hf
  exact (h f _ hr).imp (fun hr => ⟨p, hp, vs, hr⟩) id

/-! ### Repeats that count as a success -/

/-- The route has got to the end of the last correct corridor, or it contains the last rows of two
wrong corridors. -/
def Good (β : Fin D → Bool) (ℓ : Fin D → Bool → Fin L) (vs : List (Pos D L)) : Prop :=
  (∃ p ∈ vs, IsEnd β ℓ p) ∨ ∃ i i', i ≠ i' ∧ preTip β ℓ i ∈ vs ∧ preTip β ℓ i' ∈ vs

/-- The walker passes all forks, or it reads the last rows of two wrong corridors. -/
def Succeeds (β : Fin D → Bool) (ℓ : Fin D → Bool → Fin L) (ρ : Fin D → Fin D)
    (τ : Policy (Pos D L)) : Prop :=
  ∃ vs, (corridors β ℓ ρ).Run τ .src vs ∧ Good β ℓ vs

theorem Passes.succeeds {τ : Policy (Pos D L)} (h : Passes β ℓ ρ τ) : Succeeds β ℓ ρ τ := by
  obtain ⟨p, hp, vs, hr⟩ := h
  exact ⟨_, hr, .inl ⟨p, by simp, hp⟩⟩

theorem Repeats.succeeds {τ : Policy (Pos D L)} {i i' : Fin D} (hne : i ≠ i')
    (h : Repeats β ℓ ρ τ i i') : Succeeds β ℓ ρ τ := by
  obtain ⟨⟨vs, hr⟩, ⟨vs', hr'⟩⟩ := h
  rcases hr.comparable hr' with h | h
  · exact ⟨_, hr', .inr ⟨i, i', hne, h.subset (by simp), by simp⟩⟩
  · exact ⟨_, hr, .inr ⟨i, i', hne, by simp, h.subset (by simp)⟩⟩

/-- If a repeat counts as a success, then the number of successful labellings does not increase if
the wrong corridors of a block are led to a common fatal vertex. -/
theorem card_succeeds_merge [Fintype X] (hJ : ∀ i ∈ J, ρ i = i) (hJ' : ∀ i ∉ J, ρ i ∉ J)
    (hv₀ : v₀ ∈ J) (σ : Policy X) :
    (Finset.univ.filter fun f : Labelling D L s₀ t₀ =>
        Succeeds β ℓ (merge ρ J v₀) (pull f.1 σ)).card ≤
      (Finset.univ.filter fun f : Labelling D L s₀ t₀ => Succeeds β ℓ ρ (pull f.1 σ)).card := by
  obtain ⟨Φ, hΦ, h⟩ := exists_merge_map (β := β) (ℓ := ℓ) (s₀ := s₀) (t₀ := t₀) hJ hJ' hv₀ σ
  refine Finset.card_le_card_of_injOn Φ (fun f hf => ?_) hΦ.injOn
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
  obtain ⟨vs, hr, hg⟩ := hf
  rcases h f _ hr with hr | ⟨i, -, i', -, hne, hr⟩
  · exact ⟨vs, hr, hg⟩
  · exact hr.succeeds hne

end FatalVertices
