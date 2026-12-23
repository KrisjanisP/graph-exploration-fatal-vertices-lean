import FatalVertices.Merge

/-!
# Routes on corridors with separate fatal vertices

A *shape* `ω` consists of the bits and the lengths of the wrong corridors, and all correct
corridors have the maximum length `L + 1`. We describe the routes of a walker on the graph in
which every wrong corridor has its own fatal vertex (`Route`), and we show that a deterministic
strategy has the same history for all shapes, as long as the walker is alive
(`Shape.comparable`).
-/

open scoped Classical

namespace FatalVertices

variable {D L : ℕ}

/-- The bit `(ω i).1` tells which corridor is correct at the fork `i`, and `(ω i).2` is the index
of the last inner vertex of the wrong corridor. -/
abbrev Shape (D L : ℕ) := Fin D → Bool × Fin L

namespace Shape

variable (ω ω' : Shape D L)

/-- The bits. -/
def bit (i : Fin D) : Bool := (ω i).1

/-- The lengths. -/
def len (i : Fin D) (a : Bool) : Fin L :=
  if a = (ω i).1 then ⟨L - 1, by have := (ω i).2.isLt; omega⟩ else (ω i).2

/-- The corridors with separate fatal vertices. -/
noncomputable def world : World (Pos D L) := corridors ω.bit ω.len id

/-- The tip of the correct corridor at the fork `i`. -/
def goal (i : Fin D) : Pos D L := .cor i (ω i).1 (Fin.last L)

/-- The last inner vertex of the wrong corridor at the fork `i`. -/
def pre (i : Fin D) : Pos D L := .cor i (!(ω i).1) (ω i).2.castSucc

/-- The fatal vertex of the wrong corridor at the fork `i`. -/
def trap (i : Fin D) : Pos D L := .cor i (!(ω i).1) (ω i).2.succ

/-- The position does not lie at or behind a fatal vertex. -/
def Ok : Pos D L → Prop
  | .src => True
  | .cor i a h => a = (ω i).1 ∨ (h : ℕ) ≤ (ω i).2

variable {ω ω'}

theorem len_correct (i : Fin D) : (ω.len i (ω i).1 : ℕ) = L - 1 := by simp [len]

theorem len_wrong (i : Fin D) : ω.len i (!(ω i).1) = (ω i).2 := by simp [len]

theorem preTip_eq (i : Fin D) : preTip ω.bit ω.len i = ω.pre i := by
  simp only [preTip, pre, bit, len_wrong]

theorem isFatal_iff {p : Pos D L} : IsFatal ω.bit ω.len p ↔ ∃ i, p = ω.trap i := by
  cases p with
  | src => simp [IsFatal, trap]
  | cor i a h =>
      simp only [IsFatal, trap, bit, Pos.cor.injEq]
      constructor
      · rintro ⟨rfl, h₁⟩
        exact ⟨i, rfl, rfl, Fin.ext (by rw [h₁, len_wrong, Fin.val_succ])⟩
      · rintro ⟨j, rfl, rfl, rfl⟩
        exact ⟨rfl, by rw [len_wrong, Fin.val_succ]⟩

theorem isEnd_iff {p : Pos D L} :
    IsEnd ω.bit ω.len p ↔ ∃ i : Fin D, (i : ℕ) + 1 = D ∧ p = ω.goal i := by
  cases p with
  | src => simp [IsEnd, goal]
  | cor i a h =>
      have hL := (ω i).2.isLt
      simp only [IsEnd, goal, bit, Pos.cor.injEq]
      constructor
      · rintro ⟨h₀, rfl, h₁⟩
        rw [len_correct] at h₁
        exact ⟨i, h₀, rfl, rfl, Fin.ext (by rw [Fin.val_last]; omega)⟩
      · rintro ⟨j, h₀, rfl, rfl, rfl⟩
        exact ⟨h₀, rfl, by rw [len_correct, Fin.val_last]; omega⟩

/-! ### The edges -/

/-- The edges that lead away from the source do not depend on the shape. -/
theorem arc_out {i : Fin D} {a : Bool} {h : Fin (L + 1)} (hok : ω.Ok (.cor i a h)) {j : Fin D}
    {b : Bool} {k : Fin (L + 1)} : Arc ω.bit ω.len id (.cor i a h) (.cor j b k) ↔
      (j = i ∧ b = a ∧ (k : ℕ) = h + 1) ∨ ((h : ℕ) = L ∧ (j : ℕ) = i + 1 ∧ (k : ℕ) = 0) := by
  have hL := (ω i).2.isLt
  have hk := k.isLt
  simp only [Ok] at hok
  simp only [Arc, id, bit]
  by_cases ha : a = (ω i).1
  · subst ha
    rw [len_correct]
    constructor
    · rintro (⟨rfl, rfl, h₁, -⟩ | ⟨h₁, -⟩ | ⟨-, h₁, h₂, h₃⟩)
      · exact .inl ⟨rfl, rfl, h₁⟩
      · simp at h₁
      · exact .inr ⟨by omega, h₂, h₃⟩
    · rintro (⟨rfl, rfl, h₁⟩ | ⟨h₁, h₂, h₃⟩)
      · exact .inl ⟨rfl, rfl, h₁, by simp only [true_and]; omega⟩
      · exact .inr (.inr ⟨rfl, by omega, h₂, h₃⟩)
  · have ha' : a = !(ω i).1 := by cases a <;> cases h' : (ω i).1 <;> simp_all
    subst ha'
    have hh : (h : ℕ) ≤ (ω i).2 := hok.resolve_left ha
    rw [len_wrong]
    constructor
    · rintro (⟨rfl, rfl, h₁, -⟩ | ⟨-, h₁, rfl, rfl, h₂⟩ | ⟨h₁, -⟩)
      · exact .inl ⟨rfl, rfl, h₁⟩
      · rw [len_wrong] at h₂; exact .inl ⟨rfl, rfl, by omega⟩
      · exact absurd h₁ ha
    · rintro (⟨rfl, rfl, h₁⟩ | ⟨h₁, -⟩)
      · by_cases hc : (h : ℕ) < (ω j).2
        · exact .inl ⟨rfl, rfl, h₁, .inl hc⟩
        · exact .inr (.inl ⟨rfl, by omega, rfl, rfl, by rw [len_wrong]; omega⟩)
      · omega

/-- The edges that lead back to the source depend only on the previous bit. -/
theorem arc_in {i : Fin D} {a : Bool} {h : Fin (L + 1)} (hok : ω.Ok (.cor i a h)) {j : Fin D}
    {b : Bool} {k : Fin (L + 1)} : Arc ω.bit ω.len id (.cor j b k) (.cor i a h) ↔
      (i = j ∧ a = b ∧ (h : ℕ) = k + 1) ∨
      (b = (ω j).1 ∧ (k : ℕ) = L ∧ (i : ℕ) = j + 1 ∧ (h : ℕ) = 0) := by
  have hL := (ω i).2.isLt
  have hh' := h.isLt
  simp only [Ok] at hok
  simp only [Arc, id, bit]
  constructor
  · rintro (⟨rfl, rfl, h₁, -⟩ | ⟨-, -, rfl, rfl, h₂⟩ | ⟨rfl, h₁, h₂, h₃⟩)
    · exact .inl ⟨rfl, rfl, h₁⟩
    · rw [len_wrong] at h₂
      rcases hok with hok | hok
      · simp at hok
      · omega
    · rw [len_correct] at h₁
      exact .inr ⟨rfl, by omega, h₂, h₃⟩
  · rintro (⟨rfl, rfl, h₁⟩ | ⟨rfl, h₁, h₂, h₃⟩)
    · refine .inl ⟨rfl, rfl, h₁, ?_⟩
      by_cases ha : a = (ω i).1
      · subst ha; rw [len_correct]; simp only [true_and]; omega
      · have ha' : a = !(ω i).1 := by cases a <;> cases h' : (ω i).1 <;> simp_all
        have := hok.resolve_left ha
        subst ha'
        rw [len_wrong]; left; omega
    · exact .inr (.inr ⟨rfl, by rw [len_correct]; omega, h₂, h₃⟩)

/-! ### Routes -/

/-- The properties of the set of the vertices on a route. -/
structure Route (ω : Shape D L) (H : List (Pos D L)) : Prop where
  src : Pos.src ∈ H
  ok : ∀ p ∈ H, ω.Ok p
  seg : ∀ {i a h}, Pos.cor i a h ∈ H → ∀ h' ≤ h, Pos.cor i a h' ∈ H
  prev : ∀ {i a h}, Pos.cor i a h ∈ H → ∀ j < i, ω.goal j ∈ H

/-- A new vertex on a route is the first vertex of a corridor or the next one in a corridor. -/
theorem Route.step {τ : Policy (Pos D L)} {q p : Pos D L} {vs : List (Pos D L)}
    (hr : ω.world.Run τ .src (q :: p :: vs)) (h : ω.Route (p :: vs)) :
    q ∈ p :: vs ∨
    (∃ i a, q = .cor i a 0 ∧ ∀ j < i, ω.goal j ∈ p :: vs) ∨
    ∃ (i : Fin D) (a : Bool) (k k' : Fin (L + 1)),
      q = .cor i a k' ∧ (k' : ℕ) = k + 1 ∧ .cor i a k ∈ p :: vs ∧ ω.Ok q := by
  obtain ⟨-, -, hq, hf⟩ := hr.inv
  have hp : p ∈ p :: vs := by simp
  change q ∈ (corridors ω.bit ω.len id).row p at hq
  rw [mem_row] at hq
  change ¬ IsFatal ω.bit ω.len q at hf
  cases q with
  | src => exact .inl h.src
  | cor j b k =>
    cases p with
    | src =>
        rcases hq with ⟨h₁, h₂⟩ | hq
        · refine .inr (.inl ⟨j, b,
            by rw [Fin.ext_iff.mpr (show (k : ℕ) = (0 : Fin (L + 1)) from h₂)], fun i hi => ?_⟩)
          have := Fin.lt_def.mp hi; omega
        · exact hq.elim
    | cor i a l =>
        have hok := h.ok _ hp
        rcases hq with hq | hq
        · rcases (arc_out hok).mp hq with ⟨rfl, rfl, h₁⟩ | ⟨h₁, h₂, h₃⟩
          · refine .inr (.inr ⟨j, b, l, k, rfl, h₁, hp, ?_⟩)
            rcases hok with hok | hok
            · exact .inl hok
            · by_cases hb : b = (ω j).1
              · exact .inl hb
              · right
                by_contra hc
                have hb' : b = !(ω j).1 := by cases b <;> cases h' : (ω j).1 <;> simp_all
                exact hf (isFatal_iff.mpr ⟨j, by
                  subst hb'; simp only [trap, Pos.cor.injEq, true_and]
                  exact Fin.ext (by rw [Fin.val_succ]; omega)⟩)
          · have ha : a = (ω i).1 := by
              rcases hok with hok | hok
              · exact hok
              · have := (ω i).2.isLt; omega
            refine .inr (.inl ⟨j, b,
              by rw [Fin.ext_iff.mpr (show (k : ℕ) = (0 : Fin (L + 1)) from h₃)], fun i' hi' => ?_⟩)
            rcases (show i' ≤ i from Fin.le_def.mpr (by have := Fin.lt_def.mp hi'; omega)).eq_or_lt
              with rfl | hlt
            · rw [goal, ← ha, ← Fin.ext_iff.mpr (show (l : ℕ) = Fin.last L from h₁)]; exact hp
            · exact h.prev hp i' hlt
        · rcases (arc_in hok).mp hq with ⟨rfl, rfl, h₁⟩ | ⟨rfl, h₁, h₂, -⟩
          · exact .inl (h.seg hp k (Fin.le_def.mpr (by omega)))
          · left
            have := h.prev hp j (Fin.lt_def.mpr (by omega))
            rwa [goal, ← Fin.ext_iff.mpr (show (k : ℕ) = Fin.last L from h₁)] at this

theorem Route.start : ω.Route [.src] :=
  ⟨by simp, by simp [Ok], by simp, by simp⟩

theorem route_of_run {τ : Policy (Pos D L)} {H : List (Pos D L)} (hr : ω.world.Run τ .src H) :
    ω.Route H := by
  induction hr with
  | start => exact .start
  | @move p vs q h₁ h₂ h₃ h₄ ih =>
      rcases ih.step (.move h₁ h₂ h₃ h₄) with h | ⟨i, a, rfl, h⟩ | ⟨i, a, k, k', rfl, hk, h, hok⟩
      · have hm : ∀ x, x ∈ q :: p :: vs ↔ x ∈ p :: vs := fun x => by
          rw [List.mem_cons]; exact ⟨fun h' => h'.elim (fun h' => h' ▸ h) id, .inr⟩
        exact ⟨(hm _).mpr ih.src, fun x hx => ih.ok x ((hm _).mp hx),
          fun hx h' hh => (hm _).mpr (ih.seg ((hm _).mp hx) h' hh),
          fun hx j hj => (hm _).mpr (ih.prev ((hm _).mp hx) j hj)⟩
      · refine ⟨List.mem_cons_of_mem _ ih.src, fun x hx => ?_, fun hx h' hh => ?_,
          fun hx j hj => ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact .inr (by simp)
          · exact ih.ok x hx
        · rcases List.mem_cons.mp hx with hx | hx
          · obtain ⟨rfl, rfl, rfl⟩ := Pos.cor.inj hx
            rw [Fin.le_zero_iff.mp hh]; simp
          · exact List.mem_cons_of_mem _ (ih.seg hx h' hh)
        · rcases List.mem_cons.mp hx with hx | hx
          · obtain ⟨rfl, rfl, rfl⟩ := Pos.cor.inj hx
            exact List.mem_cons_of_mem _ (h j hj)
          · exact List.mem_cons_of_mem _ (ih.prev hx j hj)
      · refine ⟨List.mem_cons_of_mem _ ih.src, fun x hx => ?_, fun hx h' hh => ?_,
          fun hx j hj => ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact hok
          · exact ih.ok x hx
        · rcases List.mem_cons.mp hx with hx | hx
          · obtain ⟨rfl, rfl, rfl⟩ := Pos.cor.inj hx
            rcases hh.eq_or_lt with rfl | hlt
            · simp
            · refine List.mem_cons_of_mem _ (ih.seg h h' (Fin.le_def.mpr ?_))
              have := Fin.lt_def.mp hlt; omega
          · exact List.mem_cons_of_mem _ (ih.seg hx h' hh)
        · rcases List.mem_cons.mp hx with hx | hx
          · obtain ⟨rfl, rfl, rfl⟩ := Pos.cor.inj hx
            exact List.mem_cons_of_mem _ (ih.prev h j hj)
          · exact List.mem_cons_of_mem _ (ih.prev hx j hj)

/-- The tip of a corridor on a route belongs to the correct corridor. -/
theorem Route.last {H : List (Pos D L)} (h : ω.Route H) {i : Fin D} {a : Bool}
    (hm : .cor i a (Fin.last L) ∈ H) : a = (ω i).1 := by
  rcases h.ok _ hm with h | h
  · exact h
  · have := (ω i).2.isLt; rw [Fin.val_last] at h; omega

/-! ### The history is unique -/

/-- On a common route the walker sees the same rows. -/
theorem row_eq {H : List (Pos D L)} (h : ω.Route H) (h' : ω'.Route H) {p : Pos D L} (hp : p ∈ H) :
    ω.world.row p = ω'.world.row p := by
  ext q
  change q ∈ (corridors ω.bit ω.len id).row p ↔ q ∈ (corridors ω'.bit ω'.len id).row p
  rw [mem_row, mem_row]
  cases p with
  | src => cases q <;> simp [Arc]
  | cor i a k =>
    cases q with
    | src => simp [Arc]
    | cor j b l =>
      rw [arc_out (h.ok _ hp), arc_out (h'.ok _ hp), arc_in (h.ok _ hp), arc_in (h'.ok _ hp)]
      refine or_congr Iff.rfl (or_congr Iff.rfl (and_congr_left fun ⟨_, h₁, _⟩ => ?_))
      rw [h'.last (h.prev hp j (Fin.lt_def.mpr (by omega)))]

/-- The walks of a deterministic strategy for two shapes are the same as long as the walker is alive
in both cases. -/
theorem comparable {τ : Policy (Pos D L)} {vs us : List (Pos D L)} (h : ω.world.Run τ .src vs)
    (h' : ω'.world.Run τ .src us) : vs <:+ us ∨ us <:+ vs := by
  induction h with
  | start => exact .inl h'.start_suffix
  | @move v vs w h₁ h₂ h₃ h₄ ih =>
      rcases ih with ih | ih
      · obtain ⟨l, rfl⟩ := ih
        rcases List.eq_nil_or_concat l with rfl | ⟨l, x, rfl⟩
        · exact .inr (List.suffix_cons _ _)
        · have hx : x :: v :: vs <:+ l.concat x ++ v :: vs := ⟨l, by simp⟩
          have hi := (h'.of_suffix hx (by simp)).inv
          have := hi.2.1
          rw [← World.view_congr (W₁ := ω.world) fun p hp =>
            row_eq (route_of_run h₁) (route_of_run hi.1) hp, h₂] at this
          cases this
          exact .inl hx
      · exact .inr (ih.trans (List.suffix_cons _ _))

end Shape

end FatalVertices
