import FatalVertices.Corridors

/-!
# The graph of the construction

The positions of `corridors β ℓ ρ` that are really used and a path of `m` additional vertices,
which begins at the end of the last correct corridor, form the graph `layout`. We show that this
graph is connected, that its degrees are at most `3` or the number of the forks in a block, and
that it has at most `|V| - 1 - c + D` edges, where `c` is the number of the fatal vertices.
-/

open scoped Classical

namespace FatalVertices

variable {D L m : ℕ} {β : Fin D → Bool} {ℓ : Fin D → Bool → Fin L} {ρ : Fin D → Fin D}

/-- The positions that occur in the graph. The tip of a wrong corridor occurs only if it is the
common fatal vertex of its block. -/
def Used (β : Fin D → Bool) (ℓ : Fin D → Bool → Fin L) (ρ : Fin D → Fin D) : Pos D L → Prop
  | .src => True
  | .cor i a h => (h : ℕ) ≤ ℓ i a ∨ (h : ℕ) = ℓ i a + 1 ∧ (a = β i ∨ ρ i = i)

/-! ### Arcs between positions -/

section Arcs

variable {p p' q q' q'' : Pos D L}

theorem Arc.used_left (h : Arc β ℓ ρ p q) : Used β ℓ ρ p := by
  cases p with
  | src => trivial
  | cor i a k =>
    cases q with
    | src => exact h.elim
    | cor j b k' =>
      simp only [Arc, Used] at *
      grind

theorem Arc.used_right (hρ : ∀ i, ρ (ρ i) = ρ i) (h : Arc β ℓ ρ p q) : Used β ℓ ρ q := by
  cases q with
  | src => trivial
  | cor j b k' =>
    cases p with
    | src => simp only [Arc, Used] at *; omega
    | cor i a k =>
      simp only [Arc, Used] at *
      have := hρ i
      grind

theorem Arc.not_fatal_left (h : Arc β ℓ ρ p q) : ¬ IsFatal β ℓ p := by
  cases p with
  | src => exact id
  | cor i a k =>
    cases q with
    | src => exact h.elim
    | cor j b k' =>
      simp only [Arc, IsFatal] at *
      cases h1 : β i <;> cases a <;> simp_all <;> omega

/-- A vertex that is not fatal has at most one arc that leads to it. -/
theorem Arc.unique_left (hq : ¬ IsFatal β ℓ q) (h : Arc β ℓ ρ p q) (h' : Arc β ℓ ρ p' q) :
    p = p' := by
  cases q with
  | src => cases p <;> exact h.elim
  | cor j b k =>
    simp only [IsFatal] at hq
    cases p with
    | src =>
      cases p' with
      | src => rfl
      | cor i a k => simp only [Arc] at h h'; omega
    | cor i a k =>
      cases p' with
      | src => simp only [Arc] at h h'; omega
      | cor i' a' k' =>
        simp only [Arc] at h h'
        rcases h with h | h | h <;> rcases h' with h' | h' | h'
        · obtain ⟨rfl, rfl, h, -⟩ := h
          obtain ⟨rfl, rfl, h', -⟩ := h'
          congr 1; ext; omega
        · exact absurd ⟨h'.2.2.2.1, h'.2.2.2.2⟩ hq
        · omega
        · exact absurd ⟨h.2.2.2.1, h.2.2.2.2⟩ hq
        · exact absurd ⟨h.2.2.2.1, h.2.2.2.2⟩ hq
        · exact absurd ⟨h.2.2.2.1, h.2.2.2.2⟩ hq
        · omega
        · exact absurd ⟨h'.2.2.2.1, h'.2.2.2.2⟩ hq
        · obtain ⟨rfl, h₁, h₂, -⟩ := h
          obtain ⟨rfl, h₁', h₂', -⟩ := h'
          have : i = i' := Fin.ext (by omega)
          subst this
          congr 1; ext; omega

/-- The arcs to a fatal vertex are the last steps of the wrong corridors. -/
theorem Arc.fatal_right (hq : IsFatal β ℓ q) (h : Arc β ℓ ρ p q) :
    ∃ i, p = preTip β ℓ i ∧ q = .cor (ρ i) (!β (ρ i)) (ℓ (ρ i) (!β (ρ i))).succ := by
  cases q with
  | src => exact hq.elim
  | cor j b k =>
    simp only [IsFatal] at hq
    cases p with
    | src => simp only [Arc] at h; omega
    | cor i a k' =>
      simp only [Arc] at h
      rcases h with h | h | h
      · obtain ⟨rfl, rfl, h₁, h₂⟩ := h
        rcases h₂ with h₂ | h₂
        · omega
        · exact absurd (hq.1.symm.trans h₂.1) (by simp)
      · obtain ⟨rfl, h₁, rfl, rfl, h₂⟩ := h
        refine ⟨i, ?_, ?_⟩
        · simp only [preTip]; congr 1; ext; simpa using h₁
        · congr 1; ext; simpa using h₂
      · omega

/-- At most two arcs begin at a position. -/
theorem Arc.two_right (h : Arc β ℓ ρ p q) (h' : Arc β ℓ ρ p q') (h'' : Arc β ℓ ρ p q'') :
    q = q' ∨ q = q'' ∨ q' = q'' := by
  cases q with
  | src => cases p <;> exact h.elim
  | cor j b k =>
  cases q' with
  | src => cases p <;> exact h'.elim
  | cor j' b' k' =>
  cases q'' with
  | src => cases p <;> exact h''.elim
  | cor j'' b'' k'' =>
    simp only [Pos.cor.injEq, Fin.ext_iff]
    cases p with
    | src =>
      simp only [Arc] at h h' h''
      cases b <;> cases b' <;> cases b'' <;> simp <;> omega
    | cor i a k₀ =>
      simp only [Arc] at h h' h''
      have hb : b = b' ∨ b = b'' ∨ b' = b'' := by
        cases b <;> cases b' <;> cases b'' <;> simp
      rcases h with h | h | h <;> rcases h' with h' | h' | h' <;> grind

/-- A position is a fork (or the end) if it is the tip of a correct corridor. -/
def IsFork (β : Fin D → Bool) (ℓ : Fin D → Bool → Fin L) : Pos D L → Prop
  | .src => True
  | .cor i a h => a = β i ∧ (h : ℕ) = ℓ i a + 1

/-- Only one arc begins at a position that is not a fork. -/
theorem Arc.unique_right (hp : ¬ IsFork β ℓ p) (h : Arc β ℓ ρ p q) (h' : Arc β ℓ ρ p q') :
    q = q' := by
  cases p with
  | src => exact absurd trivial hp
  | cor i a k₀ =>
  cases q with
  | src => exact h.elim
  | cor j b k =>
  cases q' with
  | src => exact h'.elim
  | cor j' b' k' =>
    simp only [IsFork] at hp
    simp only [Arc] at h h'
    simp only [Pos.cor.injEq, Fin.ext_iff]
    rcases h with h | h | h <;> rcases h' with h' | h' | h' <;> grind

theorem IsEnd.no_arc (hp : IsEnd β ℓ p) : ¬ Arc β ℓ ρ p q := by
  cases p with
  | src => exact hp.elim
  | cor i a k =>
    cases q with
    | src => exact id
    | cor j b k' =>
      simp only [IsEnd, Arc] at *
      have := j.isLt
      cases h1 : β i <;> cases a <;> simp_all <;> omega

theorem IsEnd.unique (hp : IsEnd β ℓ p) (hq : IsEnd β ℓ q) : p = q := by
  cases p with
  | src => exact hp.elim
  | cor i a k =>
    cases q with
    | src => exact hq.elim
    | cor j b k' =>
      simp only [IsEnd] at hp hq
      have : i = j := Fin.ext (by omega)
      subst this
      obtain ⟨-, rfl, hp⟩ := hp
      obtain ⟨-, rfl, hq⟩ := hq
      congr 1; ext; omega

theorem IsEnd.not_fatal (hp : IsEnd β ℓ p) : ¬ IsFatal β ℓ p := by
  cases p with
  | src => exact id
  | cor i a k =>
      rintro ⟨h, -⟩
      exact absurd (hp.2.1.symm.trans h) (by simp)

theorem IsEnd.used (hp : IsEnd β ℓ p) : Used β ℓ ρ p := by
  cases p with
  | src => trivial
  | cor i a k => exact .inr ⟨hp.2.2, .inl hp.2.1⟩

theorem not_arc_self : ¬ Arc β ℓ ρ p p := by
  cases p with
  | src => exact id
  | cor i a k =>
      simp only [Arc]
      cases h1 : β i <;> cases a <;> simp_all

/-- The rank of a position grows along the corridors. -/
def rank : Pos D L → ℕ
  | .src => 0
  | .cor i _ h => 1 + i * (L + 1) + h

/-- Every used position except the source is the end of an arc that comes from a position of
smaller rank. -/
theorem exists_arc (hq : Used β ℓ ρ q) (h0 : q ≠ .src) : ∃ p, Arc β ℓ ρ p q ∧ rank p < rank q := by
  cases q with
  | src => exact absurd rfl h0
  | cor j b k =>
    simp only [Used] at hq
    obtain ⟨k, hk⟩ := k
    cases k with
    | zero =>
        obtain ⟨j, hj⟩ := j
        cases j with
        | zero => exact ⟨.src, ⟨rfl, rfl⟩, by simp [rank]⟩
        | succ j =>
            refine ⟨.cor ⟨j, by omega⟩ (β ⟨j, by omega⟩) (ℓ ⟨j, by omega⟩ (β ⟨j, by omega⟩)).succ,
              .inr (.inr ⟨rfl, by simp, rfl, rfl⟩), ?_⟩
            have := (ℓ ⟨j, by omega⟩ (β ⟨j, by omega⟩)).isLt
            simp only [rank, Fin.val_succ, add_mul, one_mul]
            omega
    | succ k =>
        refine ⟨.cor j b ⟨k, by omega⟩, ?_, by simp [rank]⟩
        simp only at hq
        rcases hq with hq | ⟨hq, hb⟩
        · exact .inl ⟨rfl, rfl, rfl, .inl (by simp only; omega)⟩
        · by_cases hb' : b = β j
          · exact .inl ⟨rfl, rfl, rfl, .inr ⟨hb', by simp only; omega⟩⟩
          · have hb'' : b = !β j := by cases b <;> cases h : β j <;> simp_all
            exact .inr (.inl ⟨hb'', by simp only; omega, (hb.resolve_left hb').symm, hb'', hq⟩)

end Arcs

/-! ### The graph -/

/-- The used positions and `m` additional vertices. -/
abbrev Vert (β : Fin D → Bool) (ℓ : Fin D → Bool → Fin L) (ρ : Fin D → Fin D) (m : ℕ) :=
  {p : Pos D L // Used β ℓ ρ p} ⊕ Fin m

/-- The edges, directed away from the source. The additional vertices form a path that begins at
the end of the last correct corridor. -/
def ArcV : Vert β ℓ ρ m → Vert β ℓ ρ m → Prop
  | .inl p, .inl q => Arc β ℓ ρ p.1 q.1
  | .inl p, .inr k => IsEnd β ℓ p.1 ∧ (k : ℕ) = 0
  | .inr _, .inl _ => False
  | .inr k, .inr k' => (k' : ℕ) = k + 1

/-- The fatal vertices. -/
def FatalV : Vert β ℓ ρ m → Prop
  | .inl p => IsFatal β ℓ p.1
  | .inr _ => False

/-- The source. -/
def srcV : Vert β ℓ ρ m := .inl ⟨.src, trivial⟩

/-- The rank of a vertex. -/
def rankV : Vert β ℓ ρ m → ℕ
  | .inl p => rank p.1
  | .inr k => 1 + D * (L + 1) + k

theorem not_arcV_self {x : Vert β ℓ ρ m} : ¬ ArcV x x := by
  cases x with
  | inl p => exact not_arc_self
  | inr k => simp [ArcV]

/-- The graph of the construction. -/
def layout (β : Fin D → Bool) (ℓ : Fin D → Bool → Fin L) (ρ : Fin D → Fin D) (m : ℕ) :
    SimpleGraph (Vert β ℓ ρ m) where
  Adj x y := ArcV x y ∨ ArcV y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim not_arcV_self not_arcV_self⟩

theorem layout_adj {x y : Vert β ℓ ρ m} : (layout β ℓ ρ m).Adj x y ↔ ArcV x y ∨ ArcV y x := Iff.rfl

section ArcsV

variable {x x' y y' y'' : Vert β ℓ ρ m}

theorem ArcV.unique_left (hy : ¬ FatalV y) (h : ArcV x y) (h' : ArcV x' y) : x = x' := by
  match x, x', y, hy, h, h' with
  | .inl p, .inl p', .inl q, hy, h, h' => exact congrArg _ (Subtype.ext (Arc.unique_left hy h h'))
  | .inl p, .inl p', .inr k, hy, h, h' => exact congrArg _ (Subtype.ext (h.1.unique h'.1))
  | .inl p, .inr k', .inr k, hy, h, h' => have := h.2; simp only [ArcV] at h'; omega
  | .inr k', .inl p, .inr k, hy, h, h' => have := h'.2; simp only [ArcV] at h; omega
  | .inr k', .inr k'', .inr k, hy, h, h' =>
      simp only [ArcV] at h h'
      exact congrArg _ (Fin.ext (by omega))

theorem ArcV.not_fatal_left (h : ArcV x y) : ¬ FatalV x := by
  match x, y, h with
  | .inl p, .inl q, h => exact Arc.not_fatal_left h
  | .inl p, .inr k, h => exact h.1.not_fatal
  | .inr k, _, h => exact id

theorem ArcV.fatal_right (hy : FatalV y) (h : ArcV x y) : ∃ i : Fin D,
    (∃ hp, x = .inl ⟨preTip β ℓ i, hp⟩) ∧
    ∃ hq, y = .inl ⟨.cor (ρ i) (!β (ρ i)) (ℓ (ρ i) (!β (ρ i))).succ, hq⟩ := by
  match x, y, hy, h with
  | .inl ⟨p, hp⟩, .inl ⟨q, hq⟩, hy, h =>
      obtain ⟨i, rfl, rfl⟩ := Arc.fatal_right hy h
      exact ⟨i, ⟨hp, rfl⟩, hq, rfl⟩

theorem ArcV.two_right (h : ArcV x y) (h' : ArcV x y') (h'' : ArcV x y'') :
    y = y' ∨ y = y'' ∨ y' = y'' := by
  match x with
  | .inl p =>
      match y, y', y'', h, h', h'' with
      | .inl q, .inl q', .inl q'', h, h', h'' =>
          exact (Arc.two_right h h' h'').imp (fun h => congrArg _ (Subtype.ext h))
            (Or.imp (fun h => congrArg _ (Subtype.ext h)) (fun h => congrArg _ (Subtype.ext h)))
      | .inr k, .inr k', _, h, h', h'' =>
          exact .inl (congrArg _ (Fin.ext (h.2.trans h'.2.symm)))
      | .inr k, _, .inr k'', h, h', h'' =>
          exact .inr (.inl (congrArg _ (Fin.ext (h.2.trans h''.2.symm))))
      | _, .inr k', .inr k'', h, h', h'' =>
          exact .inr (.inr (congrArg _ (Fin.ext (h'.2.trans h''.2.symm))))
      | .inr k, .inl q', _, h, h', h'' => exact absurd h' h.1.no_arc
      | .inl q, .inr k', _, h, h', h'' => exact absurd h h'.1.no_arc
      | .inl q, _, .inr k'', h, h', h'' => exact absurd h h''.1.no_arc
  | .inr k =>
      match y, y', h, h' with
      | .inr k', .inr k'', h, h' =>
          simp only [ArcV] at h h'
          exact .inl (congrArg _ (Fin.ext (by omega)))

/-- The forks. The end of the last correct corridor is not counted. -/
def ForkV : Vert β ℓ ρ m → Prop
  | .inl p => IsFork β ℓ p.1 ∧ ¬ IsEnd β ℓ p.1
  | .inr _ => False

theorem ArcV.unique_right (hx : ¬ ForkV x) (h : ArcV x y) (h' : ArcV x y') : y = y' := by
  match x, y, y', hx, h, h' with
  | .inl p, .inl q, .inl q', hx, h, h' =>
      by_cases hp : IsFork β ℓ p.1
      · have : IsEnd β ℓ p.1 := by by_contra hc; exact hx ⟨hp, hc⟩
        exact absurd h this.no_arc
      · exact congrArg _ (Subtype.ext (Arc.unique_right hp h h'))
  | .inl p, .inr k, .inr k', hx, h, h' => exact congrArg _ (Fin.ext (h.2.trans h'.2.symm))
  | .inl p, .inl q, .inr k', hx, h, h' => exact absurd h h'.1.no_arc
  | .inl p, .inr k, .inl q', hx, h, h' => exact absurd h' h.1.no_arc
  | .inr k, .inr k', .inr k'', hx, h, h' =>
      simp only [ArcV] at h h'
      exact congrArg _ (Fin.ext (by omega))

theorem not_arcV_src : ¬ ArcV x srcV := by
  match x with
  | .inl ⟨p, _⟩ => cases p <;> exact id
  | .inr k => exact id

/-- The end of the last correct corridor. -/
theorem exists_isEnd (hD : 0 < D) : ∃ p : Pos D L, IsEnd β ℓ p :=
  ⟨.cor ⟨D - 1, by omega⟩ (β ⟨D - 1, by omega⟩) (ℓ ⟨D - 1, by omega⟩ (β ⟨D - 1, by omega⟩)).succ,
    by simp only; omega, rfl, by simp⟩

theorem rank_le (p : Pos D L) : rank p < 1 + D * (L + 1) := by
  cases p with
  | src => simp [rank]
  | cor i a h =>
      have h₁ : ((i : ℕ) + 1) * (L + 1) ≤ D * (L + 1) := Nat.mul_le_mul_right _ i.isLt
      have h₂ := h.isLt
      simp only [rank, add_mul, one_mul] at h₁ ⊢
      omega

theorem exists_arcV (hD : 0 < D) (hy : y ≠ srcV) : ∃ x, ArcV x y ∧ rankV x < rankV y := by
  match y, hy with
  | .inl ⟨q, hq⟩, hy =>
      obtain ⟨p, h, hr⟩ := exists_arc hq (by rintro rfl; exact hy rfl)
      exact ⟨.inl ⟨p, h.used_left⟩, h, hr⟩
  | .inr ⟨k, hk⟩, _ =>
      cases k with
      | zero =>
          obtain ⟨p, hp⟩ := exists_isEnd (β := β) (ℓ := ℓ) hD
          exact ⟨.inl ⟨p, hp.used⟩, ⟨hp, rfl⟩, by simpa [rankV] using rank_le p⟩
      | succ k => exact ⟨.inr ⟨k, by omega⟩, rfl, by simp [rankV]⟩

/-- Every vertex can be reached from the source. If the vertex is not fatal, then a property that
is passed on to safe neighbours holds for it. -/
theorem safe_induction (hD : 0 < D) {P : Vert β ℓ ρ m → Prop} (h0 : P srcV)
    (h : ∀ x y, P x → ArcV x y → ¬ FatalV y → P y) (y : Vert β ℓ ρ m) (hy : ¬ FatalV y) : P y := by
  induction hr : rankV y using Nat.strong_induction_on generalizing y with
  | _ r ih =>
    by_cases hs : y = srcV
    · rw [hs]; exact h0
    · obtain ⟨x, hxy, hlt⟩ := exists_arcV hD hs
      exact h x y (ih _ (hr ▸ hlt) x hxy.not_fatal_left rfl) hxy hy

theorem layout_connected (hD : 0 < D) : (layout β ℓ ρ m).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨srcV, fun y => ?_⟩
  have h : ∀ y, ¬ FatalV y → (layout β ℓ ρ m).Reachable srcV y :=
    safe_induction hD .rfl fun x y hx hxy _ => hx.trans (layout_adj.mpr (.inl hxy)).reachable
  by_cases hy : FatalV y
  · obtain ⟨x, hxy, -⟩ := exists_arcV hD (y := y) (by rintro rfl; exact hy)
    exact (h x hxy.not_fatal_left).trans (layout_adj.mpr (.inl hxy)).reachable
  · exact h y hy

/-! ### Degrees and the number of edges -/

theorem card_in_le_one (hy : ¬ FatalV y) :
    (Finset.univ.filter fun x => ArcV x y).card ≤ 1 :=
  Finset.card_le_one.mpr fun x hx x' hx' => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
    exact hx.unique_left hy hx'

theorem card_out_le_two : (Finset.univ.filter fun y => ArcV x y).card ≤ 2 := by
  by_contra hc
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (not_le.mp hc)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
  rcases ha.two_right hb hc with h | h | h
  · exact hab h
  · exact hac h
  · exact hbc h

theorem card_out_le_one (hx : ¬ ForkV x) : (Finset.univ.filter fun y => ArcV x y).card ≤ 1 :=
  Finset.card_le_one.mpr fun y hy y' hy' => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy hy'
    exact hy.unique_right hx hy'

/-- At most `M` arcs lead to a fatal vertex if every block has at most `M` forks. -/
theorem card_in_le_block {M : ℕ} (hM : ∀ j, (Finset.univ.filter fun i => ρ i = j).card ≤ M)
    (hy : FatalV y) : (Finset.univ.filter fun x => ArcV x y).card ≤ M := by
  match y, hy with
  | .inl ⟨.cor j b k, hq⟩, hy =>
    let F : Vert β ℓ ρ m → Fin D := fun x => match x with
      | .inl ⟨.cor i _ _, _⟩ => i
      | _ => j
    refine (Finset.card_le_card_of_injOn F (fun x hx => ?_) fun x hx x' hx' h => ?_).trans (hM j)
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      obtain ⟨i, ⟨hp, rfl⟩, hq', h⟩ := hx.fatal_right hy
      simp only [Sum.inl.injEq, Subtype.mk.injEq, Pos.cor.injEq] at h
      exact h.1.symm
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hx'
      obtain ⟨i, ⟨hp, rfl⟩, -⟩ := hx.fatal_right hy
      obtain ⟨i', ⟨hp', rfl⟩, -⟩ := hx'.fatal_right hy
      have h : i = i' := h
      subst h; rfl

theorem layout_degree_le_add : (layout β ℓ ρ m).degree x ≤
    (Finset.univ.filter fun y => ArcV y x).card + (Finset.univ.filter fun y => ArcV x y).card := by
  refine (Finset.card_le_card fun y hy => ?_).trans (Finset.card_union_le _ _)
  rw [SimpleGraph.mem_neighborFinset, layout_adj] at hy
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hy.symm

/-- The safe vertices have degree at most three, and a fatal vertex has at most as many neighbours
as there are forks in its block. -/
theorem layout_degree_le {M : ℕ} (hM : ∀ j, (Finset.univ.filter fun i => ρ i = j).card ≤ M)
    (h3 : 3 ≤ M) (x : Vert β ℓ ρ m) : (layout β ℓ ρ m).degree x ≤ M := by
  refine layout_degree_le_add.trans ?_
  by_cases hx : FatalV x
  · have h₁ := card_in_le_block hM hx
    have h₂ : (Finset.univ.filter fun y => ArcV x y).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun y _ h => h.not_fatal_left hx
    omega
  · have h₁ := card_in_le_one hx
    have h₂ := card_out_le_two (x := x)
    omega

/-- The number of the fatal vertices is the number of the blocks. -/
theorem card_fatalV : (Finset.univ.filter fun x : Vert β ℓ ρ m => FatalV x).card =
    (Finset.univ.filter fun i => ρ i = i).card := by
  symm
  refine Finset.card_bij (fun i hi => .inl ⟨.cor i (!β i) (ℓ i (!β i)).succ,
    .inr ⟨by simp, .inr (Finset.mem_filter.mp hi).2⟩⟩) (fun i hi => ?_) (fun i hi j hj h => ?_)
    fun y hy => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨rfl, by simp⟩
  · have h := congrArg Subtype.val (Sum.inl.inj h)
    exact (Pos.cor.inj h).1
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    match y, hy with
    | .inl ⟨.cor j b k, hq⟩, hy =>
        obtain ⟨rfl, hk⟩ := hy
        refine ⟨j, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [Used, hk] at hq
          rcases hq with hq | ⟨-, hq | hq⟩
          · omega
          · simp at hq
          · exact hq
        · congr 2
          congr 1
          ext; simp [hk]

/-- The graph has at most `|V| - 1 - c + D` edges. -/
theorem layout_card_edges_le (hD : 0 < D) :
    (layout β ℓ ρ m).edgeFinset.card + (Finset.univ.filter fun i => ρ i = i).card + 1 ≤
      Fintype.card (Vert β ℓ ρ m) + D := by
  -- the arcs to safe vertices and the arcs to fatal vertices
  let A : Finset (Vert β ℓ ρ m × Vert β ℓ ρ m) := Finset.univ.filter fun p => ArcV p.1 p.2
  have h₁ : (layout β ℓ ρ m).edgeFinset.card ≤ A.card := by
    refine (Finset.card_le_card fun e he => ?_).trans
      (Finset.card_image_le (s := A) (f := fun p => s(p.1, p.2)))
    induction e with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, layout_adj] at he
      rw [Finset.mem_image]
      rcases he with he | he
      · exact ⟨(x, y), by simp [A, he], rfl⟩
      · exact ⟨(y, x), by simp [A, he], Sym2.eq_swap⟩
  have h₂ : (A.filter fun p => FatalV p.2).card + (A.filter fun p => ¬ FatalV p.2).card = A.card :=
    Finset.card_filter_add_card_filter_not _
  have h₃ : (A.filter fun p => FatalV p.2).card ≤ D := by
    let F : Vert β ℓ ρ m × Vert β ℓ ρ m → Fin D := fun p => match p.1 with
      | .inl ⟨.cor i _ _, _⟩ => i
      | _ => ⟨0, hD⟩
    refine (Finset.card_le_card_of_injOn (t := Finset.univ) F (fun _ _ => by simp)
      fun p hp p' hp' h => ?_).trans (by simp)
    simp only [A, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hp hp'
    obtain ⟨x, y⟩ := p
    obtain ⟨x', y'⟩ := p'
    obtain ⟨i, ⟨_, rfl⟩, _, rfl⟩ := hp.1.fatal_right hp.2
    obtain ⟨i', ⟨_, rfl⟩, _, rfl⟩ := hp'.1.fatal_right hp'.2
    have h : i = i' := h
    subst h; rfl
  have h₄ : (A.filter fun p => ¬ FatalV p.2).card + 1 ≤
      (Finset.univ.filter fun x : Vert β ℓ ρ m => ¬ FatalV x).card := by
    have hsrc : (srcV : Vert β ℓ ρ m) ∈ Finset.univ.filter fun x : Vert β ℓ ρ m => ¬ FatalV x := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact id
    rw [← Finset.card_erase_add_one hsrc]
    refine Nat.add_le_add_right (Finset.card_le_card_of_injOn Prod.snd (fun p hp => ?_)
      fun p hp p' hp' h => ?_) 1
    · simp only [A, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq, Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff] at hp ⊢
      exact ⟨hp.2, fun h => not_arcV_src (h ▸ hp.1)⟩
    · simp only [A, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hp hp'
      exact Prod.ext (hp.1.unique_left hp.2 (h ▸ hp'.1)) h
  have h₅ : (Finset.univ.filter fun x : Vert β ℓ ρ m => FatalV x).card +
      (Finset.univ.filter fun x : Vert β ℓ ρ m => ¬ FatalV x).card = Fintype.card (Vert β ℓ ρ m) :=
    Finset.card_filter_add_card_filter_not _
  rw [card_fatalV] at h₅
  omega

end ArcsV

end FatalVertices
