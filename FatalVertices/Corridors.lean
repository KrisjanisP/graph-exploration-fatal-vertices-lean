import FatalVertices.Walk

/-!
# Corridors with hidden lengths

The graphs of Section 3 without labels. There are `D` forks, and at every fork
`i` two corridors start, numbered by `Bool`. The position `cor i a h` is the
vertex at depth `h + 1` of the corridor `a` at the fork `i`. The corridor has
`ℓ i a + 2` edges, so that its last inner vertex has the index `ℓ i a` and its
tip has the index `ℓ i a + 1`. The bit `β i` tells which corridor is correct;
its tip is the next fork. The other corridor leads to a fatal vertex. This
vertex is the tip of the wrong corridor at the fork `ρ i`: if `ρ` is the
identity, then every wrong corridor has its own fatal vertex, and otherwise
several corridors can share one.
-/

open scoped Classical

namespace FatalVertices

/-- The positions: the source, and the vertices of the corridors. -/
inductive Pos (D L : ℕ)
  | src
  | cor (i : Fin D) (a : Bool) (h : Fin (L + 1))
  deriving DecidableEq, Fintype

variable {D L : ℕ}

/-- The edges, directed away from the source. -/
def Arc (β : Fin D → Bool) (ℓ : Fin D → Bool → Fin L) (ρ : Fin D → Fin D) :
    Pos D L → Pos D L → Prop
  | _, .src => False
  | .src, .cor j _ k => (j : ℕ) = 0 ∧ (k : ℕ) = 0
  | .cor i a h, .cor j b k =>
      -- the next vertex of the same corridor
      (j = i ∧ b = a ∧ (k : ℕ) = h + 1 ∧ ((h : ℕ) < ℓ i a ∨ a = β i ∧ (h : ℕ) = ℓ i a)) ∨
      -- the last step of a wrong corridor
      (a = !β i ∧ (h : ℕ) = ℓ i a ∧ j = ρ i ∧ b = !β j ∧ (k : ℕ) = ℓ j b + 1) ∨
      -- the first step after the next fork
      (a = β i ∧ (h : ℕ) = ℓ i a + 1 ∧ (j : ℕ) = i + 1 ∧ (k : ℕ) = 0)

/-- The fatal vertices are the tips of wrong corridors. -/
def IsFatal (β : Fin D → Bool) (ℓ : Fin D → Bool → Fin L) : Pos D L → Prop
  | .src => False
  | .cor i a h => a = !β i ∧ (h : ℕ) = ℓ i a + 1

/-- The end of the last correct corridor. -/
def IsEnd (β : Fin D → Bool) (ℓ : Fin D → Bool → Fin L) : Pos D L → Prop
  | .src => False
  | .cor i a h => (i : ℕ) + 1 = D ∧ a = β i ∧ (h : ℕ) = ℓ i a + 1

/-- The corridors as a world. -/
noncomputable def corridors (β : Fin D → Bool) (ℓ : Fin D → Bool → Fin L) (ρ : Fin D → Fin D) :
    World (Pos D L) where
  row p := Finset.univ.filter fun q => Arc β ℓ ρ p q ∨ Arc β ℓ ρ q p
  fatal := {p | IsFatal β ℓ p}

/-- The walker gets to the end of the last correct corridor. -/
def Passes (β : Fin D → Bool) (ℓ : Fin D → Bool → Fin L) (ρ : Fin D → Fin D)
    (τ : Policy (Pos D L)) : Prop :=
  ∃ p, IsEnd β ℓ p ∧ (corridors β ℓ ρ).Visits τ .src p

/-- The last vertex of the wrong corridor at the fork `i` before the fatal
vertex. The row of this vertex contains the label of the fatal vertex. -/
def preTip (β : Fin D → Bool) (ℓ : Fin D → Bool → Fin L) (i : Fin D) : Pos D L :=
  .cor i (!β i) (ℓ i (!β i)).castSucc

theorem mem_row {β : Fin D → Bool} {ℓ : Fin D → Bool → Fin L} {ρ : Fin D → Fin D} {p q : Pos D L} :
    q ∈ (corridors β ℓ ρ).row p ↔ Arc β ℓ ρ p q ∨ Arc β ℓ ρ q p := by simp [corridors]

theorem mem_fatal {β : Fin D → Bool} {ℓ : Fin D → Bool → Fin L} {ρ : Fin D → Fin D} {p : Pos D L} :
    p ∈ (corridors β ℓ ρ).fatal ↔ IsFatal β ℓ p := Iff.rfl

/-! ### Separate fatal vertices (Lemma 3.1) -/

/-- The part of the graph before the tips of the corridors at the fork `i`. -/
def Before (ℓ : Fin D → Bool → Fin L) (i : Fin D) : Pos D L → Prop
  | .src => True
  | .cor j b k => j < i ∨ j = i ∧ (k : ℕ) ≤ ℓ i b

theorem Before.arc_iff {β β' : Fin D → Bool} {ℓ : Fin D → Bool → Fin L} {i : Fin D}
    (hi : ∀ j < i, β j = β' j) {p : Pos D L} (hp : Before ℓ i p) (q : Pos D L) :
    (Arc β ℓ id p q ↔ Arc β' ℓ id p q) ∧ (Arc β ℓ id q p ↔ Arc β' ℓ id q p) := by
  cases p with
  | src => cases q <;> simp [Arc]
  | cor j b k =>
    cases q with
    | src => simp [Arc]
    | cor j' b' k' =>
      simp only [Before] at hp
      simp only [Arc, id]
      have h1 := hi j
      have h2 := hi j'
      constructor
      · cases h : β j <;> cases h' : β' j <;> cases b <;> cases b' <;> simp <;> grind
      · cases h : β j <;> cases h' : β' j <;> cases k : β j' <;> cases k' : β' j' <;> cases b <;>
          cases b' <;> simp <;> grind

/-- If every wrong corridor has its own fatal vertex, then a deterministic strategy passes
all forks for at most one sequence of bits. -/
theorem Passes.unique {τ : Policy (Pos D L)} {β β' : Fin D → Bool} {ℓ : Fin D → Bool → Fin L}
    (h : Passes β ℓ id τ) (h' : Passes β' ℓ id τ) : β = β' := by
  by_contra hne
  obtain ⟨i, hi, hmin⟩ : ∃ i, β i ≠ β' i ∧ ∀ j < i, β j = β' j := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    obtain ⟨i, hi, hm⟩ := WellFounded.has_min (α := Fin D) wellFounded_lt {i | β i ≠ β' i} ⟨i, hi⟩
    exact ⟨i, hi, fun j hj => by by_contra hc; exact hm j hc hj⟩
  have hend : ∀ {β : Fin D → Bool} {p : Pos D L}, IsEnd β ℓ p → ¬ Before ℓ i p := by
    intro β p hp hb
    cases p with
    | src => exact hp
    | cor j b k =>
        simp only [IsEnd] at hp
        simp only [Before] at hb
        have := i.isLt
        grind
  obtain ⟨p, hp, vs, hr⟩ := h
  obtain ⟨p', hp', vs', hr'⟩ := h'
  obtain ⟨v, hv, w, hw, hvw, hf, hf'⟩ := World.common_exit (A := {p | Before ℓ i p})
    (W₁ := corridors β ℓ id) (W₂ := corridors β' ℓ id)
    (by simp [Before])
    (fun v hv => by
      ext q
      rw [mem_row, mem_row, (Before.arc_iff hmin hv q).1, (Before.arc_iff hmin hv q).2])
    (fun v hv => by
      rw [mem_fatal, mem_fatal]
      cases v with
      | src => rfl
      | cor j b k =>
          simp only [Set.mem_ofPred_eq, Before] at hv
          simp only [IsFatal]
          have := hmin j
          grind)
    hr hr' ⟨p, by simp, hend hp⟩ ⟨p', by simp, hend hp'⟩
  rw [mem_row] at hvw
  rw [mem_fatal] at hf hf'
  simp only [Set.mem_ofPred_eq] at hv hw
  cases w with
  | src => exact hw trivial
  | cor j b k =>
    cases v with
    | src =>
        simp only [Before, Arc] at hw hvw
        grind
    | cor j' b' k' =>
        simp only [Before, Arc, IsFatal, id] at *
        have := hmin j
        have := hmin j'
        cases h1 : β i <;> cases h2 : β' i <;> cases b <;> cases b' <;> simp_all <;> grind

/-! ### Repeated labels (Lemma 3.2) -/

/-- The walker reads the rows of the last inner vertices of the wrong corridors at the forks
`i₁` and `i₂`. If the two corridors share a fatal vertex, then it sees the label of
this vertex in both of them. -/
def Repeats (β : Fin D → Bool) (ℓ : Fin D → Bool → Fin L) (ρ : Fin D → Fin D)
    (τ : Policy (Pos D L)) (i₁ i₂ : Fin D) : Prop :=
  (corridors β ℓ ρ).Visits τ .src (preTip β ℓ i₁) ∧ (corridors β ℓ ρ).Visits τ .src (preTip β ℓ i₂)

/-- The part of the graph in which the walk does not depend on the lengths of the wrong
corridors at `i₁` and `i₂`, as long as these are at least `m₁` and `m₂`. -/
def Inside (β : Fin D → Bool) (i₁ i₂ : Fin D) (m₁ m₂ : ℕ) : Pos D L → Prop
  | .src => True
  | .cor j b k => (j = i₁ → b = !β i₁ → (k : ℕ) ≤ m₁) ∧ (j = i₂ → b = !β i₂ → (k : ℕ) ≤ m₂)

set_option maxHeartbeats 1000000 in
theorem Inside.arc_iff {β : Fin D → Bool} {ℓ ℓ' : Fin D → Bool → Fin L} {ρ : Fin D → Fin D}
    {i₁ i₂ : Fin D} {m₁ m₂ : ℕ} (hρ₁ : ∀ i, ρ i = i₁ ↔ i = i₁) (hρ₂ : ∀ i, ρ i = i₂ ↔ i = i₂)
    (key : ∀ i a, (i = i₁ ∧ a = !β i₁) ∨ (i = i₂ ∧ a = !β i₂) ∨ (ℓ i a : ℕ) = ℓ' i a)
    (h₁ : m₁ ≤ (ℓ i₁ (!β i₁) : ℕ)) (h₁' : m₁ ≤ (ℓ' i₁ (!β i₁) : ℕ))
    (h₂ : m₂ ≤ (ℓ i₂ (!β i₂) : ℕ)) (h₂' : m₂ ≤ (ℓ' i₂ (!β i₂) : ℕ))
    {p : Pos D L} (hp : Inside β i₁ i₂ m₁ m₂ p) (q : Pos D L) :
    (Arc β ℓ ρ p q ↔ Arc β ℓ' ρ p q) ∧ (Arc β ℓ ρ q p ↔ Arc β ℓ' ρ q p) := by
  cases p with
  | src => cases q <;> simp [Arc]
  | cor j b k =>
    cases q with
    | src => simp [Arc]
    | cor j' b' k' =>
      have k1 := key j b
      have k2 := key j' b'
      have r1 := hρ₁ j
      have r2 := hρ₁ j'
      have r3 := hρ₂ j
      have r4 := hρ₂ j'
      clear key hρ₁ hρ₂
      simp only [Inside, Arc] at *
      constructor
      · by_cases c₁ : j = i₁ ∧ b = !β i₁
        · obtain ⟨rfl, rfl⟩ := c₁
          cases h1 : β j <;> cases b' <;> simp_all <;> grind (splits := 20)
        · by_cases c₂ : j = i₂ ∧ b = !β i₂
          · obtain ⟨rfl, rfl⟩ := c₂
            cases h1 : β j <;> cases b' <;> simp_all <;> grind (splits := 20)
          · have k1' : (ℓ j b : ℕ) = ℓ' j b := by tauto
            clear k1
            cases h1 : β j <;> cases h2 : β j' <;> cases b <;> cases b' <;> simp_all <;>
              grind (splits := 20)
      · by_cases c₁ : j = i₁ ∧ b = !β i₁
        · obtain ⟨rfl, rfl⟩ := c₁
          cases h1 : β j <;> cases h2 : β j' <;> cases b' <;> simp_all <;> grind (splits := 20)
        · by_cases c₂ : j = i₂ ∧ b = !β i₂
          · obtain ⟨rfl, rfl⟩ := c₂
            cases h1 : β j <;> cases h2 : β j' <;> cases b' <;> simp_all <;> grind (splits := 20)
          · have k1' : (ℓ j b : ℕ) = ℓ' j b := by tauto
            clear k1
            cases h1 : β j <;> cases h2 : β j' <;> cases b <;> cases b' <;> simp_all <;>
              grind (splits := 20)

/-- Suppose that all lengths are fixed except those of the wrong corridors at `i₁` and `i₂`. If
the walker reads the last rows of both corridors for two pairs of lengths, then these pairs
are not opposite to each other: one of them is not smaller than the other in one coordinate
and larger in the other coordinate. -/
theorem Repeats.not_opposite {τ : Policy (Pos D L)} {β : Fin D → Bool}
    {ℓ ℓ' : Fin D → Bool → Fin L} {ρ : Fin D → Fin D} {i₁ i₂ : Fin D}
    (hρ₁ : ∀ i, ρ i = i₁ ↔ i = i₁) (hρ₂ : ∀ i, ρ i = i₂ ↔ i = i₂)
    (hℓ : ∀ i a, ¬(i = i₁ ∧ a = !β i₁) → ¬(i = i₂ ∧ a = !β i₂) → ℓ i a = ℓ' i a)
    (h₁ : ℓ i₁ (!β i₁) < ℓ' i₁ (!β i₁)) (h₂ : ℓ' i₂ (!β i₂) < ℓ i₂ (!β i₂))
    (h : Repeats β ℓ ρ τ i₁ i₂) (h' : Repeats β ℓ' ρ τ i₁ i₂) : False := by
  obtain ⟨-, vs, hr⟩ := h
  obtain ⟨⟨vs', hr'⟩, -⟩ := h'
  have hne : i₁ ≠ i₂ := by rintro rfl; exact absurd h₁ (not_lt.mpr h₂.le)
  obtain ⟨m₁, hm₁⟩ : ∃ m : ℕ, m = (ℓ i₁ (!β i₁) : Fin L) := ⟨_, rfl⟩
  obtain ⟨m₂, hm₂⟩ : ∃ m : ℕ, m = (ℓ' i₂ (!β i₂) : Fin L) := ⟨_, rfl⟩
  have h₁' : m₁ < (ℓ' i₁ (!β i₁) : ℕ) := hm₁ ▸ h₁
  have h₂' : m₂ < (ℓ i₂ (!β i₂) : ℕ) := hm₂ ▸ h₂
  -- outside the two corridors the lengths agree
  have key : ∀ i a, (i = i₁ ∧ a = !β i₁) ∨ (i = i₂ ∧ a = !β i₂) ∨ (ℓ i a : ℕ) = ℓ' i a := by
    intro i a
    by_cases c₁ : i = i₁ ∧ a = !β i₁
    · exact .inl c₁
    by_cases c₂ : i = i₂ ∧ a = !β i₂
    · exact .inr (.inl c₂)
    exact .inr (.inr (by rw [hℓ i a c₁ c₂]))
  obtain ⟨v, hv, w, hw, hvw, hf, hf'⟩ := World.common_exit (A := {p | Inside β i₁ i₂ m₁ m₂ p})
    (W₁ := corridors β ℓ ρ) (W₂ := corridors β ℓ' ρ) (by simp [Inside])
    (fun v hv => by
      ext q
      have := Inside.arc_iff hρ₁ hρ₂ key hm₁.le h₁'.le h₂'.le hm₂.le hv q
      rw [mem_row, mem_row, this.1, this.2])
    (fun v hv => by
      rw [mem_fatal, mem_fatal]
      cases v with
      | src => rfl
      | cor j b k =>
          simp only [Set.mem_ofPred_eq, Inside] at hv
          simp only [IsFatal]
          have k1 := key j b
          grind)
    hr hr' ⟨_, List.mem_cons_self, fun hc => by
        have := (show Inside β i₁ i₂ m₁ m₂ (preTip β ℓ i₂) from hc).2 rfl rfl
        simp only [Fin.val_castSucc] at this
        omega⟩
      ⟨_, List.mem_cons_self, fun hc => by
        have := (show Inside β i₁ i₂ m₁ m₂ (preTip β ℓ' i₁) from hc).1 rfl rfl
        simp only [Fin.val_castSucc] at this
        omega⟩
  rw [mem_row] at hvw
  rw [mem_fatal] at hf hf'
  simp only [Set.mem_ofPred_eq] at hv hw
  cases w with
  | src => exact hw trivial
  | cor j b k =>
    cases v with
    | src =>
        simp only [Inside, Arc] at hw hvw
        grind
    | cor j' b' k' =>
        clear key hr hr' hℓ
        have hw' : (j = i₁ ∧ b = !β i₁ ∧ m₁ < k) ∨ (j = i₂ ∧ b = !β i₂ ∧ m₂ < k) := by
          simp only [Inside] at hw
          by_contra hc
          exact hw ⟨fun e₁ e₂ => by by_contra h; exact hc (.inl ⟨e₁, e₂, by omega⟩),
            fun e₁ e₂ => by by_contra h; exact hc (.inr ⟨e₁, e₂, by omega⟩)⟩
        clear hw
        rcases hw' with ⟨rfl, rfl, hk⟩ | ⟨rfl, rfl, hk⟩
        · have r := hρ₁ j'
          have r' := hρ₁ j
          clear hρ₁ hρ₂
          simp only [Inside, Arc, IsFatal] at *
          cases h1 : β j <;> cases b' <;> simp_all <;> grind (splits := 20)
        · have r := hρ₂ j'
          have r' := hρ₂ j
          clear hρ₁ hρ₂
          simp only [Inside, Arc, IsFatal] at *
          cases h1 : β j <;> cases b' <;> simp_all <;> grind (splits := 20)

end FatalVertices
