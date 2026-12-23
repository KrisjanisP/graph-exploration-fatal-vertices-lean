import Mathlib

/-!
# The potential of a depth-first search (Lemma 2.1)

A depth-first search is on a branch of a graph, and it can enter vertices that have not been
visited. Some leaves are marked. We define a number `potential` for every state of the search,
which is `2 ^ (-m)` if the target can still be reached from the current vertex and `m` marked
leaves can be reached from there, and show that it does not decrease on average when the search
moves to a random unvisited neighbour (`potential_step`). At the beginning it is at least
`2 ^ (-m)`, where `m` is the number of all marked leaves, and at the end it is `1` or `0`,
depending on whether the target was reached. This proves Lemma 2.1 without the recursion over
the components of the unvisited part.
-/

open scoped Classical

namespace FatalVertices

variable {E : Type*} {nb : E → Finset E} {U : Set E} {M : Finset E} {t w x y z : E}

/-- `y` can be reached from `x` by one or more steps to vertices of `U`. -/
def Reach (nb : E → Finset E) (U : Set E) : E → E → Prop :=
  Relation.TransGen fun x y => y ∈ nb x ∧ y ∈ U

theorem Reach.mem (h : Reach nb U x y) : y ∈ U := by
  cases h with
  | single h => exact h.2
  | tail _ h => exact h.2

theorem Reach.mono {U' : Set E} (hU : U ⊆ U') (h : Reach nb U x y) : Reach nb U' x y := by
  induction h with
  | single h => exact .single ⟨h.1, hU h.2⟩
  | tail _ h ih => exact ih.tail ⟨h.1, hU h.2⟩

/-- The part of `U` that can be reached after `y` has been entered. -/
def Part (nb : E → Finset E) (U : Set E) (y z : E) : Prop := z = y ∨ Reach nb (U \ {y}) y z

theorem Reach.part_of (h : Reach nb U y z) : Part nb U y z := by
  induction h with
  | @single z h =>
      by_cases hz : z = y
      · exact .inl hz
      · exact .inr (.single ⟨h.1, h.2, hz⟩)
  | @tail w z _ h ih =>
      by_cases hz : z = y
      · exact .inl hz
      · rcases ih with rfl | ih
        · exact .inr (.single ⟨h.1, h.2, hz⟩)
        · exact .inr (ih.tail ⟨h.1, h.2, hz⟩)

/-- A walk either avoids `y`, or its end can be reached from `y`. -/
theorem Reach.avoid_or (h : Reach nb U x z) (y : E) :
    Reach nb (U \ {y}) x z ∨ Part nb U y z := by
  induction h with
  | @single z h =>
      by_cases hz : z = y
      · exact .inr (.inl hz)
      · exact .inl (.single ⟨h.1, h.2, hz⟩)
  | @tail w z _ h ih =>
      by_cases hz : z = y
      · exact .inr (.inl hz)
      · rcases ih with ih | rfl | ih
        · exact .inl (ih.tail ⟨h.1, h.2, hz⟩)
        · exact .inr (.inr (.single ⟨h.1, h.2, hz⟩))
        · exact .inr (.inr (ih.tail ⟨h.1, h.2, hz⟩))

theorem Part.reach (hy : y ∈ nb x) (hyU : y ∈ U) (h : Part nb U y z) : Reach nb U x z := by
  rcases h with rfl | h
  · exact .single ⟨hy, hyU⟩
  · exact .head ⟨hy, hyU⟩ (h.mono Set.sdiff_subset)

/-- The first step of a walk. -/
theorem Reach.exists_part (h : Reach nb U x z) : ∃ y ∈ nb x, y ∈ U ∧ Part nb U y z := by
  rcases Relation.TransGen.head'_iff.mp h with ⟨y, hy, h⟩
  refine ⟨y, hy.1, hy.2, ?_⟩
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with rfl | h
  · exact .inl rfl
  · exact Reach.part_of h

/-- The marked leaves that can be reached from `x`. -/
noncomputable def marks (nb : E → Finset E) (M : Finset E) (U : Set E) (x : E) : Finset E :=
  M.filter fun m => Reach nb U x m

/-- The potential of a state. The list is the current branch of the search, beginning with the
current vertex, and `U` is the set of the unvisited vertices. -/
noncomputable def potential (nb : E → Finset E) (M : Finset E) (t : E) : List E → Set E → ℝ
  | [], _ => 0
  | x :: st, U =>
      if Reach nb U x t then (1 / 2) ^ (marks nb M U x).card
      else if marks nb M U x = ∅ then potential nb M t st U else 0

theorem potential_nonneg (st : List E) (U : Set E) : 0 ≤ potential nb M t st U := by
  induction st with
  | nil => exact le_rfl
  | cons x st ih => unfold potential; split_ifs <;> first | exact ih | positivity

theorem potential_le_one (st : List E) (U : Set E) : potential nb M t st U ≤ 1 := by
  induction st with
  | nil => exact zero_le_one
  | cons x st ih =>
      unfold potential; split_ifs
      · exact pow_le_one₀ (by norm_num) (by norm_num)
      · exact ih
      · exact zero_le_one

/-- If the search returns from `x`, then the potential does not change. -/
theorem potential_pop (h : ∀ y ∈ nb x, y ∉ U) (st : List E) :
    potential nb M t (x :: st) U = potential nb M t st U := by
  have : ∀ z, ¬ Reach nb U x z := fun z hz => by
    obtain ⟨y, hy, hyU, -⟩ := hz.exists_part; exact h y hy hyU
  simp [potential, marks, this]

/-- A part without the target and without marked leaves has no influence on the potential. -/
theorem potential_diff (ht : ¬ Part nb U y t) (hM : ∀ m ∈ M, ¬ Part nb U y m) (st : List E) :
    potential nb M t st (U \ {y}) = potential nb M t st U := by
  have key : ∀ x z, ¬ Part nb U y z → (Reach nb (U \ {y}) x z ↔ Reach nb U x z) :=
    fun x z hz => ⟨fun h => h.mono Set.sdiff_subset, fun h => (h.avoid_or y).resolve_right hz⟩
  induction st with
  | nil => rfl
  | cons x st ih =>
      have hm : marks nb M (U \ {y}) x = marks nb M U x :=
        Finset.filter_congr fun m hm => key x m (hM m hm)
      simp only [potential, key x t ht, hm, ih]

/-- The value of a step to `y`: we win if `y` is the target and lose if `y` is marked. -/
noncomputable def stepValue (nb : E → Finset E) (M : Finset E) (t : E) (st : List E) (U : Set E)
    (y : E) : ℝ :=
  if y = t then 1 else if y ∈ M then 0 else potential nb M t (y :: st) (U \ {y})

theorem stepValue_nonneg (st : List E) (U : Set E) (y : E) : 0 ≤ stepValue nb M t st U y := by
  unfold stepValue; split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact potential_nonneg _ _

/-- In a graph without directions, except that marked vertices have no neighbours, walks can be
reversed. -/
theorem Reach.symm (hsymm : ∀ x y, y ∈ nb x → y ∉ M → x ∈ nb y) (hleaf : ∀ m ∈ M, nb m = ∅)
    (h : Reach nb U x y) (hx : x ∈ U) (hy : y ∉ M) : Reach nb U y x := by
  induction h with
  | @single y h => exact .single ⟨hsymm _ _ h.1 hy, hx⟩
  | @tail w y hw h ih =>
      have hwM : w ∉ M := fun hwM => by rw [hleaf w hwM] at h; simp at h
      exact .head ⟨hsymm _ _ h.1 hy, Reach.mem hw⟩ (ih hwM)

/-- **One step of the search.** Let `x` be the current vertex, and let `a` and `b` be its
unvisited neighbours, where `a = b` if there is only one. If the search goes to one of them with
probability `1 / 2` each, then the potential does not decrease on average. -/
theorem potential_step (hsymm : ∀ x y, y ∈ nb x → y ∉ M → x ∈ nb y)
    (hleaf : ∀ m ∈ M, nb m = ∅) (hone : ∀ m ∈ M, ∀ x y, m ∈ nb x → m ∈ nb y → x = y)
    {a b : E} {st : List E} (hxU : x ∉ U)
    (ha : a ∈ nb x) (haU : a ∈ U) (hb : b ∈ nb x) (hbU : b ∈ U)
    (hab : ∀ y ∈ nb x, y ∈ U → y = a ∨ y = b) :
    2 * potential nb M t (x :: st) U ≤
      stepValue nb M t (x :: st) U a + stepValue nb M t (x :: st) U b := by
  -- the value of a step into the part with the target
  have v₁ : ∀ y, y ∈ U → Part nb U y t →
      (1 / 2 : ℝ) ^ (M.filter (Part nb U y)).card ≤ stepValue nb M t (x :: st) U y := by
    intro y _ ht
    unfold stepValue
    split_ifs with h₁ h₂
    · exact pow_le_one₀ (by norm_num) (by norm_num)
    · rcases ht with rfl | ht
      · exact absurd rfl h₁
      · obtain ⟨z, hz, -⟩ := ht.exists_part
        rw [hleaf y h₂] at hz; simp at hz
    · have hr : Reach nb (U \ {y}) y t := ht.resolve_left fun h => h₁ h.symm
      rw [potential, ite_eq_left hr]
      refine pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.card_le_card ?_)
      exact fun m hm => by
        simp only [marks, Finset.mem_filter] at hm ⊢; exact ⟨hm.1, .inr hm.2⟩
  -- the value of a step into a part without the target and without marks
  have v₂ : ∀ y, ¬ Part nb U y t → (∀ m ∈ M, ¬ Part nb U y m) →
      stepValue nb M t (x :: st) U y = potential nb M t (x :: st) U := by
    intro y ht hm
    have h₁ : y ≠ t := fun h => ht (.inl h.symm)
    have h₂ : y ∉ M := fun h => hm y h (.inl rfl)
    have h₃ : ¬ Reach nb (U \ {y}) y t := fun h => ht (.inr h)
    have h₄ : marks nb M (U \ {y}) y = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun m hmM h => hm m hmM (.inr h)
    rw [stepValue, ite_eq_right h₁, ite_eq_right h₂, potential, ite_eq_right h₃, ite_eq_left h₄,
      potential_diff ht hm]
  -- two parts with a common marked leaf are the same
  have hcommon : ∀ y z m, y ∈ nb x → y ∈ U → z ∈ nb x → z ∈ U → m ∈ M → Part nb U y m →
      Part nb U z m → Part nb U y t → Part nb U z t := by
    intro y z m hy hyU hz hzU hm hym hzm ht
    have last : ∀ y, y ∈ U → y ≠ m → Part nb U y m →
        ∃ w, m ∈ nb w ∧ w ∈ U ∧ (w = y ∨ Reach nb U y w) := by
      intro y hyU hne h
      have h := h.resolve_left fun h => hne h.symm
      rcases Relation.TransGen.tail'_iff.mp h with ⟨w, hw, h'⟩
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hw with rfl | hw
      · exact ⟨w, h'.1, hyU, .inl rfl⟩
      · exact ⟨w, h'.1, (Reach.mem hw).1, .inr (Reach.mono Set.sdiff_subset hw)⟩
    by_cases hym' : y = m
    · by_cases hzm' : z = m
      · rw [hzm', ← hym']; exact ht
      · obtain ⟨w, hw, hwU, -⟩ := last z hzU hzm' hzm
        exact absurd (hone m hm _ _ (hym' ▸ hy) hw ▸ hwU) hxU
    · by_cases hzm' : z = m
      · obtain ⟨w, hw, hwU, -⟩ := last y hyU hym' hym
        exact absurd (hone m hm _ _ (hzm' ▸ hz) hw ▸ hwU) hxU
      · obtain ⟨w, hw, hwU, hyw⟩ := last y hyU hym' hym
        obtain ⟨w', hw', -, hzw⟩ := last z hzU hzm' hzm
        obtain rfl := hone m hm _ _ hw hw'
        have hwM : w ∉ M := fun h => by rw [hleaf w h] at hw; simp at hw
        -- from `z` to `w`, back to `y`, and from there to the target
        have h₁ : z = y ∨ Reach nb U z y := by
          rcases hyw with rfl | hyw
          · exact hzw.imp Eq.symm id
          · have hwy := hyw.symm hsymm hleaf hyU hwM
            rcases hzw with rfl | hzw
            · exact .inr hwy
            · exact .inr (hzw.trans hwy)
        rcases h₁ with rfl | h₁
        · exact ht
        · rcases ht with rfl | ht
          · exact h₁.part_of
          · exact Reach.part_of (Relation.TransGen.trans h₁ (ht.mono Set.sdiff_subset))
  have hsub : ∀ y ∈ nb x, y ∈ U → M.filter (Part nb U y) ⊆ marks nb M U x := fun y hy hyU m hm => by
    simp only [marks, Finset.mem_filter] at hm ⊢; exact ⟨hm.1, hm.2.reach hy hyU⟩
  have hpow : ∀ {i j : ℕ}, i ≤ j → (1 / 2 : ℝ) ^ j ≤ (1 / 2) ^ i := fun h =>
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  -- the target can be reached through `y` but not through `z`
  have half : ∀ y z, y ∈ nb x → y ∈ U → z ∈ nb x → z ∈ U → Reach nb U x t →
      Part nb U y t → ¬ Part nb U z t →
      2 * potential nb M t (x :: st) U ≤
        stepValue nb M t (x :: st) U y + stepValue nb M t (x :: st) U z := by
    intro y z hy hyU hz hzU hr hyt hzt
    have hP : potential nb M t (x :: st) U = (1 / 2) ^ (marks nb M U x).card := by
      rw [potential, ite_eq_left hr]
    have hy' := v₁ y hyU hyt
    by_cases hm : ∀ m ∈ M, ¬ Part nb U z m
    · rw [v₂ z hzt hm]
      have := hpow (Finset.card_le_card (hsub y hy hyU))
      rw [hP]; linarith
    · push Not at hm
      obtain ⟨m, hmM, hzm⟩ := hm
      have hlt : (M.filter (Part nb U y)).card + 1 ≤ (marks nb M U x).card := by
        rw [Nat.succ_le_iff]
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset (hsub y hy hyU)).mpr
          ⟨m, ?_, ?_⟩)
        · simp only [marks, Finset.mem_filter]; exact ⟨hmM, hzm.reach hz hzU⟩
        · simp only [Finset.mem_filter, not_and]
          exact fun _ hym => hzt (hcommon y z m hy hyU hz hzU hmM hym hzm hyt)
      have h₁ := hpow hlt
      have h₂ := stepValue_nonneg (nb := nb) (M := M) (t := t) (x :: st) U z
      rw [pow_succ] at h₁
      rw [hP]; linarith
  by_cases hr : Reach nb U x t
  · obtain ⟨y, hy, hyU, hyt⟩ := hr.exists_part
    by_cases hat : Part nb U a t
    · by_cases hbt : Part nb U b t
      · have hP : potential nb M t (x :: st) U = (1 / 2) ^ (marks nb M U x).card := by
          rw [potential, ite_eq_left hr]
        have h₁ := (hpow (Finset.card_le_card (hsub a ha haU))).trans (v₁ a haU hat)
        have h₂ := (hpow (Finset.card_le_card (hsub b hb hbU))).trans (v₁ b hbU hbt)
        rw [hP]; linarith
      · exact half a b ha haU hb hbU hr hat hbt
    · have hbt : Part nb U b t := by
        rcases hab y hy hyU with rfl | rfl
        · exact absurd hyt hat
        · exact hyt
      rw [add_comm]
      exact half b a hb hbU ha haU hr hbt hat
  · by_cases hm : marks nb M U x = ∅
    · have h : ∀ y ∈ nb x, y ∈ U →
          stepValue nb M t (x :: st) U y = potential nb M t (x :: st) U := fun y hy hyU =>
        v₂ y (fun h => hr (h.reach hy hyU)) fun m hmM h =>
          absurd (h.reach hy hyU) (Finset.filter_eq_empty_iff.mp hm hmM)
      rw [h a ha haU, h b hb hbU]; linarith
    · have hP : potential nb M t (x :: st) U = 0 := by
        rw [potential, ite_eq_right hr, ite_eq_right hm]
      have h₁ := stepValue_nonneg (nb := nb) (M := M) (t := t) (x :: st) U a
      have h₂ := stepValue_nonneg (nb := nb) (M := M) (t := t) (x :: st) U b
      rw [hP]; linarith

end FatalVertices
