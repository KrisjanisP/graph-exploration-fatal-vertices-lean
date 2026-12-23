import FatalVertices.Merge

/-!
# The average over the random corridors

We count the triples of bits, lengths and labellings with which a deterministic strategy
passes all forks. The main result, `card_passes_le`, says that their fraction is at most
`2^{-D} + P (2 L - 1) / L ^ 2`, where `P` is the number of the pairs of forks in the same
block.
-/

open scoped Classical
open Finset

namespace FatalVertices

/-! ### Pairs of lengths -/

/-- A set of pairs in which no two pairs are opposite to each other has at most `2 L - 1`
elements, because the sum of the coordinates is injective on it. -/
theorem card_le_of_not_opposite {L : ℕ} (Z : Finset (Fin L × Fin L))
    (h : ∀ z ∈ Z, ∀ z' ∈ Z, ¬(z.1 < z'.1 ∧ z'.2 < z.2)) : Z.card ≤ 2 * L - 1 := by
  rw [← card_range (2 * L - 1)]
  refine card_le_card_of_injOn (fun z => (z.1 : ℕ) + z.2) ?_ ?_
  · intro z _
    have := z.1.isLt; have := z.2.isLt
    simp only [coe_range, Set.mem_Iio]
    omega
  · intro z hz z' hz' e
    simp only at e
    have h₁ := h z hz z' hz'
    have h₂ := h z' hz' z hz
    simp only [Fin.lt_def] at h₁ h₂
    have : (z.1 : ℕ) = z'.1 ∧ (z.2 : ℕ) = z'.2 := by omega
    exact Prod.ext (Fin.ext this.1) (Fin.ext this.2)

section Update

variable {D L : ℕ}

/-- The lengths `ℓ`, where the lengths at two places are replaced. -/
def upd (ℓ : Fin D → Bool → Fin L) (p q : Fin D × Bool) (z : Fin L × Fin L) :
    Fin D → Bool → Fin L :=
  fun i a => if (i, a) = p then z.1 else if (i, a) = q then z.2 else ℓ i a

/-- If at most `m` pairs of lengths at two fixed places have a property for all values of the
other lengths, then the fraction of the lengths with this property is at most `m / L ^ 2`. -/
theorem card_lengths_le {p q : Fin D × Bool} (hpq : p ≠ q) (Q : (Fin D → Bool → Fin L) → Prop)
    (m : ℕ) (h : ∀ ℓ, (univ.filter fun z => Q (upd ℓ p q z)).card ≤ m) :
    L ^ 2 * (univ.filter Q).card ≤ m * Fintype.card (Fin D → Bool → Fin L) := by
  -- exchange the lengths at the two places with an independent pair
  let e : (Fin D → Bool → Fin L) × (Fin L × Fin L) → (Fin D → Bool → Fin L) × (Fin L × Fin L) :=
    fun x => (upd x.1 p q x.2, (x.1 p.1 p.2, x.1 q.1 q.2))
  have he : Function.Involutive e := by
    rintro ⟨ℓ, z⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i a
      simp only [e, upd]
      split_ifs with h₁ h₂
      · rw [← h₁]
      · rw [← h₂]
      · rfl
    · simp [e, upd]
    · simp [e, upd, hpq.symm]
  have h₁ : ∑ x : (Fin D → Bool → Fin L) × (Fin L × Fin L), (if Q (e x).1 then 1 else 0) =
      ∑ x : (Fin D → Bool → Fin L) × (Fin L × Fin L), (if Q x.1 then 1 else 0) :=
    Equiv.sum_comp he.toPerm (fun x => if Q x.1 then 1 else 0)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h₁
  simp only [e] at h₁
  rw [card_filter, mul_sum]
  calc ∑ ℓ, L ^ 2 * (if Q ℓ then 1 else 0)
      = ∑ ℓ, ∑ z, (if Q (upd ℓ p q z) then 1 else 0) := by
        rw [h₁]
        refine sum_congr rfl fun ℓ _ => ?_
        by_cases hQ : Q ℓ <;> simp [hQ, sq]
    _ ≤ ∑ _ℓ : Fin D → Bool → Fin L, m := sum_le_sum fun ℓ _ => by
        rw [← card_filter]; exact h ℓ
    _ = m * Fintype.card (Fin D → Bool → Fin L) := by simp [mul_comm]

end Update

variable {D L : ℕ}

/-- Lemma 3.2 for two corridors: with fixed bits and labels, the walker reads the last rows of
two wrong corridors for a fraction of at most `(2 L - 1) / L ^ 2` of all lengths. -/
theorem card_repeats_le {β : Fin D → Bool} {ρ : Fin D → Fin D} (τ : Policy (Pos D L))
    {i₁ i₂ : Fin D} (hne : i₁ ≠ i₂) (hρ₁ : ∀ i, ρ i = i₁ ↔ i = i₁) (hρ₂ : ∀ i, ρ i = i₂ ↔ i = i₂) :
    L ^ 2 * (univ.filter fun ℓ : Fin D → Bool → Fin L => Repeats β ℓ ρ τ i₁ i₂).card ≤
      (2 * L - 1) * Fintype.card (Fin D → Bool → Fin L) := by
  have hpq : (i₁, !β i₁) ≠ (i₂, !β i₂) := fun h => hne (Prod.ext_iff.mp h).1
  refine card_lengths_le hpq _ _ fun ℓ => card_le_of_not_opposite _ fun z hz z' hz' h => ?_
  simp only [mem_filter, mem_univ, true_and] at hz hz'
  refine hz.not_opposite hρ₁ hρ₂ ?_ ?_ ?_ hz'
  · intro i a h₁ h₂
    simp only [upd, Prod.mk.injEq, h₁, h₂, ite_false]
  · simpa [upd] using h.1
  · simpa [upd, hpq.symm, Ne.symm hne] using h.2

/-! ### The random instance -/

variable {X : Type*} [Fintype X] {s₀ t₀ : X}

/-- The bits, the lengths and the labels. -/
abbrev Sample (D L : ℕ) {X : Type*} (s₀ t₀ : X) :=
  (Fin D → Bool) × (Fin D → Bool → Fin L) × Labelling D L s₀ t₀

/-- Lemma 3.1, averaged: with separate fatal vertices a strategy passes all forks in at most
one of `2 ^ D` cases. -/
theorem card_passes_separate (σ : Policy X) :
    2 ^ D * (univ.filter fun ω : Sample D L s₀ t₀ =>
      Passes ω.1 ω.2.1 id (pull ω.2.2.1 σ)).card ≤ Fintype.card (Sample D L s₀ t₀) := by
  rw [card_filter, Fintype.sum_prod_type_right]
  have h : ∀ y : (Fin D → Bool → Fin L) × Labelling D L s₀ t₀,
      ∑ β : Fin D → Bool, (if Passes β y.1 id (pull y.2.1 σ) then 1 else 0) ≤ 1 := by
    intro y
    rw [← card_filter, card_le_one]
    intro β hβ β' hβ'
    exact Passes.unique (by simpa using hβ) (by simpa using hβ')
  calc 2 ^ D * ∑ y : (Fin D → Bool → Fin L) × Labelling D L s₀ t₀, ∑ β : Fin D → Bool,
        (if Passes β y.1 id (pull y.2.1 σ) then 1 else 0)
      ≤ 2 ^ D * ∑ _y : (Fin D → Bool → Fin L) × Labelling D L s₀ t₀, 1 :=
        Nat.mul_le_mul_left _ (sum_le_sum fun y _ => h y)
    _ = Fintype.card (Sample D L s₀ t₀) := by simp [Sample, Fintype.card_prod]

/-- Lemma 3.2 for two corridors, averaged over all bits and labels. -/
theorem card_repeats_sample_le {ρ : Fin D → Fin D} (σ : Policy X) {i₁ i₂ : Fin D}
    (hne : i₁ ≠ i₂) (hρ₁ : ∀ i, ρ i = i₁ ↔ i = i₁) (hρ₂ : ∀ i, ρ i = i₂ ↔ i = i₂) :
    L ^ 2 * (univ.filter fun ω : Sample D L s₀ t₀ =>
      Repeats ω.1 ω.2.1 ρ (pull ω.2.2.1 σ) i₁ i₂).card ≤
      (2 * L - 1) * Fintype.card (Sample D L s₀ t₀) := by
  rw [card_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type_right]
  calc L ^ 2 * ∑ β : Fin D → Bool, ∑ f : Labelling D L s₀ t₀, ∑ ℓ : Fin D → Bool → Fin L,
        (if Repeats β ℓ ρ (pull f.1 σ) i₁ i₂ then 1 else 0)
      = ∑ β : Fin D → Bool, ∑ f : Labelling D L s₀ t₀, L ^ 2 * ∑ ℓ : Fin D → Bool → Fin L,
        (if Repeats β ℓ ρ (pull f.1 σ) i₁ i₂ then 1 else 0) := by simp only [mul_sum]
    _ ≤ ∑ _β : Fin D → Bool, ∑ _f : Labelling D L s₀ t₀,
        (2 * L - 1) * Fintype.card (Fin D → Bool → Fin L) :=
        sum_le_sum fun β _ => sum_le_sum fun f _ => by
          rw [← card_filter]; exact card_repeats_le _ hne hρ₁ hρ₂
    _ = (2 * L - 1) * Fintype.card (Sample D L s₀ t₀) := by
        simp only [sum_const, card_univ, smul_eq_mul, Sample, Fintype.card_prod]
        ring

/-- The wrong corridors at the forks `i` with `rep i ∈ S` lead to the common fatal vertex at the
fork `rep i`, and the other ones have their own fatal vertices. -/
def mergeAll (rep : Fin D → Fin D) (S : Finset (Fin D)) : Fin D → Fin D :=
  fun i => if rep i ∈ S then rep i else i

/-- The pairs of forks in the same block. -/
def pairs (rep : Fin D → Fin D) (S : Finset (Fin D)) : Finset (Fin D × Fin D) :=
  univ.filter fun p => p.1 < p.2 ∧ rep p.1 = rep p.2 ∧ rep p.1 ∈ S

/-- One more block: either there is no block with the first fork `j`, or the wrong corridors of this
block `J` are led to the fatal vertex at `j`. -/
theorem mergeAll_insert (rep : Fin D → Fin D) (hrep : ∀ i, rep (rep i) = rep i)
    {S : Finset (Fin D)} {j : Fin D} (hj : j ∉ S) :
    mergeAll rep (insert j S) = mergeAll rep S ∧ pairs rep (insert j S) = pairs rep S ∨
    ∃ J : Finset (Fin D), j ∈ J ∧ (∀ i ∈ J, mergeAll rep S i = i) ∧
      (∀ i ∉ J, mergeAll rep S i ∉ J) ∧ mergeAll rep (insert j S) = merge (mergeAll rep S) J j ∧
      ∀ i, i ∈ J ↔ rep i = j := by
  by_cases hjj : rep j = j
  swap
  · -- there is no such block
    have : ∀ i, rep i ≠ j := fun i h => hjj (by rw [← h, hrep])
    refine .inl ⟨?_, ?_⟩
    · funext i; simp [mergeAll, this i]
    · ext p; simp [pairs, this p.1]
  have memJ : ∀ i, i ∈ univ.filter (fun i => rep i = j) ↔ rep i = j := fun i => by simp
  refine .inr ⟨univ.filter fun i => rep i = j, (memJ j).mpr hjj, fun i hi => ?_, fun i hi => ?_, ?_,
    memJ⟩
  · simp [mergeAll, (memJ i).mp hi, hj]
  · rw [memJ] at hi ⊢
    unfold mergeAll
    split_ifs
    · rwa [hrep]
    · exact hi
  · funext i
    by_cases h : rep i = j
    · simp [mergeAll, merge, h]
    · simp [mergeAll, merge, h]

/-- We merge the blocks one after another. -/
theorem card_passes_mergeAll (rep : Fin D → Fin D) (hrep : ∀ i, rep (rep i) = rep i)
    (σ : Policy X) (S : Finset (Fin D)) :
    L ^ 2 * (univ.filter fun ω : Sample D L s₀ t₀ =>
        Passes ω.1 ω.2.1 (mergeAll rep S) (pull ω.2.2.1 σ)).card ≤
      L ^ 2 * (univ.filter fun ω : Sample D L s₀ t₀ =>
        Passes ω.1 ω.2.1 id (pull ω.2.2.1 σ)).card +
      (pairs rep S).card * ((2 * L - 1) * Fintype.card (Sample D L s₀ t₀)) := by
  induction S using Finset.induction_on with
  | empty =>
      have : mergeAll rep ∅ = id := by funext i; simp [mergeAll]
      rw [this]; exact Nat.le_add_right _ _
  | @insert j S hj ih =>
    rcases mergeAll_insert rep hrep hj with ⟨h₁, h₂⟩ | ⟨J, hjJ, hJ, hJ', hm, memJ⟩
    · rw [h₁, h₂]; exact ih
    have hfix : ∀ i ∈ J, ∀ i', mergeAll rep S i' = i ↔ i' = i := by
      intro i hi i'
      constructor
      · intro h
        by_contra hne
        by_cases c : i' ∈ J
        · exact hne ((hJ i' c).symm.trans h)
        · exact hJ' i' c (h ▸ hi)
      · rintro rfl; exact hJ i' hi
    -- one merging step for fixed bits and lengths, summed up
    have step : (univ.filter fun ω : Sample D L s₀ t₀ =>
          Passes ω.1 ω.2.1 (mergeAll rep (insert j S)) (pull ω.2.2.1 σ)).card ≤
        (univ.filter fun ω : Sample D L s₀ t₀ =>
          Passes ω.1 ω.2.1 (mergeAll rep S) (pull ω.2.2.1 σ) ∨
          ∃ i ∈ J, ∃ i' ∈ J, i ≠ i' ∧
            Repeats ω.1 ω.2.1 (mergeAll rep S) (pull ω.2.2.1 σ) i i').card := by
      simp only [card_filter, Fintype.sum_prod_type]
      refine sum_le_sum fun β _ => sum_le_sum fun ℓ _ => ?_
      rw [← card_filter, ← card_filter, hm]
      exact card_passes_merge hJ hJ' hjJ σ
    -- the pairs of the new block
    let N : Finset (Fin D × Fin D) := univ.filter fun p => p.1 < p.2 ∧ p.1 ∈ J ∧ p.2 ∈ J
    have hN : (pairs rep (insert j S)).card = (pairs rep S).card + N.card := by
      rw [← card_union_of_disjoint]
      · congr 1
        ext p
        simp only [pairs, N, mem_filter, mem_univ, true_and, mem_insert, mem_union, memJ]
        constructor
        · rintro ⟨h₁, h₂, h₃ | h₃⟩
          · exact .inr ⟨h₁, h₃, h₂ ▸ h₃⟩
          · exact .inl ⟨h₁, h₂, h₃⟩
        · rintro (⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩)
          · exact ⟨h₁, h₂, .inr h₃⟩
          · exact ⟨h₁, h₂.trans h₃.symm, .inl h₂⟩
      · rw [Finset.disjoint_left]
        intro p hp hp'
        simp only [pairs, N, mem_filter, mem_univ, true_and, memJ] at hp hp'
        exact hj (hp'.2.1 ▸ hp.2.2)
    have hunion : (univ.filter fun ω : Sample D L s₀ t₀ =>
          Passes ω.1 ω.2.1 (mergeAll rep S) (pull ω.2.2.1 σ) ∨
          ∃ i ∈ J, ∃ i' ∈ J, i ≠ i' ∧
            Repeats ω.1 ω.2.1 (mergeAll rep S) (pull ω.2.2.1 σ) i i') ⊆
        (univ.filter fun ω : Sample D L s₀ t₀ =>
          Passes ω.1 ω.2.1 (mergeAll rep S) (pull ω.2.2.1 σ)) ∪
        N.biUnion fun p => univ.filter fun ω : Sample D L s₀ t₀ =>
          Repeats ω.1 ω.2.1 (mergeAll rep S) (pull ω.2.2.1 σ) p.1 p.2 := by
      intro ω hω
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_biUnion] at hω ⊢
      rcases hω with hω | ⟨i, hi, i', hi', hne, h⟩
      · exact .inl hω
      · right
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact ⟨(i, i'), by simp [N, hlt, hi, hi'], h⟩
        · exact ⟨(i', i), by simp [N, hlt, hi, hi'], h.symm⟩
    have hrepeats : L ^ 2 * ∑ p ∈ N, (univ.filter fun ω : Sample D L s₀ t₀ =>
          Repeats ω.1 ω.2.1 (mergeAll rep S) (pull ω.2.2.1 σ) p.1 p.2).card ≤
        N.card * ((2 * L - 1) * Fintype.card (Sample D L s₀ t₀)) := by
      rw [mul_sum, ← smul_eq_mul (a := N.card)]
      refine sum_le_card_nsmul _ _ _ fun p hp => ?_
      simp only [N, mem_filter, mem_univ, true_and] at hp
      exact card_repeats_sample_le σ hp.1.ne (hfix _ hp.2.1) (hfix _ hp.2.2)
    calc _ ≤ L ^ 2 * ((univ.filter fun ω : Sample D L s₀ t₀ =>
            Passes ω.1 ω.2.1 (mergeAll rep S) (pull ω.2.2.1 σ)).card +
          ∑ p ∈ N, (univ.filter fun ω : Sample D L s₀ t₀ =>
            Repeats ω.1 ω.2.1 (mergeAll rep S) (pull ω.2.2.1 σ) p.1 p.2).card) :=
          Nat.mul_le_mul_left _ (step.trans ((card_le_card hunion).trans
            ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))))
      _ ≤ _ := by
          rw [mul_add, hN, add_mul, ← add_assoc]
          exact Nat.add_le_add ih hrepeats

/-- **The upper bound for a deterministic strategy**, averaged over the random instance: it
passes all forks with probability at most `2^{-D} + P (2 L - 1) / L ^ 2`, where `P` is the
number of the pairs of forks in the same block. -/
theorem card_passes_le (hL : 0 < L) (rep : Fin D → Fin D) (hrep : ∀ i, rep (rep i) = rep i)
    (σ : Policy X) :
    ((univ.filter fun ω : Sample D L s₀ t₀ =>
        Passes ω.1 ω.2.1 rep (pull ω.2.2.1 σ)).card : ℝ) ≤
      ((2 ^ D)⁻¹ + (pairs rep univ).card * ((2 * L - 1) / L ^ 2)) *
        Fintype.card (Sample D L s₀ t₀) := by
  have h₁ := card_passes_mergeAll (L := L) (s₀ := s₀) (t₀ := t₀) rep hrep σ univ
  have h₂ := card_passes_separate (D := D) (L := L) (s₀ := s₀) (t₀ := t₀) σ
  have hm : mergeAll rep univ = rep := by funext i; simp [mergeAll]
  rw [hm] at h₁
  have hL' : (0 : ℝ) < L ^ 2 := by positivity
  have h₁' : (L : ℝ) ^ 2 * (univ.filter fun ω : Sample D L s₀ t₀ =>
        Passes ω.1 ω.2.1 rep (pull ω.2.2.1 σ)).card ≤
      L ^ 2 * (univ.filter fun ω : Sample D L s₀ t₀ =>
        Passes ω.1 ω.2.1 id (pull ω.2.2.1 σ)).card +
      (pairs rep univ).card * ((2 * L - 1) * Fintype.card (Sample D L s₀ t₀)) := by
    have := (Nat.cast_le (α := ℝ)).mpr h₁
    push_cast [Nat.cast_sub (show 1 ≤ 2 * L by omega)] at this
    exact this
  have h₂' : (2 : ℝ) ^ D * (univ.filter fun ω : Sample D L s₀ t₀ =>
        Passes ω.1 ω.2.1 id (pull ω.2.2.1 σ)).card ≤ Fintype.card (Sample D L s₀ t₀) := by
    exact_mod_cast h₂
  have h₃ : ((univ.filter fun ω : Sample D L s₀ t₀ =>
        Passes ω.1 ω.2.1 id (pull ω.2.2.1 σ)).card : ℝ) ≤
      (2 ^ D)⁻¹ * Fintype.card (Sample D L s₀ t₀) := by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]; exact h₂'
  have h₄ : ((univ.filter fun ω : Sample D L s₀ t₀ =>
        Passes ω.1 ω.2.1 rep (pull ω.2.2.1 σ)).card : ℝ) ≤
      (univ.filter fun ω : Sample D L s₀ t₀ =>
        Passes ω.1 ω.2.1 id (pull ω.2.2.1 σ)).card +
      (pairs rep univ).card * ((2 * L - 1) / L ^ 2) * Fintype.card (Sample D L s₀ t₀) := by
    rw [← mul_le_mul_iff_right₀ hL']
    refine h₁'.trans (le_of_eq ?_)
    field_simp
  rw [add_mul]
  linarith

end FatalVertices
