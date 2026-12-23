import Mathlib

/-!
# Blocks of consecutive forks

If `c ≤ D ≤ M c`, then `D` forks can be divided into `c` nonempty blocks of consecutive forks, so
that no block has more than `M` forks. A block is represented by its first fork.
-/

open scoped Classical

namespace FatalVertices

/-- `ρ` maps every fork to the first fork of its block. There are `c` blocks with at most `M` forks
each. -/
structure Blocks (D c M : ℕ) where
  rep : Fin D → Fin D
  mono : Monotone rep
  idem : ∀ i, rep (rep i) = rep i
  card_eq : (Finset.univ.filter fun i => rep i = i).card = c
  card_le : ∀ j, (Finset.univ.filter fun i => rep i = j).card ≤ M

theorem exists_blocks {c D M : ℕ} (hc : 0 < c) (h₁ : c ≤ D) (h₂ : D ≤ M * c) :
    Nonempty (Blocks D c M) := by
  have hD : 0 < D := by omega
  -- the number of the block
  let blk : Fin D → ℕ := fun i => i * c / D
  have hblk : ∀ i j, blk i = j ↔ j * D ≤ i * c ∧ i * c < (j + 1) * D := by
    intro i j
    constructor
    · rintro rfl
      exact ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self _)⟩
    · rintro ⟨h, h'⟩
      exact Nat.div_eq_of_lt_le h h'
  have hmono : Monotone blk := fun i j h => Nat.div_le_div_right (Nat.mul_le_mul_right _ h)
  have hlt : ∀ i, blk i < c := by
    intro i
    rw [Nat.div_lt_iff_lt_mul hD, mul_comm c D]
    exact Nat.mul_lt_mul_of_pos_right i.isLt hc
  have hsurj : ∀ j < c, ∃ i, blk i = j := by
    intro j hj
    have h₃ := Nat.div_add_mod (j * D + c - 1) c
    have h₄ := Nat.mod_lt (j * D + c - 1) hc
    have h₅ : (j + 1) * D ≤ c * D := Nat.mul_le_mul_right _ hj
    rw [add_mul, one_mul] at h₅
    set q := (j * D + c - 1) / c with hq
    have h₆ : q * c = c * q := mul_comm _ _
    have h₇ : q < D := by
      by_contra hcon
      have : c * D ≤ c * q := Nat.mul_le_mul_left _ (not_lt.mp hcon)
      omega
    refine ⟨⟨q, h₇⟩, (hblk _ _).mpr ⟨?_, ?_⟩⟩
    · simp only; omega
    · simp only [add_mul, one_mul]; omega
  -- the first fork of the block
  have hne : ∀ i, (Finset.univ.filter fun j => blk j = blk i).Nonempty := fun i => ⟨i, by simp⟩
  let rep : Fin D → Fin D := fun i => (Finset.univ.filter fun j => blk j = blk i).min' (hne i)
  have hrep : ∀ i, blk (rep i) = blk i := fun i => by
    simpa using Finset.min'_mem _ (hne i)
  have hle : ∀ i j, blk j = blk i → rep i ≤ j := fun i j h => Finset.min'_le _ _ (by simp [h])
  have hcongr : ∀ i j, blk i = blk j → rep i = rep j := by
    intro i j h
    simp only [rep, h]
  have hrep' : ∀ i j, rep i = rep j ↔ blk i = blk j := fun i j =>
    ⟨fun h => by rw [← hrep i, h, hrep], hcongr i j⟩
  refine ⟨⟨rep, ?_, fun i => hcongr _ _ (hrep i), ?_, ?_⟩⟩
  · intro i j hij
    rcases (hmono hij).eq_or_lt with h | h
    · exact (hcongr i j h).le
    · refine (hle i i rfl).trans ?_
      by_contra hcon
      have := hmono (not_le.mp hcon).le
      rw [hrep] at this
      omega
  · rw [← Finset.card_range c]
    refine Finset.card_bij (fun i _ => blk i) (fun i _ => by simpa using hlt i) ?_ ?_
    · intro i hi j hj h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      rw [← hi, ← hj]; exact hcongr i j h
    · intro j hj
      obtain ⟨i, hi⟩ := hsurj j (by simpa using hj)
      exact ⟨rep i, by simpa using hcongr _ _ (hrep i), (hrep i).trans hi⟩
  · intro j
    by_cases hj : ∃ i, rep i = j
    swap
    · have : (Finset.univ.filter fun i => rep i = j) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; exact fun i _ h => hj ⟨i, h⟩
      rw [this]; simp
    · obtain ⟨i₀, rfl⟩ := hj
      -- the block lies in an interval of length `M`
      rw [← Finset.card_map Fin.valEmbedding]
      have hsub : (Finset.univ.filter fun i => rep i = rep i₀).map Fin.valEmbedding ⊆
          Finset.Ico (rep i₀ : ℕ) (rep i₀ + M) := by
        intro x hx
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.valEmbedding_apply] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        rw [Finset.mem_Ico]
        have h₃ : blk i = blk i₀ := (hrep' i i₀).mp hi
        refine ⟨Fin.le_def.mp (hle i₀ i h₃), ?_⟩
        have h₄ := ((hblk i (blk i₀)).mp h₃).2
        have h₅ := ((hblk (rep i₀) (blk i₀)).mp (hrep i₀)).1
        rw [add_mul, one_mul] at h₄
        by_contra hcon
        have h₆ : ((rep i₀ : ℕ) + M) * c ≤ i * c := Nat.mul_le_mul_right _ (not_lt.mp hcon)
        rw [add_mul] at h₆
        omega
      exact (Finset.card_le_card hsub).trans (by simp)

end FatalVertices
