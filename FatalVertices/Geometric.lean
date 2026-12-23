import FatalVertices.Routes

/-!
# Biased lengths (Lemma A.2)

All correct corridors get the maximum length, and the lengths of the wrong corridors are chosen
independently from a distribution `p` with `p x = λ p (x + 1)`, so that long corridors are more
likely. We count a repeat as a success, and we show that a deterministic strategy succeeds with
probability at most `2 ^ (-D) + λ p 0` (`prob_succeeds_le`).

The proof is the one of Lemma A.2 with one difference: the potential takes all `D` forks into
account at once, also if they belong to different blocks. So we do not need the product over the
blocks.
-/

open scoped Classical
open Finset

namespace FatalVertices

namespace Shape

variable {D L : ℕ} {ω ω₀ : Shape D L} {H H' : List (Pos D L)} {p : ℕ → ℝ} {lam : ℝ}

/-! ### Probabilities -/

/-- The probability of a set of shapes, if the bits are fair, the lengths have the distribution
`p`, and all of them are independent. -/
noncomputable def prob (p : ℕ → ℝ) (S : Shape D L → Prop) : ℝ :=
  ∑ ω : Shape D L, if S ω then ∏ i, p (ω i).2 / 2 else 0

/-- What we need to know about the distribution. -/
structure Weights (p : ℕ → ℝ) (lam : ℝ) (D L : ℕ) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  total : ∑ x : Fin L, p x = 1
  step : ∀ x, x + 1 < L → p x = lam * p (x + 1)
  last : p (L - 1) = 1 - lam + lam * p 0
  lam_nonneg : 0 ≤ lam
  lam_le : lam ≤ 1
  half : 1 - lam ≤ 2 * (1 / 2) ^ D

/-- The bits and lengths at different forks are independent. -/
theorem prob_pi (g : Fin D → Bool × Fin L → Prop) : prob p (fun ω => ∀ i, g i (ω i)) =
    ∏ i, ∑ y : Bool × Fin L, if g i y then p y.2 / 2 else 0 := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun ω _ => ?_
  rw [Finset.prod_ite_zero]
  simp

theorem weight_nonneg (hw : Weights p lam D L) (ω : Shape D L) : 0 ≤ ∏ i, p (ω i).2 / 2 :=
  prod_nonneg fun i _ => div_nonneg (hw.nonneg _) (by norm_num)

theorem prob_mono (hw : Weights p lam D L) {S T : Shape D L → Prop} (h : ∀ ω, S ω → T ω) :
    prob p S ≤ prob p T := by
  refine sum_le_sum fun ω _ => ?_
  have := weight_nonneg hw ω
  by_cases hS : S ω
  · simp [hS, h ω hS]
  · simp only [hS, ite_false]
    split_ifs
    exacts [this, le_rfl]

theorem prob_add_le (hw : Weights p lam D L) {S S' T : Shape D L → Prop} (h : ∀ ω, S ω → T ω)
    (h' : ∀ ω, S' ω → T ω) (hd : ∀ ω, S ω → ¬ S' ω) : prob p S + prob p S' ≤ prob p T := by
  rw [prob, prob, ← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  have := weight_nonneg hw ω
  by_cases hS : S ω
  · simp [hS, h ω hS, hd ω hS]
  · by_cases hS' : S' ω
    · simp [hS, hS', h' ω hS']
    · simp only [hS, hS', ite_false, add_zero]
      split_ifs
      exacts [this, le_rfl]

theorem sum_half (hw : Weights p lam D L) : ∑ y : Bool × Fin L, p y.2 / 2 = 1 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← sum_div, hw.total]; norm_num

theorem prob_true (hw : Weights p lam D L) : prob p (fun _ : Shape D L => True) = 1 := by
  have := prob_pi (D := D) (L := L) (p := p) fun _ _ => True
  simp only [implies_true, ite_true, sum_half hw, prod_const_one] at this
  exact this

/-! ### The probability that the label of the fatal vertex has not been seen -/

/-- The probability that the last row of the wrong corridor at the fork `i` does not occur on the
route. -/
noncomputable def unseen (p : ℕ → ℝ) (H : List (Pos D L)) (i : Fin D) : ℝ :=
  ∑ y : Bool × Fin L, if .cor i (!y.1) y.2.castSucc ∉ H then p y.2 / 2 else 0

/-- The same probability, where the first vertex of every corridor counts as visited. -/
noncomputable def unseen' (p : ℕ → ℝ) (H : List (Pos D L)) (i : Fin D) : ℝ :=
  ∑ y : Bool × Fin L, if (y.2 : ℕ) ≠ 0 ∧ .cor i (!y.1) y.2.castSucc ∉ H then p y.2 / 2 else 0

theorem unseen'_nonneg (hw : Weights p lam D L) (i : Fin D) : 0 ≤ unseen' p H i :=
  sum_nonneg fun y _ => by
    have := hw.nonneg y.2
    split_ifs <;> positivity

theorem unseen'_le (hw : Weights p lam D L) (i : Fin D) : unseen' p H i ≤ unseen p H i :=
  sum_le_sum fun y _ => by
    have := hw.nonneg y.2
    by_cases h : .cor i (!y.1) y.2.castSucc ∉ H
    · simp only [h, not_false_eq_true, and_true, ite_true]; split_ifs <;> linarith
    · simp [h]

theorem unseen_eq_one (hw : Weights p lam D L) {i : Fin D} (h : ∀ a k, Pos.cor i a k ∉ H) :
    unseen p H i = 1 := by
  simp only [unseen, h, not_false_eq_true, ite_true, sum_half hw]

theorem unseen'_congr {i : Fin D}
    (h : ∀ a (k : Fin (L + 1)), (k : ℕ) ≠ 0 → (k : ℕ) < L → (.cor i a k ∈ H ↔ .cor i a k ∈ H')) :
    unseen' p H i = unseen' p H' i := by
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : (y.2 : ℕ) = 0
  · simp [hy]
  · simp only [h _ y.2.castSucc (by simpa using hy) (by simp)]

/-- A new vertex in a corridor. -/
theorem unseen'_cons {i : Fin D} {a : Bool} {k : Fin (L + 1)} (h₀ : (k : ℕ) ≠ 0) (hL : (k : ℕ) < L)
    (hk : .cor i a k ∉ H) :
    unseen' p (.cor i a k :: H) i = unseen' p H i - p k / 2 := by
  have h₁ : p k / 2 = ∑ y : Bool × Fin L, if y = (!a, ⟨k, hL⟩) then p y.2 / 2 else 0 := by
    rw [sum_ite_eq']; simp
  rw [h₁, unseen', unseen', ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : y = (!a, ⟨k, hL⟩)
  · subst hy
    have : (Fin.castSucc ⟨k, hL⟩ : Fin (L + 1)) = k := Fin.ext rfl
    simp [this, hk, h₀]
  · have : Pos.cor i (!y.1) y.2.castSucc ≠ .cor i a k := by
      intro h
      obtain ⟨-, h₂, h₃⟩ := Pos.cor.inj h
      refine hy (Prod.ext (by simp [← h₂]) (Fin.ext ?_))
      have := congrArg Fin.val h₃
      simpa using this
    simp [this, hy]

theorem unseen'_fresh (hw : Weights p lam D L) (hL : 0 < L) {i : Fin D}
    (h : ∀ a k, Pos.cor i a k ∉ H) : unseen' p H i = 1 - p 0 := by
  have h₁ : ∑ x : Fin L, (if (x : ℕ) ≠ 0 then p x / 2 else 0) = (1 - p 0) / 2 := by
    have : ∀ x : Fin L, (if (x : ℕ) ≠ 0 then p x / 2 else 0) =
        p x / 2 - if x = ⟨0, hL⟩ then p x / 2 else 0 := by
      intro x
      by_cases hx : (x : ℕ) = 0
      · simp [hx, Fin.ext_iff]
      · simp [hx, Fin.ext_iff]
    simp only [this, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, ← sum_div, hw.total]
    ring
  simp only [unseen', h, not_false_eq_true, and_true]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, h₁]
  ring

/-- If the walker has been in the whole corridor `a`, then only the other one can be the wrong
corridor whose last row has not been seen. -/
theorem unseen'_le_half (hw : Weights p lam D L) {i : Fin D} {a : Bool}
    (h : ∀ k : Fin (L + 1), (k : ℕ) < L → .cor i a k ∈ H) : unseen' p H i ≤ 1 / 2 := by
  have h₁ : ∀ b : Bool, ∑ x : Fin L,
      (if (x : ℕ) ≠ 0 ∧ .cor i (!b) x.castSucc ∉ H then p x / 2 else 0) ≤
        if b = a then 1 / 2 else 0 := by
    intro b
    by_cases hb : b = a
    · rw [ite_eq_left hb, ← hw.total, sum_div]
      refine sum_le_sum fun x _ => ?_
      have := hw.nonneg x
      split_ifs <;> linarith
    · rw [ite_eq_right hb]
      have hb' : (!b) = a := by cases a <;> cases b <;> simp_all
      refine le_of_eq (sum_eq_zero fun x _ => ?_)
      rw [hb']
      simp [h x.castSucc (by simp)]
  rw [unseen', Fintype.sum_prod_type]
  refine (sum_le_sum fun b _ => h₁ b).trans ?_
  simp

/-! ### Captures -/

theorem good_iff {vs : List (Pos D L)} : Good ω.bit ω.len vs ↔
    (∃ i : Fin D, (i : ℕ) + 1 = D ∧ ω.goal i ∈ vs) ∨
      ∃ i i', i ≠ i' ∧ ω.pre i ∈ vs ∧ ω.pre i' ∈ vs := by
  simp only [Good, preTip_eq, isEnd_iff]
  refine or_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro ⟨p, hp, i, hi, rfl⟩; exact ⟨i, hi, hp⟩
  · rintro ⟨i, hi, hp⟩; exact ⟨_, hp, i, hi, rfl⟩

/-- On the route the walker enters the fatal vertex of a wrong corridor, and before that it has
not succeeded. -/
def Captured : List (Pos D L) → Shape D L → Prop
  | [], _ => False
  | v :: H, ω => Captured H ω ∨
      ((∀ (i : Fin D) a, (i : ℕ) + 1 = D → .cor i a (Fin.last L) ∉ H) ∧
        ∃ i, v = ω.trap i ∧ ∀ j ≠ i, ω.pre j ∉ H)

theorem Captured.trap_mem (h : Captured H ω) : ∃ i, ω.trap i ∈ H := by
  induction H with
  | nil => exact h.elim
  | cons v H ih =>
      rcases h with h | ⟨-, i, rfl, -⟩
      · obtain ⟨i, hi⟩ := ih h; exact ⟨i, List.mem_cons_of_mem _ hi⟩
      · exact ⟨i, by simp⟩

theorem trap_fatal (i : Fin D) : ω.trap i ∈ ω.world.fatal := isFatal_iff.mpr ⟨i, rfl⟩

theorem Captured.not_good {τ : Policy (Pos D L)} (h : Captured H ω) {vs : List (Pos D L)}
    (hs : vs <:+ H) (hr : ω.world.Run τ .src vs) : ¬ Good ω.bit ω.len vs := by
  induction H with
  | nil => exact h.elim
  | cons v H ih =>
      rcases List.suffix_cons_iff.mp hs with rfl | hs'
      · obtain ⟨i, hi⟩ := h.trap_mem
        exact fun _ => hr.notMem_fatal (fun h => h) _ hi (trap_fatal i)
      · rcases h with h | ⟨hend, i, -, hi⟩
        · exact ih h hs'
        · rw [good_iff]
          rintro (⟨j, hj, hm⟩ | ⟨j, j', hne, hm, hm'⟩)
          · exact hend j _ hj (hs'.subset hm)
          · by_cases hj : j = i
            · exact hi j' (fun h => hne (hj.trans h.symm)) (hs'.subset hm')
            · exact hi j hj (hs'.subset hm)

theorem Route.pre_mem (h : ω₀.Route H) {i : Fin D} (ht : ω.trap i ∈ H) : ω.pre i ∈ H :=
  h.seg ht _ (Fin.le_def.mpr (by simp))

/-- The probability that the walker is captured in the next move, and that the label of the
common fatal vertex has not been seen in any other corridor. -/
theorem prob_new {i : Fin D} {a : Bool} {k k' : Fin (L + 1)} (hk : (k' : ℕ) = k + 1) :
    prob p (fun ω : Shape D L => .cor i a k' = ω.trap i ∧ ∀ j ≠ i, ω.pre j ∉ H) =
      p k / 2 * ∏ j ∈ univ.erase i, unseen p H j := by
  have hkL : (k : ℕ) < L := by have := k'.isLt; omega
  let g : Fin D → Bool × Fin L → Prop := fun j y =>
    if j = i then y = (!a, ⟨k, hkL⟩) else .cor j (!y.1) y.2.castSucc ∉ H
  have g₁ : ∀ y, g i y ↔ y = (!a, ⟨k, hkL⟩) := fun y => by simp [g]
  have g₂ : ∀ j ≠ i, ∀ y, g j y ↔ .cor j (!y.1) y.2.castSucc ∉ H := fun j hj y => by simp [g, hj]
  have h₁ : (fun ω : Shape D L => .cor i a k' = ω.trap i ∧ ∀ j ≠ i, ω.pre j ∉ H) =
      fun ω => ∀ j, g j (ω j) := by
    funext ω
    refine propext ⟨fun ⟨h₁, h₂⟩ j => ?_, fun h => ⟨?_, fun j hj => (g₂ j hj _).mp (h j)⟩⟩
    · by_cases hj : j = i
      · subst hj
        obtain ⟨-, h₃, h₄⟩ := Pos.cor.inj h₁
        refine (g₁ _).mpr (Prod.ext (by simp [h₃]) (Fin.ext ?_))
        have := congrArg Fin.val h₄
        rw [Fin.val_succ] at this
        simp only; omega
      · exact (g₂ j hj _).mpr (h₂ j hj)
    · rw [trap, (g₁ _).mp (h i)]
      simp only [Bool.not_not, Pos.cor.injEq, true_and]
      exact Fin.ext (by rw [Fin.val_succ]; exact hk)
  rw [h₁, prob_pi g, ← mul_prod_erase univ _ (mem_univ i)]
  congr 1
  · simp only [g₁]; rw [sum_ite_eq']; simp
  · refine prod_congr rfl fun j hj => ?_
    simp only [g₂ j (ne_of_mem_erase hj), unseen]

theorem prob_captured_mono (hw : Weights p lam D L) (v : Pos D L) :
    prob p (Captured H) ≤ prob p (Captured (v :: H)) :=
  prob_mono hw fun _ h => .inl h

theorem prob_captured_new (hw : Weights p lam D L) (hH : ω₀.Route H) {i : Fin D} {a : Bool}
    {k k' : Fin (L + 1)} (hk : (k' : ℕ) = k + 1) (hv : .cor i a k' ∉ H)
    (hend : ∀ (i : Fin D) a, (i : ℕ) + 1 = D → .cor i a (Fin.last L) ∉ H) :
    prob p (Captured H) + p k / 2 * ∏ j ∈ univ.erase i, unseen p H j ≤
      prob p (Captured (.cor i a k' :: H)) := by
  rw [← prob_new hk]
  refine prob_add_le hw (fun _ h => .inl h) (fun ω h => .inr ⟨hend, i, h⟩) fun ω h h' => ?_
  obtain ⟨j, hj⟩ := h.trap_mem
  by_cases hji : j = i
  · subst hji; exact hv (h'.1 ▸ hj)
  · exact h'.2 j hji (hH.pre_mem hj)

/-! ### The potential -/

/-- The potential of a route on which the walker has passed the forks before `i`. -/
noncomputable def pot (p : ℕ → ℝ) (lam : ℝ) (H : List (Pos D L)) (i : Fin D) : ℝ :=
  (∏ j ∈ Iio i, unseen' p H j) *
    (lam * unseen' p H i + (1 - lam) - (1 / 2) ^ D * 2 ^ (i : ℕ))

/-- The bound for the probability of failure. -/
noncomputable def failure (p : ℕ → ℝ) (lam : ℝ) (D : ℕ) : ℝ := 1 - ((1 / 2) ^ D + lam * p 0)

/-- If the walker has not been behind the fork `i₁`, then the forks behind it do not matter. -/
theorem prod_unseen_ge (hw : Weights p lam D L) {i i₁ : Fin D}
    (h : ∀ j > i₁, ∀ a k, Pos.cor j a k ∉ H) :
    ∏ j ∈ (Iic i₁).erase i, unseen' p H j ≤ ∏ j ∈ univ.erase i, unseen p H j := by
  have h₁ : ∏ j ∈ (Iic i₁).erase i, unseen p H j = ∏ j ∈ univ.erase i, unseen p H j := by
    refine prod_subset (erase_subset_erase _ (subset_univ _)) fun j hj hj' => ?_
    refine unseen_eq_one hw (h j ?_)
    by_contra hc
    exact hj' (mem_erase.mpr ⟨ne_of_mem_erase hj, mem_Iic.mpr (not_lt.mp hc)⟩)
  rw [← h₁]
  exact prod_le_prod₀ (fun j _ => unseen'_nonneg hw j) fun j _ => unseen'_le hw j

/-- The invariant of the walk. -/
def Inv (p : ℕ → ℝ) (lam : ℝ) (ω : Shape D L) (H : List (Pos D L)) : Prop :=
  (∀ i, ω.goal i ∉ H → (∀ j < i, ω.goal j ∈ H) →
    failure p lam D ≤ prob p (Captured H) + pot p lam H i) ∧
  ((∀ i, ω.goal i ∈ H) → failure p lam D ≤ prob p (Captured H))

theorem prod_nonneg' (hw : Weights p lam D L) (s : Finset (Fin D)) :
    0 ≤ ∏ j ∈ s, unseen' p H j := prod_nonneg fun j _ => unseen'_nonneg hw j

/-- One move. -/
theorem Inv.step (hw : Weights p lam D L) {v q : Pos D L} {vs : List (Pos D L)}
    {τ : Policy (Pos D L)} (hr : ω.world.Run τ .src (q :: v :: vs))
    (h : Inv p lam ω (v :: vs)) : Inv p lam ω (q :: v :: vs) := by
  have hL : 0 < L ∨ D = 0 := by
    rcases Nat.eq_zero_or_pos D with h | h
    · exact .inr h
    · exact .inl (by have := (ω ⟨0, h⟩).2.isLt; omega)
  have hR := route_of_run hr.inv.1
  have hstep := hR.step hr
  generalize v :: vs = H at *
  have hcap := prob_captured_mono (H := H) hw q
  -- if the new vertex is not the end of a corridor and does not change the potential
  have same : (∀ i, ω.goal i ∈ q :: H ↔ ω.goal i ∈ H) →
      (∀ i, unseen' p (q :: H) i = unseen' p H i) → Inv p lam ω (q :: H) := by
    intro h₁ h₂
    refine ⟨fun i hi hj => ?_, fun hi => (h.2 fun i => (h₁ i).mp (hi i)).trans hcap⟩
    have := h.1 i (fun hc => hi ((h₁ i).mpr hc)) fun j hj' => (h₁ j).mp (hj j hj')
    simp only [pot, h₂] at this ⊢
    linarith
  by_cases hq : q ∈ H
  · have hm : ∀ x, x ∈ q :: H ↔ x ∈ H := fun x => by
      rw [List.mem_cons]; exact ⟨fun h' => h'.elim (fun h' => h' ▸ hq) id, .inr⟩
    exact same (fun i => hm _) fun i => unseen'_congr fun a k _ _ => hm _
  rcases hstep.resolve_left hq with ⟨i, a, rfl, -⟩ | ⟨i, a, k, k', rfl, hk, hmem, hok⟩
  · -- the first vertex of a corridor
    have hL : 0 < L := hL.resolve_right (by have := i.isLt; omega)
    refine same (fun j => ?_) fun j => unseen'_congr fun b k hk _ => ?_
    · rw [List.mem_cons, or_iff_right]
      intro h'
      have := congrArg Fin.val (Pos.cor.inj h').2.2
      simp at this; omega
    · rw [List.mem_cons, or_iff_right]
      intro h'
      rw [(Pos.cor.inj h').2.2] at hk; simp at hk
  have hL : 0 < L := hL.resolve_right (by have := i.isLt; omega)
  have hother : ∀ j ≠ i, unseen' p (.cor i a k' :: H) j = unseen' p H j := fun j hj =>
    unseen'_congr fun b l _ _ => by
      rw [List.mem_cons, or_iff_right]; intro h'; exact hj (Pos.cor.inj h').1
  -- the vertices on the route are not behind the first fork that has not been passed
  have hbehind : ∀ i₁, ω.goal i₁ ∉ H → ∀ j > i₁, ∀ b l, Pos.cor j b l ∉ H :=
    fun i₁ h₁ j hj b l hc => h₁ (hR.prev hc i₁ hj)
  have hend : ∀ i₁, ω.goal i₁ ∉ H → ∀ (j : Fin D) b, (j : ℕ) + 1 = D →
      .cor j b (Fin.last L) ∉ H := by
    intro i₁ h₁ j b hj hc
    have hb := hR.last hc
    subst hb
    have hle : i₁ ≤ j := Fin.le_def.mpr (by have := i₁.isLt; omega)
    rcases hle.eq_or_lt with rfl | hlt
    · exact h₁ hc
    · exact h₁ (hR.prev hc i₁ hlt)
  by_cases hkL : (k' : ℕ) < L
  · -- a step in a corridor that does not lead to its end
    have hgoal : ∀ j, ω.goal j ∈ .cor i a k' :: H ↔ ω.goal j ∈ H := fun j => by
      rw [List.mem_cons, or_iff_right]
      intro h'
      have := congrArg Fin.val (Pos.cor.inj h').2.2
      rw [Fin.val_last] at this; omega
    have hself : unseen' p (.cor i a k' :: H) i = unseen' p H i - p k' / 2 :=
      unseen'_cons (by omega) hkL hq
    have hp : p k = lam * p k' := by rw [hk]; exact hw.step k (by omega)
    refine ⟨fun i₁ hi hj => ?_, fun hi => (h.2 fun i => (hgoal i).mp (hi i)).trans hcap⟩
    have hi' : ω.goal i₁ ∉ H := fun hc => hi ((hgoal i₁).mpr hc)
    have ih := h.1 i₁ hi' fun j hj' => (hgoal j).mp (hj j hj')
    have hgain := prob_captured_new hw hR hk hq (hend i₁ hi')
    have hprod := prod_unseen_ge (i := i) hw (hbehind i₁ hi')
    have hpk := hw.nonneg k
    have hle : i ≤ i₁ := by
      by_contra hc
      exact hi' (hR.prev hmem i₁ (not_le.mp hc))
    rcases hle.eq_or_lt with rfl | hlt
    · -- the current fork
      rw [Iic_erase] at hprod
      have e₂ : ∏ j ∈ Iio i, unseen' p (.cor i a k' :: H) j = ∏ j ∈ Iio i, unseen' p H j :=
        prod_congr rfl fun j hj => hother j (mem_Iio.mp hj).ne
      simp only [pot] at ih ⊢
      rw [e₂, hself]
      generalize ∏ j ∈ Iio i, unseen' p H j = Q at *
      have h₁ : p k / 2 * Q ≤ p k / 2 * ∏ j ∈ univ.erase i, unseen p H j :=
        mul_le_mul_of_nonneg_left hprod (by linarith)
      rw [hp] at h₁ hgain
      linear_combination ih + hgain + h₁
    · -- an earlier fork
      have e₁ : (Iic i₁).erase i = insert i₁ ((Iio i₁).erase i) := by
        ext j
        simp only [mem_erase, mem_Iic, mem_insert, mem_Iio]
        constructor
        · rintro ⟨h₁, h₂⟩
          rcases h₂.eq_or_lt with h₂ | h₂
          · exact .inl h₂
          · exact .inr ⟨h₁, h₂⟩
        · rintro (rfl | ⟨h₁, h₂⟩)
          · exact ⟨hlt.ne', le_rfl⟩
          · exact ⟨h₁, h₂.le⟩
      rw [e₁, prod_insert (by simp)] at hprod
      have e₂ : ∏ j ∈ Iio i₁, unseen' p (.cor i a k' :: H) j =
          (unseen' p H i - p k' / 2) * ∏ j ∈ (Iio i₁).erase i, unseen' p H j := by
        rw [← mul_prod_erase (Iio i₁) _ (mem_Iio.mpr hlt), hself]
        congr 1
        exact prod_congr rfl fun j hj => hother j (ne_of_mem_erase hj)
      have e₃ : ∏ j ∈ Iio i₁, unseen' p H j =
          unseen' p H i * ∏ j ∈ (Iio i₁).erase i, unseen' p H j :=
        (mul_prod_erase (Iio i₁) _ (mem_Iio.mpr hlt)).symm
      simp only [pot] at ih ⊢
      rw [e₂, hother i₁ hlt.ne']
      rw [e₃] at ih
      have hR0 := prod_nonneg' (H := H) hw ((Iio i₁).erase i)
      generalize ∏ j ∈ (Iio i₁).erase i, unseen' p H j = Q at *
      have h₁ : p k / 2 * (unseen' p H i₁ * Q) ≤ p k / 2 * ∏ j ∈ univ.erase i, unseen p H j :=
        mul_le_mul_of_nonneg_left hprod (by linarith)
      rw [hp] at h₁ hgain
      have h₂ : (1 - lam) ≤ (1 / 2) ^ D * 2 ^ (i₁ : ℕ) := by
        refine hw.half.trans ?_
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : 1 ≤ (i₁ : ℕ) := by have := Fin.lt_def.mp hlt; omega
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (i₁ : ℕ) := pow_le_pow_right₀ (by norm_num) this
      have h₃ : 0 ≤ p k' / 2 * Q * ((1 / 2) ^ D * 2 ^ (i₁ : ℕ) - (1 - lam)) :=
        mul_nonneg (mul_nonneg (by have := hw.nonneg k'; linarith) hR0) (by linarith)
      linear_combination ih + hgain + h₁ + h₃
  · -- the step to the end of a correct corridor
    have hk' : k' = Fin.last L := Fin.ext (by have := k'.isLt; rw [Fin.val_last]; omega)
    subst hk'
    have ha : a = (ω i).1 := by
      rcases hok with h | h
      · exact h
      · have := (ω i).2.isLt; rw [Fin.val_last] at h; omega
    subst ha
    have hq' : ω.goal i ∉ H := hq
    have ih := h.1 i hq' fun j hj => hR.prev hmem j hj
    have hgain := prob_captured_new hw hR hk hq (hend i hq')
    have hprod := prod_unseen_ge (i := i) hw (hbehind i hq')
    rw [Iic_erase] at hprod
    have hkk : (k : ℕ) = L - 1 := by rw [Fin.val_last] at hk; omega
    have hpk := hw.nonneg k
    have hself : unseen' p (.cor i (ω i).1 (Fin.last L) :: H) i = unseen' p H i :=
      unseen'_congr fun b l _ hl => by
        rw [List.mem_cons, or_iff_right]; intro h'
        have := congrArg Fin.val (Pos.cor.inj h').2.2
        rw [Fin.val_last] at this; omega
    have hall : ∀ j, unseen' p (.cor i (ω i).1 (Fin.last L) :: H) j = unseen' p H j := fun j => by
      by_cases hj : j = i
      · rw [hj, hself]
      · exact hother j hj
    have hhalf : unseen' p H i ≤ 1 / 2 := unseen'_le_half (a := (ω i).1) hw fun l hl =>
      hR.seg hmem l (Fin.le_def.mpr (by omega))
    have hU := unseen'_nonneg (H := H) hw i
    have hQ := prod_nonneg' (H := H) hw (Iio i)
    have h₁ : p k / 2 * ∏ j ∈ Iio i, unseen' p H j ≤
        p k / 2 * ∏ j ∈ univ.erase i, unseen p H j :=
      mul_le_mul_of_nonneg_left hprod (by linarith)
    rw [hkk, hw.last] at h₁ hgain
    have hp0 := hw.nonneg 0
    have hlp := mul_nonneg hw.lam_nonneg hp0
    have hgoal : ∀ j, ω.goal j ∈ .cor i (ω i).1 (Fin.last L) :: H → j ≠ i → ω.goal j ∈ H := by
      intro j hj hne
      rcases List.mem_cons.mp hj with hj | hj
      · exact absurd (Pos.cor.inj hj).1 hne
      · exact hj
    simp only [pot] at ih
    refine ⟨fun i₂ hi hj => ?_, fun hi => ?_⟩
    · -- the next fork
      have hne : i₂ ≠ i := by rintro rfl; exact hi (by simp [goal])
      have hgt : i < i₂ := by
        by_contra hc
        exact hi (List.mem_cons_of_mem _ (hR.prev hmem i₂ (lt_of_le_of_ne (not_lt.mp hc) hne)))
      have hi₂ : (i₂ : ℕ) = i + 1 := by
        by_contra hc
        have hlt := Fin.lt_def.mp hgt
        have hD := i₂.isLt
        have h₂ := hgoal ⟨i + 1, by omega⟩ (hj _ (Fin.lt_def.mpr (by simp only; omega)))
          (fun h => by have := congrArg Fin.val h; simp at this)
        exact hq' (hR.prev h₂ i (Fin.lt_def.mpr (by simp)))
      have e₂ : Iio i₂ = insert i (Iio i) := by
        ext j; simp only [mem_insert, mem_Iio, Fin.lt_def, Fin.ext_iff]; omega
      have hfresh : unseen' p H i₂ = 1 - p 0 := unseen'_fresh hw hL (hbehind i hq' i₂ hgt)
      simp only [pot, hall]
      rw [e₂, prod_insert (by simp), hfresh, hi₂]
      generalize ∏ j ∈ Iio i, unseen' p H j = Q at *
      generalize unseen' p H i = U at *
      have h₂ : (1 - lam) / 2 ≤ (1 / 2) ^ D * 2 ^ (i : ℕ) := by
        have : (1 : ℝ) ≤ 2 ^ (i : ℕ) := one_le_pow₀ (by norm_num)
        have h₃ : (1 / 2 : ℝ) ^ D * 1 ≤ (1 / 2) ^ D * 2 ^ (i : ℕ) :=
          mul_le_mul_of_nonneg_left this (by positivity)
        linarith [hw.half]
      have h₃ : 0 ≤ Q * ((1 - 2 * U) *
          ((1 / 2) ^ D * 2 ^ (i : ℕ) - (1 - lam) / 2 + lam * p 0 / 2)) :=
        mul_nonneg hQ (mul_nonneg (by linarith) (by linarith))
      rw [pow_succ]
      linear_combination ih + hgain + h₁ + h₃
    · -- the walker has passed all forks
      have hlast : (i : ℕ) + 1 = D := by
        by_contra hc
        have hD := i.isLt
        have h₂ := hgoal ⟨i + 1, by omega⟩ (hi _)
          (fun h => by have := congrArg Fin.val h; simp at this)
        exact hq' (hR.prev h₂ i (Fin.lt_def.mpr (by simp)))
      have h₂ : (1 / 2 : ℝ) ^ D * 2 ^ (i : ℕ) = 1 / 2 := by
        have : (1 / 2 : ℝ) ^ D = (1 / 2) ^ ((i : ℕ) + 1) := by rw [hlast]
        rw [this, pow_succ, mul_right_comm, ← mul_pow]; norm_num
      rw [h₂] at ih
      generalize ∏ j ∈ Iio i, unseen' p H j = Q at *
      generalize unseen' p H i = U at *
      have h₃ : 0 ≤ Q * (lam * (1 / 2 - U) + lam * p 0 / 2) :=
        mul_nonneg hQ (add_nonneg (mul_nonneg hw.lam_nonneg (by linarith)) (by linarith))
      linear_combination ih + hgain + h₁ + h₃

theorem prob_nonneg (hw : Weights p lam D L) (S : Shape D L → Prop) : 0 ≤ prob p S :=
  sum_nonneg fun ω _ => by
    have := weight_nonneg hw ω
    split_ifs
    exacts [this, le_rfl]

theorem inv_of_run (hw : Weights p lam D L) (hD : 0 < D) {τ : Policy (Pos D L)}
    (hr : ω.world.Run τ .src H) : Inv p lam ω H := by
  induction hr with
  | start =>
      have hL : 0 < L := by have := (ω ⟨0, hD⟩).2.isLt; omega
      refine ⟨fun i _ hj => ?_, fun h => absurd (h ⟨0, hD⟩) (by simp [goal])⟩
      have hi : (i : ℕ) = 0 := by
        by_contra hc
        have := hj ⟨0, hD⟩ (Fin.lt_def.mpr (by simp only; omega))
        simp [goal] at this
      have h₁ : Iio i = ∅ := by
        ext j; simp only [mem_Iio, Fin.lt_def, notMem_empty, iff_false]; omega
      have := prob_nonneg hw (Captured (D := D) (L := L) [.src])
      rw [pot, h₁, unseen'_fresh hw hL (by simp), hi, failure]
      simp only [prod_empty, pow_zero]
      linarith
  | move h₁ h₂ h₃ h₄ ih => exact ih.step hw (.move h₁ h₂ h₃ h₄)

/-- **Lemma A.2 for all forks together.** If the correct corridors have the maximum length and the
lengths of the wrong ones have the distribution `p`, then a deterministic strategy succeeds with
probability at most `2 ^ (-D) + λ p 0`, where a repeat counts as a success. -/
theorem prob_succeeds_le (hw : Weights p lam D L) (hD : 0 < D) (τ : Policy (Pos D L)) :
    prob p (fun ω : Shape D L => Succeeds ω.bit ω.len id τ) ≤ (1 / 2) ^ D + lam * p 0 := by
  have hB : 0 ≤ (1 / 2 : ℝ) ^ D + lam * p 0 :=
    add_nonneg (by positivity) (mul_nonneg hw.lam_nonneg (hw.nonneg 0))
  by_cases hex : ∃ ω : Shape D L, Succeeds ω.bit ω.len id τ
  swap
  · push Not at hex
    refine le_trans (le_of_eq ?_) hB
    exact sum_eq_zero fun ω _ => ite_eq_right (hex ω)
  -- the longest of the successful walks contains all the others
  have hS : ∀ ω : Shape D L, ∃ vs, Succeeds ω.bit ω.len id τ →
      ω.world.Run τ .src vs ∧ Good ω.bit ω.len vs := by
    intro ω
    by_cases h : Succeeds ω.bit ω.len id τ
    · obtain ⟨vs, h⟩ := h; exact ⟨vs, fun _ => h⟩
    · exact ⟨[], fun h' => absurd h' h⟩
  choose R hR using hS
  obtain ⟨ω₀, h₀, hmax⟩ := exists_max_image
    (univ.filter fun ω : Shape D L => Succeeds ω.bit ω.len id τ) (fun ω => (R ω).length)
    (by obtain ⟨ω, h⟩ := hex; exact ⟨ω, by simpa using h⟩)
  simp only [mem_filter, mem_univ, true_and] at h₀ hmax
  obtain ⟨hrun, hgood⟩ := hR ω₀ h₀
  have hsuf : ∀ ω, Succeeds ω.bit ω.len id τ → R ω <:+ R ω₀ := by
    intro ω hω
    rcases comparable (hR ω hω).1 hrun with h | h
    · exact h
    · rw [h.eq_of_length (le_antisymm h.length_le (hmax ω hω))]
  have hI := inv_of_run hw hD hrun
  have hRt := route_of_run hrun
  generalize R ω₀ = H at *
  have hdis : ∀ ω, Succeeds ω.bit ω.len id τ → ¬ Captured H ω := fun ω hω hc =>
    hc.not_good (hsuf ω hω) (hR ω hω).1 (hR ω hω).2
  have htot := prob_true hw
  by_cases hall : ∀ i, ω₀.goal i ∈ H
  · have h₁ := prob_add_le hw (T := fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial) hdis
    have h₂ := hI.2 hall
    rw [failure] at h₂
    linarith
  -- the first fork that has not been passed
  obtain ⟨i, hi, hmin⟩ : ∃ i, ω₀.goal i ∉ H ∧ ∀ j < i, ω₀.goal j ∈ H := by
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    obtain ⟨i, hi, hm⟩ :=
      WellFounded.has_min (α := Fin D) wellFounded_lt {i | ω₀.goal i ∉ H} ⟨i, hi⟩
    exact ⟨i, hi, fun j hj => by by_contra hc; exact hm j hc hj⟩
  have hbehind : ∀ j > i, ∀ b l, Pos.cor j b l ∉ H := fun j hj b l hc => hi (hRt.prev hc i hj)
  -- the walk does not get to the end of the last correct corridor
  have hend : ∀ (ω : Shape D L) (j : Fin D), (j : ℕ) + 1 = D → ω.goal j ∉ H := by
    intro ω j hj hc
    have hb := hRt.last hc
    have hle : i ≤ j := Fin.le_def.mpr (by have := i.isLt; omega)
    rcases hle.eq_or_lt with rfl | hlt
    · rw [goal, hb] at hc; exact hi hc
    · exact hbehind j hlt _ _ hc
  by_cases hi0 : (i : ℕ) = 0
  · -- the walk does not pass the first fork, so it cannot be successful
    exfalso
    rcases good_iff.mp hgood with ⟨j, hj, hm⟩ | ⟨j, j', hne, hm, hm'⟩
    · exact hend ω₀ j hj hm
    · by_cases hj : j = i
      · refine hbehind j' (Fin.lt_def.mpr ?_) _ _ hm'
        have : (j' : ℕ) ≠ i := fun h => hne (hj.trans (Fin.ext h.symm))
        omega
      · refine hbehind j (Fin.lt_def.mpr ?_) _ _ hm
        have : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
        omega
  · -- the shapes for which the walker is still alive without a success
    have h₁ : prob p (fun ω : Shape D L => ∀ j, ω.pre j ∉ H) = ∏ j, unseen p H j := by
      refine (prob_pi fun j (y : Bool × Fin L) => .cor j (!y.1) y.2.castSucc ∉ H).trans ?_
      refine prod_congr rfl fun j _ => sum_congr rfl fun y _ => ?_
      congr
    have h₂ := prob_add_le hw (S := fun ω => Succeeds ω.bit ω.len id τ) (S' := Captured H)
      (T := fun ω => Succeeds ω.bit ω.len id τ ∨ Captured H ω) (fun _ h => .inl h)
      (fun _ h => .inr h) hdis
    have h₃ := prob_add_le hw (S := fun ω => Succeeds ω.bit ω.len id τ ∨ Captured H ω)
      (S' := fun ω => ∀ j, ω.pre j ∉ H) (T := fun _ => True) (fun _ _ => trivial)
      (fun _ _ => trivial) (by
        rintro ω (hω | hω) hal
        · rcases good_iff.mp (hR ω hω).2 with ⟨j, hj, hm⟩ | ⟨j, j', -, hm, -⟩
          · exact hend ω j hj ((hsuf ω hω).subset hm)
          · exact hal j ((hsuf ω hω).subset hm)
        · obtain ⟨j, hj⟩ := hω.trap_mem
          exact hal j (hRt.pre_mem hj))
    have h₄ := hI.1 i hi hmin
    have h₅ : pot p lam H i ≤ ∏ j, unseen p H j := by
      have h₆ := prod_unseen_ge (i := i) hw hbehind
      rw [Iic_erase] at h₆
      have hU := unseen'_nonneg (H := H) hw i
      have hQ := prod_nonneg' (H := H) hw (Iio i)
      rw [← mul_prod_erase univ _ (mem_univ i), pot]
      refine le_trans ?_ (mul_le_mul (unseen'_le hw i) h₆ hQ (hU.trans (unseen'_le hw i)))
      have h₇ : (1 - lam) ≤ (1 / 2) ^ D * 2 ^ (i : ℕ) := by
        refine hw.half.trans ?_
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (i : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [mul_comm (unseen' p H i)]
      refine mul_le_mul_of_nonneg_left ?_ hQ
      have := mul_le_mul_of_nonneg_right hw.lam_le hU
      linarith
    rw [failure] at h₄
    linarith

end Shape

end FatalVertices
