import FatalVertices.Values

/-!
# Trees

If only trees are allowed, then `V_n = 2 ^ (-c)` for every `n ≥ 2 c + 2` (Section 4.1), and for one
fatal vertex `W_n = 1 / 2 + 1 / (2 (n - 1))` for every `n ≥ 2` (Corollary 4.1).

For the upper bounds we use the following trees. There are `c` forks, and the fork `i` has the
children `2 i + 1` and `2 i + 2`. One of them is a fatal leaf, and the other one is the next fork
or, after the last fork, the vertex `g`. The remaining vertices form a path that is attached to
`g`. For every fork a bit determines which of the two children is fatal. The row of the fork does
not depend on this bit, so that a deterministic strategy gets to `g` for at most one of the `2 ^ c`
sequences of bits (`eq_of_visited`).
-/

open MeasureTheory Finset
open scoped Classical

namespace FatalVertices

variable {c n : ℕ} {𝒟 : GraphClass}

/-- The trees. -/
def Tree : GraphClass := fun _ G => G.IsTree

/-! ### Graphs that are given by the parents of the vertices -/

/-- Every vertex `v ≠ 0` is joined to the vertex `p v`. -/
def parentGraph (p : ℕ → ℕ) (n : ℕ) : SimpleGraph (Fin n) :=
  .fromRel fun u v => (v : ℕ) ≠ 0 ∧ (u : ℕ) = p v

section Parent

variable {p : ℕ → ℕ} (hp : ∀ v, v ≠ 0 → p v < v)

include hp

theorem parentGraph_adj {u v : Fin n} : (parentGraph p n).Adj u v ↔
    ((v : ℕ) ≠ 0 ∧ (u : ℕ) = p v) ∨ ((u : ℕ) ≠ 0 ∧ (v : ℕ) = p u) := by
  rw [parentGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rintro rfl
  rcases h with h | h <;> exact absurd h.2 (hp _ h.1).ne'

theorem parentGraph_isTree (hn : 0 < n) : (parentGraph p n).IsTree := by
  have hconn : (parentGraph p n).Connected := by
    have key : ∀ m, ∀ v : Fin n, (v : ℕ) = m → (parentGraph p n).Reachable ⟨0, hn⟩ v := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro v hv
        by_cases h0 : (v : ℕ) = 0
        · rw [show v = ⟨0, hn⟩ from Fin.ext h0]
        · have h := hp v h0
          exact (ih (p v) (hv ▸ h) ⟨p v, h.trans v.isLt⟩ rfl).trans
            ((parentGraph_adj hp).mpr (.inl ⟨h0, rfl⟩)).reachable
    exact (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨_, fun v => key v v rfl⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, le_antisymm ?_ hconn.card_vert_le_card_edgeSet_add_one⟩
  -- every edge joins a vertex `v ≠ 0` to its parent
  have h : (parentGraph p n).edgeFinset ⊆ (univ.erase (⟨0, hn⟩ : Fin n)).image fun v : Fin n =>
      if h : p v < n then s(v, ⟨p v, h⟩) else s(v, v) := by
    intro e he
    induction e with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, parentGraph_adj hp] at he
      rw [mem_image]
      rcases he with ⟨h, h'⟩ | ⟨h, h'⟩
      · refine ⟨v, mem_erase.mpr ⟨fun e => h (Fin.ext_iff.mp e), mem_univ _⟩, ?_⟩
        rw [dite_eq_left (h' ▸ u.isLt), Sym2.eq_swap]
        exact congrArg (fun x => s(x, v)) (Fin.ext h'.symm)
      · refine ⟨u, mem_erase.mpr ⟨fun e => h (Fin.ext_iff.mp e), mem_univ _⟩, ?_⟩
        rw [dite_eq_left (h' ▸ v.isLt)]
        exact congrArg (fun x => s(u, x)) (Fin.ext h'.symm)
  have h₁ := (card_le_card h).trans card_image_le
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h₁
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  omega

/-- A walker that has been at `v ≠ 0` has been at the parent of `v`. -/
theorem parent_mem {I : Instance n} (hG : I.graph = parentGraph p n) {σ : Policy (Fin n)}
    {vs : List (Fin n)} (h : I.world.Run σ I.source vs) :
    ∀ v ∈ vs, (v : ℕ) ≠ 0 → ∃ u ∈ vs, (u : ℕ) = p v := by
  induction h with
  | start =>
      intro v hv h0
      rw [List.mem_singleton.mp hv] at h0
      exact absurd I.source_eq h0
  | @move v vs w h₁ h₂ h₃ h₄ ih =>
      intro x hx h0
      rcases List.mem_cons.mp hx with rfl | hx
      · have hadj : I.graph.Adj v x := by simpa [Instance.world] using h₃
        rw [hG, parentGraph_adj hp] at hadj
        rcases hadj with ⟨-, h⟩ | ⟨h, h'⟩
        · exact ⟨v, by simp, h⟩
        · -- `x` is the parent of `v`, so that the walker has been at `x` before
          obtain ⟨u, hu, hu'⟩ := ih v (by simp) h
          obtain rfl : u = x := Fin.ext (hu'.trans h'.symm)
          obtain ⟨y, hy, hy'⟩ := ih u hu h0
          exact ⟨y, List.mem_cons_of_mem _ hy, hy'⟩
      · obtain ⟨u, hu, hu'⟩ := ih x hx h0
        exact ⟨u, List.mem_cons_of_mem _ hu, hu'⟩

end Parent

/-! ### The forks -/

/-- The fork `i`, where the bits determine the children that are not fatal. The fork `c` is the
vertex `g`. -/
def fork (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | i + 1 => 2 * i + 1 + (b i).toNat

/-- The fatal child of the fork `i`. -/
def trap (b : ℕ → Bool) (i : ℕ) : ℕ := 2 * i + 1 + (!b i).toNat

/-- The parent of a vertex. -/
def parent (c : ℕ) (b : ℕ → Bool) (v : ℕ) : ℕ :=
  if v ≤ 2 * c then fork b ((v - 1) / 2) else if v = 2 * c + 1 then fork b c else v - 1

section Fork

variable {b b' : ℕ → Bool} {i j v : ℕ}

theorem fork_le : fork b i ≤ 2 * i := by
  cases i with
  | zero => exact le_rfl
  | succ i => have := (b i).toNat_le; simp only [fork]; omega

theorem le_fork : 2 * i ≤ fork b i + 1 := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i => simp only [fork]; omega

theorem fork_inj (h : fork b i = fork b j) : i = j := by
  have h₁ := fork_le (b := b) (i := i)
  have h₂ := fork_le (b := b) (i := j)
  have h₃ := le_fork (b := b) (i := i)
  have h₄ := le_fork (b := b) (i := j)
  omega

theorem fork_ne_trap : fork b i ≠ trap b' j ∨ i = j + 1 := by
  have h₁ := fork_le (b := b) (i := i)
  have h₂ := le_fork (b := b) (i := i)
  have h₃ := (!b' j).toNat_le
  unfold trap
  omega

theorem fork_succ_ne_trap : fork b (j + 1) ≠ trap b j := by
  simp only [fork, trap]
  cases b j <;> simp

theorem fork_notMem_trap : fork b i ≠ trap b j := by
  rcases fork_ne_trap (b := b) (b' := b) (i := i) (j := j) with h | rfl
  · exact h
  · exact fork_succ_ne_trap

/-- Every child of a fork is fatal or the next fork. -/
theorem child_cases (h : v = 2 * i + 1 ∨ v = 2 * i + 2) : v = fork b (i + 1) ∨ v = trap b i := by
  simp only [fork, trap]
  cases b i <;> simp <;> omega

theorem trap_le (h : i < c) : trap b i ≤ 2 * c := by
  have := (!b i).toNat_le
  unfold trap
  omega

theorem trap_inj (h : trap b i = trap b' j) : i = j := by
  have h₁ := (!b i).toNat_le
  have h₂ := (!b' j).toNat_le
  unfold trap at h
  omega

/-- The forks up to the first bit that is different are the same. -/
theorem fork_congr (h : ∀ j < i, b j = b' j) : fork b i = fork b' i := by
  cases i with
  | zero => rfl
  | succ i => simp only [fork, h i (Nat.lt_succ_self i)]

theorem parent_lt (h : v ≠ 0) : parent c b v < v := by
  have h₁ := fork_le (b := b) (i := (v - 1) / 2)
  have h₂ := fork_le (b := b) (i := c)
  unfold parent
  split_ifs <;> omega

/-- The parent of a fork is the previous fork. -/
theorem parent_fork (h : i < c) : parent c b (fork b (i + 1)) = fork b i := by
  have h₁ := fork_le (b := b) (i := i + 1)
  have h₂ := le_fork (b := b) (i := i + 1)
  unfold parent
  rw [ite_eq_left (by omega)]
  congr 1
  omega

/-- The children of a fork. -/
theorem parent_eq_fork (h : i < c) (hv : v ≠ 0) :
    fork b i = parent c b v ↔ v = 2 * i + 1 ∨ v = 2 * i + 2 := by
  have h₁ := fork_le (b := b) (i := i)
  unfold parent
  split_ifs with h₂ h₃
  · constructor
    · intro e
      have := fork_inj e
      omega
    · intro e
      congr 1
      omega
  · constructor
    · intro e
      have := fork_inj e
      omega
    · intro e; omega
  · constructor <;> intro e <;> omega

end Fork

/-! ### The instances -/

/-- The bits of all forks, where the other bits are not used. -/
def bits (β : Fin c → Bool) (i : ℕ) : Bool := if h : i < c then β ⟨i, h⟩ else false

section Instance

variable (β : Fin c → Bool) (hn : 2 * c + 1 ≤ n)

/-- The tree with the fatal vertices `trap β i`. -/
noncomputable def treeInstance : Instance n where
  graph := parentGraph (parent c (bits β)) n
  connected := (parentGraph_isTree (fun _ => parent_lt) (by omega)).1
  source := ⟨0, by omega⟩
  source_eq := rfl
  fatal := univ.filter fun x => ∃ i < c, (x : ℕ) = trap (bits β) i
  source_safe := by
    simp only [mem_filter, mem_univ, true_and, not_exists, not_and]
    intro i _ h
    simp only [trap] at h
    omega

/-- The vertex `g` behind the last fork. -/
def gate : Fin n := ⟨fork (bits β) c, by have := fork_le (b := bits β) (i := c); omega⟩

variable {β hn}

theorem mem_treeInstance_fatal {x : Fin n} :
    x ∈ (treeInstance β hn).fatal ↔ ∃ i < c, (x : ℕ) = trap (bits β) i := by
  simp [treeInstance]

theorem treeInstance_card_fatal : (treeInstance β hn).fatal.card = c := by
  have h : (treeInstance β hn).fatal.map Fin.valEmbedding =
      (range c).image (trap (bits β)) := by
    ext x
    simp only [mem_map, mem_treeInstance_fatal, Fin.valEmbedding_apply, mem_image, mem_range]
    constructor
    · rintro ⟨x, ⟨i, hi, h⟩, rfl⟩; exact ⟨i, hi, h.symm⟩
    · rintro ⟨i, hi, rfl⟩
      have := trap_le (b := bits β) hi
      exact ⟨⟨trap (bits β) i, by omega⟩, ⟨i, hi, rfl⟩, rfl⟩
  rw [← card_map Fin.valEmbedding, h, card_image_of_injective _ fun _ _ => trap_inj, card_range]

/-- All vertices that are not fatal can be reached safely. -/
theorem treeInstance_safe : (treeInstance β hn).safe = (treeInstance β hn).fatalᶜ := by
  ext v
  rw [mem_compl]
  refine ⟨fun h => (treeInstance β hn).notMem_fatal_of_safe h, ?_⟩
  have key : ∀ m, ∀ v : Fin n, (v : ℕ) = m → v ∉ (treeInstance β hn).fatal →
      v ∈ (treeInstance β hn).safe := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro v hv hvC
      by_cases h0 : (v : ℕ) = 0
      · rw [show v = (treeInstance β hn).source from Fin.ext h0]
        exact (treeInstance β hn).source_mem_safe
      · have h := parent_lt (c := c) (b := bits β) h0
        have hC : (⟨parent c (bits β) v, h.trans v.isLt⟩ : Fin n) ∉
            (treeInstance β hn).fatal := by
          rw [mem_treeInstance_fatal]
          rintro ⟨i, hi, e⟩
          have hi' := trap_le (b := bits β) hi
          simp only [parent] at e
          split_ifs at e
          · exact fork_notMem_trap e
          · exact fork_notMem_trap e
          · omega
        exact mem_safe_of_adj (ih _ (hv ▸ h) _ rfl hC)
          ((parentGraph_adj fun _ => parent_lt).mpr (.inl ⟨h0, rfl⟩)) hvC
  exact key v v rfl

theorem treeInstance_card_safe : (treeInstance β hn).safe.card = n - c := by
  rw [treeInstance_safe, card_compl, Fintype.card_fin, treeInstance_card_fatal]

theorem treeInstance_isTree : (treeInstance β hn).graph.IsTree :=
  parentGraph_isTree (fun _ => parent_lt) (by omega)

/-- A vertex has a parent and at most two children. -/
theorem treeInstance_degree_le (v : Fin n) : (treeInstance β hn).graph.degree v ≤ 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_map Fin.valEmbedding]
  have hsub : ((treeInstance β hn).graph.neighborFinset v).map Fin.valEmbedding ⊆
      if (v : ℕ) ≤ 2 * c then
        {parent c (bits β) v, 2 * (((v : ℕ) + 1) / 2) + 1, 2 * (((v : ℕ) + 1) / 2) + 2}
      else {parent c (bits β) v, (v : ℕ) + 1} := by
    intro x hx
    simp only [mem_map, SimpleGraph.mem_neighborFinset, Fin.valEmbedding_apply] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    rcases (parentGraph_adj fun _ => parent_lt).mp hu with ⟨h, h'⟩ | ⟨h, h'⟩
    · have h₁ := fork_le (b := bits β) (i := ((u : ℕ) - 1) / 2)
      have h₂ := le_fork (b := bits β) (i := ((u : ℕ) - 1) / 2)
      have h₃ := fork_le (b := bits β) (i := c)
      have h₄ := le_fork (b := bits β) (i := c)
      have h₅ : ((v : ℕ) ≤ 2 * c ∧
          ((u : ℕ) = 2 * (((v : ℕ) + 1) / 2) + 1 ∨ (u : ℕ) = 2 * (((v : ℕ) + 1) / 2) + 2)) ∨
          (¬ (v : ℕ) ≤ 2 * c ∧ (u : ℕ) = v + 1) := by
        unfold parent at h'
        split_ifs at h' <;> omega
      rcases h₅ with ⟨hv, h₅⟩ | ⟨hv, h₅⟩
      · rw [ite_eq_left hv]
        rcases h₅ with h₅ | h₅ <;> simp [h₅]
      · rw [ite_eq_right hv]
        simp [h₅]
    · split_ifs <;> simp [h']
  refine (card_le_card hsub).trans ?_
  split_ifs
  · exact card_le_three
  · exact card_le_two.trans (by omega)

theorem gate_mem_safe : gate β hn ∈ (treeInstance β hn).safe := by
  rw [treeInstance_safe, mem_compl, mem_treeInstance_fatal]
  rintro ⟨i, _, h⟩
  exact fork_notMem_trap h

/-- The row of a fork. -/
theorem mem_row_fork {i : ℕ} (hi : i < c) {v u : Fin n} (hv : (v : ℕ) = fork (bits β) i) :
    u ∈ (treeInstance β hn).world.row v ↔
      (∃ j, j + 1 = i ∧ (u : ℕ) = fork (bits β) j) ∨ (u : ℕ) = 2 * i + 1 ∨ (u : ℕ) = 2 * i + 2 := by
  have : u ∈ (treeInstance β hn).world.row v ↔ (treeInstance β hn).graph.Adj v u := by
    simp [Instance.world]
  rw [this]
  change (parentGraph _ _).Adj v u ↔ _
  rw [parentGraph_adj fun _ => parent_lt, or_comm, hv]
  refine or_congr ?_ ?_
  · cases i with
    | zero => simp [fork]
    | succ i =>
        rw [parent_fork (by omega)]
        have : fork (bits β) (i + 1) ≠ 0 := by simp only [fork]; omega
        simp [this]
  · constructor
    · rintro ⟨h0, h⟩; exact (parent_eq_fork hi h0).mp h
    · intro h
      have h0 : (u : ℕ) ≠ 0 := by omega
      exact ⟨h0, (parent_eq_fork hi h0).mpr h⟩

end Instance

/-! ### The upper bounds -/

/-- A deterministic strategy gets to `g` for at most one sequence of bits. -/
theorem eq_of_visited {β β' : Fin c → Bool} {hn : 2 * c + 1 ≤ n} {σ : Strategy}
    (h : gate β hn ∈ (treeInstance β hn).visited σ)
    (h' : gate β' hn ∈ (treeInstance β' hn).visited σ) : β = β' := by
  by_contra hne
  -- the first fork at which the bits are different
  have hex : ∃ i, bits β i ≠ bits β' i := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, by simpa [bits] using hi⟩
  obtain ⟨i, hi, hmin⟩ : ∃ i, bits β i ≠ bits β' i ∧ ∀ j < i, bits β j = bits β' j :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => not_not.mp (Nat.find_min hex hj)⟩
  have hic : i < c := by
    by_contra hc
    exact hi (by simp [bits, hc])
  have hfork : ∀ j ≤ i, fork (bits β) j = fork (bits β') j := fun j hj =>
    fork_congr fun l hl => hmin l (by omega)
  obtain ⟨vs, hvs⟩ := ((treeInstance β hn).mem_visited σ).mp h
  obtain ⟨us, hus⟩ := ((treeInstance β' hn).mem_visited σ).mp h'
  obtain ⟨v, ⟨j, hj, hv⟩, w, hw, hrow, hC, hC'⟩ := World.common_exit
    (W₁ := (treeInstance β hn).world) (W₂ := (treeInstance β' hn).world)
    (A := {v : Fin n | ∃ j ≤ i, (v : ℕ) = fork (bits β) j})
    ⟨0, Nat.zero_le _, rfl⟩ (fun v ⟨j, hj, hv⟩ => by
      ext u
      rw [mem_row_fork (by omega) hv, mem_row_fork (by omega) (hv.trans (hfork j hj))]
      refine or_congr (exists_congr fun l => and_congr_right fun hl => ?_) Iff.rfl
      rw [hfork l (by omega)])
    (fun v ⟨j, hj, hv⟩ => by
      refine iff_of_false (fun h => ?_) fun h => ?_
      · obtain ⟨l, -, h⟩ := (mem_treeInstance_fatal (hn := hn)).mp h
        exact fork_notMem_trap (hv.symm.trans h)
      · obtain ⟨l, -, h⟩ := (mem_treeInstance_fatal (hn := hn)).mp h
        exact fork_notMem_trap ((hfork j hj).symm.trans (hv.symm.trans h)))
    hvs hus
    ⟨_, List.mem_cons_self, fun ⟨j, hj, h⟩ => by have := fork_inj h; omega⟩
    ⟨_, List.mem_cons_self, fun ⟨j, hj, h⟩ => by
      have := fork_inj (h.trans (hfork j hj)); omega⟩
  rcases (mem_row_fork (by omega) hv).mp hrow with ⟨l, hl, h⟩ | h
  · exact hw ⟨l, by omega, h⟩
  · rcases child_cases (b := bits β) h with h₁ | h₁
    · rcases Nat.lt_or_ge j i with hlt | hge
      · exact hw ⟨j + 1, hlt, h₁⟩
      · obtain rfl : j = i := le_antisymm hj hge
        -- at the fork `i` the two children change their roles
        have h₂ : bits β j = !bits β' j := Bool.eq_not_of_ne hi
        have h₃ : fork (bits β) (j + 1) = trap (bits β') j := by simp only [fork, trap, h₂]
        exact hC' ((mem_treeInstance_fatal (hn := hn)).mpr ⟨j, hic, h₁.trans h₃⟩)
    · exact hC ((mem_treeInstance_fatal (hn := hn)).mpr ⟨j, by omega, h₁⟩)

/-- For every randomised strategy there is a tree on which it gets to `g` with probability at most
`2 ^ (-c)`. -/
theorem exists_tree (hn : 2 * c + 1 ≤ n) (μ : RandomStrategy) :
    ∃ β : Fin c → Bool, (treeInstance β hn).visitProb μ (gate β hn) ≤ (1 / 2) ^ c := by
  refine exists_visitProb_le (fun β => treeInstance β hn) (fun β => gate β hn)
    (w := fun _ => 1) (fun _ => zero_le_one) (sum_pos (fun _ _ => zero_lt_one) univ_nonempty)
    (fun σ => ?_) μ
  simp only [one_mul, sum_boole, sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_pi,
    Fintype.card_bool, prod_const, Fintype.card_fin]
  have h : (univ.filter fun β : Fin c → Bool =>
      gate β hn ∈ (treeInstance β hn).visited σ).card ≤ 1 :=
    card_le_one.mpr fun β hβ β' hβ' => eq_of_visited (mem_filter.mp hβ).2 (mem_filter.mp hβ').2
  have h₁ : (1 / 2 : ℝ) ^ c * ((2 ^ c : ℕ) : ℝ) = 1 := by
    push_cast
    rw [← mul_pow]
    norm_num
  rw [h₁]
  exact_mod_cast h

/-- A walker that has been behind `g` has been at `g`. -/
theorem gate_visited {β : Fin c → Bool} {hn : 2 * c + 1 ≤ n} {σ : Strategy} {v : Fin n}
    (hv : 2 * c + 1 ≤ (v : ℕ)) (h : v ∈ (treeInstance β hn).visited σ) :
    gate β hn ∈ (treeInstance β hn).visited σ := by
  obtain ⟨vs, hvs⟩ := ((treeInstance β hn).mem_visited σ).mp h
  have key : ∀ m, ∀ x : Fin n, (x : ℕ) = 2 * c + 1 + m → x ∈ v :: vs →
      gate β hn ∈ v :: vs := by
    intro m
    induction m with
    | zero =>
        intro x hx hmem
        obtain ⟨u, hu, hu'⟩ := parent_mem (fun _ => parent_lt) rfl hvs x hmem (by omega)
        have : gate β hn = u := Fin.ext (by
          rw [hu', parent, ite_eq_right (by omega), ite_eq_left (by omega)]; rfl)
        exact this ▸ hu
    | succ m ih =>
        intro x hx hmem
        obtain ⟨u, hu, hu'⟩ := parent_mem (fun _ => parent_lt) rfl hvs x hmem (by omega)
        refine ih u ?_ hu
        rw [hu', parent, ite_eq_right (by omega), ite_eq_right (by omega)]
        omega
  exact ((treeInstance β hn).mem_visited σ).mpr
    (hvs.visits (key ((v : ℕ) - (2 * c + 1)) v (by omega) (by simp)))

/-! ### The values -/

theorem boundary_le_of_isTree (I : Instance n) (h : I.graph.IsTree) (hc : I.fatal.card = c) :
    I.boundary ≤ c := by
  have := I.boundary_le_cycleRank
  rw [cycleRank_of_isTree h, hc] at this
  omega

/-- **Trees (Section 4.1).** If only trees are allowed, then `V_n = 2 ^ (-c)` for every
`n ≥ 2 c + 2`. The trees can also be restricted to a class `𝒟` that contains all graphs of maximum
degree at most three. -/
theorem arrival_tree (hn : 2 * c + 2 ≤ n) (h𝒟 : MaxDegree 3 ≤ 𝒟) :
    arrivalValue (Tree ⊓ 𝒟) c n = (1 / 2) ^ c := by
  have hn' : 2 * c + 1 ≤ n := by omega
  let I : (Fin c → Bool) → ArrivalInstance (Tree ⊓ 𝒟) c n := fun β =>
    ⟨treeInstance β hn', ⟨treeInstance_isTree, h𝒟 _ _ treeInstance_degree_le⟩,
      treeInstance_card_fatal, by
        rw [treeInstance_safe, mem_compl, mem_treeInstance_fatal]
        rintro ⟨i, hi, h⟩
        have := trap_le (b := bits β) hi
        simp only [Instance.target] at h
        omega, by
        intro h
        have := Fin.ext_iff.mp h
        simp only [Instance.target, treeInstance] at this
        omega⟩
  have : Nonempty (ArrivalInstance (Tree ⊓ 𝒟) c n) := ⟨I fun _ => false⟩
  refine le_antisymm (ciSup_le fun μ => ?_)
    (le_arrivalValue fun J h hc => boundary_le_of_isTree J h.1 hc)
  obtain ⟨β, hβ⟩ := exists_tree hn' μ
  refine (ciInf_le (bddBelow_arrival μ) (I β)).trans ((measureReal_mono fun σ hσ => ?_).trans hβ)
  exact gate_visited (by simp only [Instance.target]; omega) hσ

/-- **Corollary 4.1.** For trees with one fatal vertex the value `W_n` is equal to
`1 / 2 + 1 / (2 (n - 1))` for every `n ≥ 2`. -/
theorem coverage_tree (hn : 2 ≤ n) :
    coverageValue Tree 1 n = 1 / 2 + 1 / (2 * (n - 1)) := by
  have : Nonempty (CoverageInstance Tree 1 n) := ⟨⟨pathInstance hn (by omega),
    (SimpleGraph.Iso.isTree_iff (pathIso hn)).mpr (SimpleGraph.isTree_pathGraph.mpr (by omega)),
    pathInstance_card_fatal _ _⟩⟩
  have hn1 : (1 : ℝ) ≤ n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine le_antisymm (ciSup_le fun μ => ?_) (le_trans (le_of_eq ?_)
    (le_coverageValue (D := 1) (by omega) fun J h hc => boundary_le_of_isTree J h hc))
  swap
  · push_cast
    field_simp
    ring
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · -- for `n = 2` the source is the only safe vertex
    obtain rfl : n = 2 := by omega
    obtain ⟨J⟩ := ‹Nonempty (CoverageInstance Tree 1 2)›
    refine ((ciInf_le (bddBelow_coverage μ) J).trans (J.1.score_le_one μ)).trans (le_of_eq ?_)
    norm_num
  · have hn' : 2 * 1 + 1 ≤ n := by omega
    obtain ⟨β, hβ⟩ := exists_tree hn' μ
    refine (ciInf_le (bddBelow_coverage μ)
      ⟨treeInstance β hn', treeInstance_isTree, treeInstance_card_fatal⟩).trans ?_
    set J := treeInstance β hn' with hJ
    have hcard : (J.safe.card : ℝ) = n - 1 := by
      rw [hJ, treeInstance_card_safe, Nat.cast_sub (by omega)]; simp
    -- the walker gets to a vertex of `K` other than the source only through `g`
    have h : ∀ v ∈ J.safe.erase J.source, J.visitProb μ v ≤ (1 / 2) ^ 1 := by
      intro v hv
      rw [mem_erase, hJ, treeInstance_safe, mem_compl, mem_treeInstance_fatal] at hv
      refine (measureReal_mono fun σ hσ => ?_).trans hβ
      rcases Nat.lt_or_ge (v : ℕ) (2 * 1 + 1) with h | h
      · have h0 : (v : ℕ) ≠ 0 := fun h => hv.1 (Fin.ext h)
        rcases child_cases (b := bits β) (i := 0) (v := v) (by omega) with h₁ | h₁
        · have : gate β hn' = v := Fin.ext h₁.symm
          exact this ▸ hσ
        · exact absurd ⟨0, Nat.zero_lt_one, h₁⟩ hv.2
      · exact gate_visited h hσ
    have hsum := sum_le_card_nsmul _ _ _ h
    rw [card_erase_of_mem J.source_mem_safe, nsmul_eq_mul, Nat.cast_sub J.card_safe_pos,
      hcard] at hsum
    rw [J.score_eq, ← add_sum_erase _ _ J.source_mem_safe, J.visitProb_source, hcard,
      div_le_iff₀ (by linarith)]
    refine (add_le_add_right hsum 1).trans (le_of_eq ?_)
    push_cast
    field_simp
    ring

end FatalVertices
