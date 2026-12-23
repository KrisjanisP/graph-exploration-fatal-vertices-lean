import FatalVertices.Layout

/-!
# The construction gives planar graphs

The safe route is drawn on a horizontal line, and the wrong corridor at the fork `i` is drawn on
the segment from the point `(X i, 0)` of the fork to the point `(B i, -1)` of the fatal vertex.
If `X` is strictly increasing and `B` is increasing, then two of these segments meet at most in a
common fatal vertex (`isPlanar_of_places`).
-/

open scoped Classical

namespace FatalVertices

/-! ### Drawings with one horizontal line and several segments below it -/

section Drawing

/-- The place of a vertex: on the horizontal line, or on one of the segments. -/
inductive Place (D : ℕ)
  | main (a : ℕ)
  | low (i : Fin D) (h : ℕ)

variable {D : ℕ} {X B N : Fin D → ℕ}

/-- The point of the segment `i` with the parameter `l`. -/
def low (X B : Fin D → ℕ) (i : Fin D) (l : ℝ) : ℝ × ℝ := ((1 - l) * X i + l * B i, -l)

/-- The point that belongs to a place. The segment `i` is divided into `N i` equal parts. -/
noncomputable def Place.point (X B N : Fin D → ℕ) : Place D → ℝ × ℝ
  | .main a => (a, 0)
  | .low i h => FatalVertices.low X B i (h / N i)

/-- Two segments have at most the lower end in common. -/
theorem low_eq (hX : StrictMono X) (hB : Monotone B) {i j : Fin D} {l l' : ℝ} (h0 : 0 ≤ l)
    (h1 : l ≤ 1) (h : low X B i l = low X B j l') : l = l' ∧ (i = j ∨ l = 1 ∧ B i = B j) := by
  have key : ∀ {i j : Fin D}, i < j → (1 - l) * X i + l * B i = (1 - l) * X j + l * B j →
      l = 1 ∧ B i = B j := by
    intro i j hij h
    have h₁ : (X i : ℝ) < X j := by exact_mod_cast hX hij
    have h₂ : (B i : ℝ) ≤ B j := by exact_mod_cast hB hij.le
    have h₃ : (1 - l) * (X j - X i) + l * (B j - B i) = 0 := by linarith
    have h₄ : 0 ≤ (1 - l) * (X j - X i : ℝ) := mul_nonneg (by linarith) (by linarith)
    have h₅ : 0 ≤ l * (B j - B i : ℝ) := mul_nonneg h0 (by linarith)
    have h₆ : (1 - l) * (X j - X i : ℝ) = 0 := by linarith
    have h₇ : l = 1 := by
      rcases mul_eq_zero.mp h₆ with h | h
      · linarith
      · linarith
    refine ⟨h₇, ?_⟩
    rw [h₇] at h
    have : (B i : ℝ) = B j := by linarith
    exact_mod_cast this
  simp only [low, Prod.mk.injEq] at h
  obtain ⟨h₁, h₂⟩ := h
  have hl : l = l' := by linarith
  subst hl
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy i j with hij | hij | hij
  · exact .inr (key hij h₁)
  · exact .inl hij
  · have := key hij h₁.symm; exact .inr ⟨this.1, this.2.symm⟩

theorem mem_segment_low {i : Fin D} {l₁ l₂ : ℝ} (hl : l₁ ≤ l₂) {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (low X B i l₁) (low X B i l₂)) :
    ∃ l, l₁ ≤ l ∧ l ≤ l₂ ∧ z = low X B i l := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  have hs' : s = 1 - t := by linarith
  subst hs'
  refine ⟨(1 - t) * l₁ + t * l₂, by nlinarith, by nlinarith, ?_⟩
  simp only [low, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
  constructor <;> ring

theorem mem_segment_main {a b : ℕ} (hab : a ≤ b) {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ ((a : ℝ), (0 : ℝ)) ((b : ℝ), 0)) :
    (a : ℝ) ≤ z.1 ∧ z.1 ≤ b ∧ z.2 = 0 := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hs' : s = 1 - t := by linarith
  subst hs'
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero]
  exact ⟨by nlinarith, by nlinarith, trivial⟩

variable {V : Type*} {place : V → Place D} {x y x' y' v w : V}

/-- The vertex `v` is the point number `h` of the segment `i`. -/
def OnLow (X B N : Fin D → ℕ) (place : V → Place D) (i : Fin D) (v : V) (h : ℕ) : Prop :=
  h = 0 ∧ place v = .main (X i) ∨ 0 < h ∧ h < N i ∧ place v = .low i h ∨
    h = N i ∧ ∃ j, B j = B i ∧ 0 < N j ∧ place v = .low j (N j)

/-- An edge joins two successive points of the horizontal line or of one of the segments. -/
def DrawArc (X B N : Fin D → ℕ) (place : V → Place D) (x y : V) : Prop :=
  (∃ a b, place x = .main a ∧ place y = .main b ∧ a < b ∧
    ∀ z c, place z = .main c → ¬(a < c ∧ c < b)) ∨
  ∃ i h, h < N i ∧ OnLow X B N place i x h ∧ OnLow X B N place i y (h + 1)

theorem OnLow.point_eq {i : Fin D} {h : ℕ} (hN : 0 < N i) (hv : OnLow X B N place i v h) :
    (place v).point X B N = low X B i (h / N i) := by
  rcases hv with ⟨rfl, hv⟩ | ⟨-, -, hv⟩ | ⟨rfl, j, hj, hNj, hv⟩
  · rw [hv]; simp [Place.point, low]
  · rw [hv]; rfl
  · rw [hv]
    have h₁ : (N i : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have h₂ : (N j : ℝ) ≠ 0 := by exact_mod_cast hNj.ne'
    simp [Place.point, low, h₁, h₂, hj]

/-- What we need to know about the places. -/
structure GoodPlaces (X B N : Fin D → ℕ) (place : V → Place D) : Prop where
  inj : Function.Injective place
  strictMono : StrictMono X
  mono : Monotone B
  bounds : ∀ v i h, place v = .low i h → 0 < h ∧ h ≤ N i
  tips : ∀ v w i j, place v = .low i (N i) → place w = .low j (N j) → B i = B j → v = w

namespace GoodPlaces

variable (H : GoodPlaces X B N place)

include H

theorem param {i : Fin D} {h : ℕ} (hv : place v = .low i h) :
    0 < (h : ℝ) / N i ∧ (h : ℝ) / N i ≤ 1 := by
  obtain ⟨h₁, h₂⟩ := H.bounds v i h hv
  have h₁' : (0 : ℝ) < h := by exact_mod_cast h₁
  have h₂' : (h : ℝ) ≤ N i := by exact_mod_cast h₂
  exact ⟨div_pos h₁' (by linarith), (div_le_one (by linarith)).mpr h₂'⟩

/-- Different vertices have different points. -/
theorem point_injective : Function.Injective fun v => (place v).point X B N := by
  intro v w h
  simp only at h
  cases hv : place v with
  | main a =>
    cases hw : place w with
    | main b =>
        rw [hv, hw] at h
        simp only [Place.point, Prod.mk.injEq, Nat.cast_inj, and_true] at h
        exact H.inj (by rw [hv, hw, h])
    | low j k =>
        rw [hv, hw] at h
        simp only [Place.point, low, Prod.mk.injEq] at h
        have := (H.param hw).1
        linarith [h.2]
  | low i h' =>
    cases hw : place w with
    | main b =>
        rw [hv, hw] at h
        simp only [Place.point, low, Prod.mk.injEq] at h
        have := (H.param hv).1
        linarith [h.2]
    | low j k =>
        rw [hv, hw] at h
        simp only [Place.point] at h
        have pv := H.param hv
        have pw := H.param hw
        have bv := H.bounds v i h' hv
        have bw := H.bounds w j k hw
        obtain ⟨h₁, h₂⟩ := low_eq H.strictMono H.mono pv.1.le pv.2 h
        have hNi : (0 : ℝ) < N i := by exact_mod_cast (by omega : 0 < N i)
        have hNj : (0 : ℝ) < N j := by exact_mod_cast (by omega : 0 < N j)
        rcases h₂ with rfl | ⟨h₂, h₃⟩
        · rw [div_left_inj' hNi.ne', Nat.cast_inj] at h₁
          exact H.inj (by rw [hv, hw, h₁])
        · rw [h₂, eq_comm, div_eq_one_iff_eq hNj.ne', Nat.cast_inj] at h₁
          rw [div_eq_one_iff_eq hNi.ne', Nat.cast_inj] at h₂
          rw [h₂] at hv; rw [h₁] at hw
          exact H.tips v w i j hv hw h₃

/-- A vertex on an edge is one of its ends. -/
theorem vertex_on_arc (hxy : DrawArc X B N place x y)
    (hw : (place w).point X B N ∈ segment ℝ ((place x).point X B N) ((place y).point X B N)) :
    w = x ∨ w = y := by
  rcases hxy with ⟨a, b, hx, hy, hab, hno⟩ | ⟨i, h, hh, hx, hy⟩
  · rw [hx, hy] at hw
    obtain ⟨h₁, h₂, h₃⟩ := mem_segment_main hab.le hw
    cases hp : place w with
    | main c =>
        rw [hp] at h₁ h₂
        simp only [Place.point, Nat.cast_le] at h₁ h₂
        have := hno w c hp
        rcases Nat.eq_or_lt_of_le h₁ with h | h
        · exact .inl (H.inj (by rw [hp, hx, h]))
        · exact .inr (H.inj (by rw [hp, hy]; congr 1; omega))
    | low j k =>
        rw [hp] at h₃
        simp only [Place.point, low] at h₃
        have := (H.param hp).1
        linarith
  · have hN : 0 < N i := by omega
    have hN' : (0 : ℝ) < N i := by exact_mod_cast hN
    have px := hx.point_eq hN
    have py := hy.point_eq hN
    have hle : (h : ℝ) / N i ≤ ((h + 1 : ℕ) : ℝ) / N i :=
      div_le_div_of_nonneg_right (by push_cast; linarith) hN'.le
    have h0 : (0 : ℝ) ≤ (h : ℝ) / N i := by positivity
    have h1 : ((h + 1 : ℕ) : ℝ) / N i ≤ 1 := (div_le_one hN').mpr (by exact_mod_cast hh)
    rw [px, py] at hw
    obtain ⟨l, hl₁, hl₂, hl⟩ := mem_segment_low hle hw
    suffices hs : l = (h : ℝ) / N i ∨ l = ((h + 1 : ℕ) : ℝ) / N i by
      rcases hs with hs | hs
      · exact .inl (H.point_injective (by simp only; rw [hl, px, hs]))
      · exact .inr (H.point_injective (by simp only; rw [hl, py, hs]))
    cases hp : place w with
    | main c =>
        rw [hp] at hl
        simp only [Place.point, low, Prod.mk.injEq] at hl
        left; linarith [hl.2]
    | low j k =>
        rw [hp] at hl
        simp only [Place.point] at hl
        obtain ⟨h₁, h₂⟩ := low_eq H.strictMono H.mono (h0.trans hl₁) (hl₂.trans h1) hl.symm
        rcases h₂ with rfl | ⟨h₂, -⟩
        · rw [h₁, div_le_div_iff_of_pos_right hN', Nat.cast_le] at hl₁ hl₂
          rcases Nat.eq_or_lt_of_le hl₁ with h | h
          · left; rw [h₁, h]
          · right; rw [h₁]; congr 2; omega
        · right; linarith

/-- Two edges have at most a common end in common. -/
theorem arcs_meet (hxy : DrawArc X B N place x y) (hxy' : DrawArc X B N place x' y')
    (hne : ¬(x = x' ∧ y = y')) {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ ((place x).point X B N) ((place y).point X B N))
    (hz' : z ∈ segment ℝ ((place x').point X B N) ((place y').point X B N)) :
    ∃ w, (w = x ∨ w = y) ∧ (w = x' ∨ w = y') ∧ z = (place w).point X B N := by
  -- an edge on the horizontal line and an edge below it
  have mixed : ∀ {x y x' y' : V} {a b : ℕ} {i : Fin D} {h : ℕ}, place x = .main a →
      place y = .main b → a < b → DrawArc X B N place x y → h < N i → OnLow X B N place i x' h →
      OnLow X B N place i y' (h + 1) →
      z ∈ segment ℝ ((place x).point X B N) ((place y).point X B N) →
      z ∈ segment ℝ ((place x').point X B N) ((place y').point X B N) →
      (x' = x ∨ x' = y) ∧ z = (place x').point X B N := by
    intro x y x' y' a b i h hx hy hab hd hh hx' hy' hz hz'
    have hN : 0 < N i := by omega
    have hN' : (0 : ℝ) < N i := by exact_mod_cast hN
    have px := hx'.point_eq hN
    have py := hy'.point_eq hN
    have hle : (h : ℝ) / N i ≤ ((h + 1 : ℕ) : ℝ) / N i :=
      div_le_div_of_nonneg_right (by push_cast; linarith) hN'.le
    have h0 : (0 : ℝ) ≤ (h : ℝ) / N i := by positivity
    rw [px, py] at hz'
    obtain ⟨l, hl₁, hl₂, hl⟩ := mem_segment_low hle hz'
    have h₃ : z.2 = 0 := by
      have hz := hz
      rw [hx, hy] at hz
      exact (mem_segment_main hab.le hz).2.2
    have hl0 : l = (h : ℝ) / N i := by
      rw [hl] at h₃; simp only [low] at h₃; linarith
    have hzx : z = (place x').point X B N := by rw [hl, px, hl0]
    exact ⟨H.vertex_on_arc hd (hzx ▸ hz), hzx⟩
  rcases hxy with ⟨a, b, hx, hy, hab, hno⟩ | ⟨i, h, hh, hx, hy⟩ <;>
    rcases hxy' with ⟨a', b', hx', hy', hab', hno'⟩ | ⟨i', h', hh', hx', hy'⟩
  · rw [hx, hy] at hz
    rw [hx', hy'] at hz'
    obtain ⟨h₁, h₂, h₃⟩ := mem_segment_main hab.le hz
    obtain ⟨h₁', h₂', -⟩ := mem_segment_main hab'.le hz'
    rcases lt_trichotomy a a' with h | h | h
    · have h₄ : b ≤ a' := by have := hno x' a' hx'; omega
      have h₅ : (b : ℝ) ≤ a' := by exact_mod_cast h₄
      have h₆ : b = a' := le_antisymm h₄ (by exact_mod_cast h₁'.trans h₂)
      refine ⟨y, .inr rfl, .inl (H.inj (by rw [hy, hx', h₆])), ?_⟩
      rw [hy]
      exact Prod.ext (by simp only [Place.point]; linarith) h₃
    · subst h
      refine absurd ⟨H.inj (by rw [hx, hx']), H.inj ?_⟩ hne
      have h₄ := hno y' b' hy'
      have h₅ := hno' y b hy
      rw [hy, hy']; congr 1; omega
    · have h₄ : b' ≤ a := by have := hno' x a hx; omega
      have h₅ : (b' : ℝ) ≤ a := by exact_mod_cast h₄
      have h₆ : b' = a := le_antisymm h₄ (by exact_mod_cast h₁.trans h₂')
      refine ⟨x, .inl rfl, .inr (H.inj (by rw [hx, hy', h₆])), ?_⟩
      rw [hx]
      exact Prod.ext (by simp only [Place.point]; linarith) h₃
  · have := mixed hx hy hab (.inl ⟨a, b, hx, hy, hab, hno⟩) hh' hx' hy' hz hz'
    exact ⟨x', this.1, .inl rfl, this.2⟩
  · have := mixed hx' hy' hab' (.inl ⟨a', b', hx', hy', hab', hno'⟩) hh hx hy hz' hz
    exact ⟨x, .inl rfl, this.1, this.2⟩
  · have hN : 0 < N i := by omega
    have hN₁ : (0 : ℝ) < N i := by exact_mod_cast hN
    have hN' : 0 < N i' := by omega
    have hN₂ : (0 : ℝ) < N i' := by exact_mod_cast hN'
    have px := hx.point_eq hN
    have py := hy.point_eq hN
    have px' := hx'.point_eq hN'
    have py' := hy'.point_eq hN'
    have hle : (h : ℝ) / N i ≤ ((h + 1 : ℕ) : ℝ) / N i :=
      div_le_div_of_nonneg_right (by push_cast; linarith) hN₁.le
    have hle' : (h' : ℝ) / N i' ≤ ((h' + 1 : ℕ) : ℝ) / N i' :=
      div_le_div_of_nonneg_right (by push_cast; linarith) hN₂.le
    have h0 : (0 : ℝ) ≤ (h : ℝ) / N i := by positivity
    have h1 : ((h + 1 : ℕ) : ℝ) / N i ≤ 1 := (div_le_one hN₁).mpr (by exact_mod_cast hh)
    have h1' : ((h' + 1 : ℕ) : ℝ) / N i' ≤ 1 := (div_le_one hN₂).mpr (by exact_mod_cast hh')
    rw [px, py] at hz
    rw [px', py'] at hz'
    obtain ⟨l, hl₁, hl₂, hl⟩ := mem_segment_low hle hz
    obtain ⟨l', hl₁', hl₂', hl'⟩ := mem_segment_low hle' hz'
    obtain ⟨rfl, h₂⟩ := low_eq H.strictMono H.mono (h0.trans hl₁) (hl₂.trans h1) (hl.symm.trans hl')
    rcases h₂ with rfl | ⟨rfl, hBB⟩
    · rcases lt_trichotomy h h' with hlt | rfl | hlt
      · have h₃ : ((h + 1 : ℕ) : ℝ) / N i ≤ (h' : ℝ) / N i :=
          div_le_div_of_nonneg_right (by exact_mod_cast hlt) hN₁.le
        have h₄ : l = ((h + 1 : ℕ) : ℝ) / N i := by linarith
        have h₅ : l = (h' : ℝ) / N i := by linarith
        have h₆ : y = x' := H.point_injective (by simp only; rw [py, px', ← h₄, ← h₅])
        exact ⟨y, .inr rfl, .inl h₆, by rw [hl, py, h₄]⟩
      · exact absurd ⟨H.point_injective (by simp only; rw [px, px']),
          H.point_injective (by simp only; rw [py, py'])⟩ hne
      · have h₃ : ((h' + 1 : ℕ) : ℝ) / N i ≤ (h : ℝ) / N i :=
          div_le_div_of_nonneg_right (by exact_mod_cast hlt) hN₁.le
        have h₄ : l = ((h' + 1 : ℕ) : ℝ) / N i := by linarith
        have h₅ : l = (h : ℝ) / N i := by linarith
        have h₆ : x = y' := H.point_injective (by simp only; rw [px, py', ← h₄, ← h₅])
        exact ⟨x, .inl rfl, .inr h₆, by rw [hl, px, h₅]⟩
    · have h₄ : (1 : ℝ) = ((h + 1 : ℕ) : ℝ) / N i := by linarith
      have h₅ : (1 : ℝ) = ((h' + 1 : ℕ) : ℝ) / N i' := by linarith
      have hzy : z = (place y).point X B N := by rw [hl, py, ← h₄]
      have hzy' : z = (place y').point X B N := by rw [hl', py', ← h₅]
      exact ⟨y, .inr rfl, .inr (H.point_injective (by simp only; rw [← hzy, ← hzy'])), hzy⟩

/-- A graph that is drawn in this way is planar. -/
theorem isPlanar {G : SimpleGraph V}
    (harc : ∀ u v, G.Adj u v → DrawArc X B N place u v ∨ DrawArc X B N place v u) : IsPlanar G := by
  refine ⟨fun v => (place v).point X B N, H.point_injective, ?_, ?_⟩
  · intro u v w huv hw
    rcases harc u v huv with h | h
    · exact H.vertex_on_arc h hw
    · rw [segment_symm] at hw; exact (H.vertex_on_arc h hw).symm
  · intro u v u' v' huv huv' hne z hz hz'
    simp only at hz hz'
    rcases harc u v huv with h | h <;> rcases harc u' v' huv' with h' | h'
    · exact H.arcs_meet h h' (by rintro ⟨rfl, rfl⟩; exact hne rfl) hz hz'
    · rw [segment_symm ℝ ((place u').point X B N)] at hz'
      obtain ⟨w, h₁, h₂, h₃⟩ :=
        H.arcs_meet h h' (by rintro ⟨rfl, rfl⟩; exact hne Sym2.eq_swap) hz hz'
      exact ⟨w, h₁, h₂.symm, h₃⟩
    · rw [segment_symm ℝ ((place u).point X B N)] at hz
      obtain ⟨w, h₁, h₂, h₃⟩ :=
        H.arcs_meet h h' (by rintro ⟨rfl, rfl⟩; exact hne Sym2.eq_swap) hz hz'
      exact ⟨w, h₁.symm, h₂, h₃⟩
    · rw [segment_symm ℝ ((place u).point X B N)] at hz
      rw [segment_symm ℝ ((place u').point X B N)] at hz'
      obtain ⟨w, h₁, h₂, h₃⟩ := H.arcs_meet h h' (by rintro ⟨rfl, rfl⟩; exact hne rfl) hz hz'
      exact ⟨w, h₁.symm, h₂.symm, h₃⟩

end GoodPlaces

end Drawing

/-! ### The drawing of the construction -/

variable {D L m : ℕ} {β : Fin D → Bool} {ℓ : Fin D → Bool → Fin L} {ρ : Fin D → Fin D}

/-- The place of the fork `i` on the horizontal line. -/
def forkPlace (β : Fin D → Bool) (ℓ : Fin D → Bool → Fin L) : Fin D → ℕ
  | ⟨0, _⟩ => 0
  | ⟨i + 1, h⟩ => 1 + i * (L + 1) + (ℓ ⟨i, by omega⟩ (β ⟨i, by omega⟩) + 1)

/-- The number of the edges of the wrong corridor at the fork `i`. -/
def wrongLength (β : Fin D → Bool) (ℓ : Fin D → Bool → Fin L) (i : Fin D) : ℕ := ℓ i (!β i) + 2

/-- The source, the correct corridors and the additional vertices are placed on the horizontal
line, and the wrong corridors on the segments. -/
def placeV : Vert β ℓ ρ m → Place D
  | .inl ⟨.src, _⟩ => .main 0
  | .inl ⟨.cor i a h, _⟩ => if a = β i then .main (1 + i * (L + 1) + h) else .low i (h + 1)
  | .inr k => .main (1 + D * (L + 1) + k)

theorem eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by cases a <;> cases b <;> simp_all

theorem forkPlace_strictMono : StrictMono (forkPlace β ℓ) := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
  rw [Fin.mk_lt_mk] at hij
  cases j with
  | zero => omega
  | succ j =>
    cases i with
    | zero => simp only [forkPlace]; omega
    | succ i =>
      have h₁ : (i + 1) * (L + 1) ≤ j * (L + 1) := Nat.mul_le_mul_right _ (by omega)
      have h₂ := (ℓ ⟨i, by omega⟩ (β ⟨i, by omega⟩)).isLt
      simp only [forkPlace, add_mul, one_mul] at h₁ ⊢
      omega

theorem placeV_correct {i : Fin D} {a : Bool} {h : Fin (L + 1)} (ha : a = β i)
    (hu : Used β ℓ ρ (.cor i a h)) :
    placeV (.inl ⟨.cor i a h, hu⟩ : Vert β ℓ ρ m) = .main (1 + i * (L + 1) + h) := by
  simp only [placeV]; rw [ite_eq_left ha]

theorem placeV_wrong {i : Fin D} {a : Bool} {h : Fin (L + 1)} (ha : a = !β i)
    (hu : Used β ℓ ρ (.cor i a h)) :
    placeV (.inl ⟨.cor i a h, hu⟩ : Vert β ℓ ρ m) = .low i (h + 1) := by
  simp only [placeV]; rw [ite_eq_right (by rw [ha]; simp)]

theorem index_eq {i j h k : ℕ} (hh : h < L + 1) (hk : k < L + 1)
    (e : i * (L + 1) + h = j * (L + 1) + k) : i = j ∧ h = k := by
  rcases lt_trichotomy i j with h' | rfl | h'
  · have h₁ : (i + 1) * (L + 1) ≤ j * (L + 1) := Nat.mul_le_mul_right _ h'
    rw [add_mul, one_mul] at h₁
    omega
  · exact ⟨rfl, by omega⟩
  · have h₁ : (j + 1) * (L + 1) ≤ i * (L + 1) := Nat.mul_le_mul_right _ h'
    rw [add_mul, one_mul] at h₁
    omega

theorem index_lt (i : Fin D) {h : ℕ} (hh : h < L + 1) : i * (L + 1) + h < D * (L + 1) := by
  have h₁ : ((i : ℕ) + 1) * (L + 1) ≤ D * (L + 1) := Nat.mul_le_mul_right _ i.isLt
  rw [add_mul, one_mul] at h₁
  omega

/-- The vertices on the horizontal line. -/
theorem placeV_main {z : Vert β ℓ ρ m} {c : ℕ} (hz : placeV z = .main c) :
    (z = srcV ∧ c = 0) ∨
    (∃ i h hu, z = .inl ⟨.cor i (β i) h, hu⟩ ∧ c = 1 + i * (L + 1) + h ∧ (h : ℕ) ≤ ℓ i (β i) + 1) ∨
    ∃ k, z = .inr k ∧ c = 1 + D * (L + 1) + k := by
  match z, hz with
  | .inl ⟨.src, _⟩, hz => exact .inl ⟨rfl, (Place.main.inj hz).symm⟩
  | .inl ⟨.cor i a h, hu⟩, hz =>
      by_cases ha : a = β i
      · subst ha
        rw [placeV_correct rfl] at hz
        refine .inr (.inl ⟨i, h, hu, rfl, (Place.main.inj hz).symm, ?_⟩)
        rcases hu with hu | hu <;> omega
      · rw [placeV_wrong (eq_not_of_ne ha)] at hz; cases hz
  | .inr k, hz => exact .inr (.inr ⟨k, rfl, (Place.main.inj hz).symm⟩)

/-- The vertices on the segments. -/
theorem placeV_low {z : Vert β ℓ ρ m} {i : Fin D} {h : ℕ} (hz : placeV z = .low i h) :
    ∃ k hu, z = .inl ⟨.cor i (!β i) k, hu⟩ ∧ h = k + 1 := by
  match z, hz with
  | .inl ⟨.cor i' a k, hu⟩, hz =>
      by_cases ha : a = β i'
      · rw [placeV_correct ha] at hz; cases hz
      · have ha := eq_not_of_ne ha
        subst ha
        rw [placeV_wrong rfl] at hz
        obtain ⟨rfl, rfl⟩ := Place.low.inj hz
        exact ⟨k, hu, rfl, rfl⟩

/-- There are no vertices between the last vertex of a correct corridor and the next one. -/
theorem no_main_between (i : Fin D) (z : Vert β ℓ ρ m) (c : ℕ) (hz : placeV z = .main c) :
    ¬ (1 + i * (L + 1) + (ℓ i (β i) + 1) < c ∧ c < 1 + (i + 1) * (L + 1)) := by
  rintro ⟨h₁, h₂⟩
  rw [add_mul, one_mul] at h₂
  rcases placeV_main hz with ⟨-, rfl⟩ | ⟨i', h, -, -, rfl, hh⟩ | ⟨k, -, rfl⟩
  · omega
  · have h₃ := (ℓ i' (β i')).isLt
    rcases lt_trichotomy (i' : ℕ) i with h' | h' | h'
    · have h₄ : ((i' : ℕ) + 1) * (L + 1) ≤ i * (L + 1) := Nat.mul_le_mul_right _ h'
      rw [add_mul, one_mul] at h₄
      omega
    · have : i' = i := Fin.ext h'
      subst this; omega
    · have h₄ : ((i : ℕ) + 1) * (L + 1) ≤ i' * (L + 1) := Nat.mul_le_mul_right _ h'
      rw [add_mul, one_mul] at h₄
      omega
  · have h₄ : ((i : ℕ) + 1) * (L + 1) ≤ D * (L + 1) := Nat.mul_le_mul_right _ i.isLt
    rw [add_mul, one_mul] at h₄
    omega

theorem goodPlaces (hmono : Monotone ρ) :
    GoodPlaces (forkPlace β ℓ) (fun i => (ρ i : ℕ)) (wrongLength β ℓ)
      (placeV : Vert β ℓ ρ m → Place D) where
  inj := by
    intro v w h
    cases hv : placeV v with
    | main a =>
        have hw := h.symm.trans hv
        rcases placeV_main hv with ⟨rfl, ha⟩ | ⟨i, k, hu, rfl, ha, -⟩ | ⟨k, rfl, ha⟩ <;>
          rcases placeV_main hw with ⟨rfl, hb⟩ | ⟨i', k', hu', rfl, hb, -⟩ | ⟨k', rfl, hb⟩
        · rfl
        · omega
        · omega
        · omega
        · obtain ⟨h₁, h₂⟩ := index_eq k.isLt k'.isLt
            (show (i : ℕ) * (L + 1) + k = i' * (L + 1) + k' by omega)
          have h₁ := Fin.ext h₁
          have h₂ := Fin.ext h₂
          subst h₁; subst h₂; rfl
        · have := index_lt i k.isLt; omega
        · omega
        · have := index_lt i' k'.isLt; omega
        · have : k = k' := Fin.ext (by omega)
          rw [this]
    | low i h' =>
        have hw := h.symm.trans hv
        obtain ⟨k, hu, rfl, hk⟩ := placeV_low hv
        obtain ⟨k', hu', rfl, hk'⟩ := placeV_low hw
        have : k = k' := Fin.ext (by omega)
        subst this; rfl
  strictMono := forkPlace_strictMono
  mono := fun i j h => Fin.le_def.mp (hmono h)
  bounds := by
    intro v i h hv
    obtain ⟨k, hu, rfl, rfl⟩ := placeV_low hv
    refine ⟨by omega, ?_⟩
    rcases hu with hu | hu <;> simp only [wrongLength] <;> omega
  tips := by
    intro v w i j hv hw hB
    obtain ⟨k, hu, rfl, hk⟩ := placeV_low hv
    obtain ⟨k', hu', rfl, hk'⟩ := placeV_low hw
    simp only [wrongLength] at hk hk'
    have hi : ρ i = i := by
      rcases hu with hu | ⟨-, hu | hu⟩
      · omega
      · simp at hu
      · exact hu
    have hj : ρ j = j := by
      rcases hu' with hu | ⟨-, hu | hu⟩
      · omega
      · simp at hu
      · exact hu
    have hij : i = j := by rw [← hi, ← hj]; exact Fin.ext hB
    subst hij
    have : k = k' := Fin.ext (by omega)
    subst this; rfl

/-- The edges of the construction are drawn as edges of the horizontal line or of a segment. -/
theorem drawArc_of_arcV (hρ : ∀ i, ρ (ρ i) = ρ i) {x y : Vert β ℓ ρ m} (h : ArcV x y) :
    DrawArc (forkPlace β ℓ) (fun i => (ρ i : ℕ)) (wrongLength β ℓ) placeV x y := by
  match x, y, h with
  | .inr k, .inr k', h =>
      simp only [ArcV] at h
      exact .inl ⟨_, _, rfl, rfl, by omega, fun z c _ => by omega⟩
  | .inl ⟨p, hp⟩, .inr k, h =>
      obtain ⟨h, hk⟩ := h
      cases p with
      | src => exact h.elim
      | cor i a k₀ =>
        obtain ⟨h₁, rfl, h₂⟩ := h
        refine .inl ⟨_, _, placeV_correct rfl hp, rfl, ?_, fun z c hz => ?_⟩
        · have := index_lt i k₀.isLt; omega
        · have := no_main_between i z c hz
          rw [h₁] at this
          rw [h₂, hk]
          exact this
  | .inl ⟨p, hp⟩, .inl ⟨q, hq⟩, h =>
    change Arc β ℓ ρ p q at h
    cases q with
    | src => cases p <;> exact h.elim
    | cor j b k =>
      cases p with
      | src =>
        obtain ⟨hj, hk⟩ := h
        by_cases hb : b = β j
        · refine .inl ⟨0, _, rfl, placeV_correct hb hq, by omega, fun z c _ => ?_⟩
          rw [hj, hk]; omega
        · have hb := eq_not_of_ne hb
          refine .inr ⟨j, 0, by simp [wrongLength], .inl ⟨rfl, ?_⟩, .inr (.inl ⟨by omega, ?_, ?_⟩)⟩
          · have : forkPlace β ℓ j = 0 := by
              obtain ⟨j, hj'⟩ := j
              obtain rfl : j = 0 := hj
              rfl
            rw [this]; rfl
          · simp [wrongLength]
          · rw [placeV_wrong hb, hk]
      | cor i a k₀ =>
        rcases h with ⟨rfl, rfl, h₁, h₂⟩ | ⟨rfl, h₁, rfl, rfl, h₂⟩ | ⟨rfl, h₁, h₂, h₃⟩
        · by_cases hb : b = β j
          · refine .inl ⟨_, _, placeV_correct hb hp, placeV_correct hb hq, by omega,
              fun z c _ => by omega⟩
          · have h₃ := h₂.resolve_right fun h => hb h.1
            have hb := eq_not_of_ne hb
            subst hb
            refine .inr ⟨j, k₀ + 1, ?_, .inr (.inl ⟨by omega, ?_, placeV_wrong rfl hp⟩),
              .inr (.inl ⟨by omega, ?_, ?_⟩)⟩
            · simp only [wrongLength]; omega
            · simp only [wrongLength]; omega
            · simp only [wrongLength]; omega
            · rw [placeV_wrong rfl hq, h₁]
        · refine .inr ⟨i, k₀ + 1, ?_, .inr (.inl ⟨by omega, ?_, placeV_wrong rfl hp⟩),
              .inr (.inr ⟨?_, ρ i, ?_, ?_, ?_⟩)⟩
          · simp only [wrongLength]; omega
          · simp only [wrongLength]; omega
          · simp only [wrongLength]; omega
          · simp only [hρ]
          · simp only [wrongLength]; omega
          · rw [placeV_wrong rfl hq, h₂]; rfl
        · by_cases hb : b = β j
          · refine .inl ⟨_, _, placeV_correct rfl hp, placeV_correct hb hq, ?_, fun z c hz => ?_⟩
            · have := k₀.isLt
              rw [h₂, add_mul, one_mul]; omega
            · have := no_main_between i z c hz
              rw [h₁, h₂, h₃]
              exact this
          · have hb := eq_not_of_ne hb
            refine .inr ⟨j, 0, by simp [wrongLength], .inl ⟨rfl, ?_⟩,
              .inr (.inl ⟨by omega, ?_, ?_⟩)⟩
            · rw [placeV_correct rfl hp]
              obtain ⟨j, hj'⟩ := j
              obtain rfl : j = i + 1 := h₂
              simp only [forkPlace, h₁]
            · simp [wrongLength]
            · rw [placeV_wrong hb, h₃]

/-- The graph of the construction is planar. -/
theorem layout_isPlanar (hmono : Monotone ρ) (hρ : ∀ i, ρ (ρ i) = ρ i) :
    IsPlanar (layout β ℓ ρ m) :=
  (goodPlaces hmono).isPlanar fun _ _ h =>
    h.imp (drawArc_of_arcV hρ) (drawArc_of_arcV hρ)

end FatalVertices
