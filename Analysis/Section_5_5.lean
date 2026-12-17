import Mathlib.Tactic
import Analysis.Section_5_4

namespace Chapter5

open scoped Pointwise

/--
定义 5.5.1 上界

设$`E`是$`ℝ`的一个子集，并且设$`M`是一个实数。
称$`M`是$`E`的一个上界，当且仅当对于$`E`中任意一个元素$`x`都有$`x ≤ M`.
-/
theorem Real.upperBound_def (E : Set Real) (M : Real) : M ∈ upperBounds E ↔ ∀ x ∈ E, x ≤ M :=
  mem_upperBounds

theorem Real.lowerBound_def (E : Set Real) (M : Real) : M ∈ lowerBounds E ↔ ∀ x ∈ E, x ≥ M :=
  mem_lowerBounds

theorem Real.Icc_def (x y : Real) : .Icc x y = {z | x ≤ z ∧ z ≤ y} := rfl

theorem Real.mem_Icc (x y z : Real) : z ∈ Set.Icc x y ↔ x ≤ z ∧ z ≤ y := by simp [Real.Icc_def]

/-- 例 5.5.2 -/
example (M : Real) : M ∈ upperBounds (.Icc 0 1) ↔ M ≥ 1 := by
  grind [Real.upperBound_def, Real.Icc_def]

theorem Real.Ioi_def (x : Real) : .Ioi x = {z | z > x} := rfl

/-- 例 5.5.3 -/
example : ¬∃ M : Real, M ∈ upperBounds (.Ioi 0) := by
  simp [Real.upperBound_def, Real.Ioi_def]
  intro x; use |x| + 1; grind

/-- 例 5.5.4 -/
example : ∀ M, M ∈ upperBounds (∅ : Set Real) := by simp

theorem Real.upperBound_upper {M M' : Real} (h : M ≤ M') {E : Set Real} (hb : M ∈ upperBounds E) :
  M' ∈ upperBounds E := by grind [upperBound_def]

/--
定义 5.5.5 最小上界

设$`E`是$`ℝ`的一个子集，且$`M`是一个实数。
称$`M`是$`E`的一个*最小上界*，当且仅当
1. $`M`是$`E`的一个上界，同时
2. $`E`的任何其他上界$`M'`一定大于或等于$`M`
-/
theorem Real.isLUB_def (E : Set Real) (M : Real) :
  IsLUB E M ↔ M ∈ upperBounds E ∧ ∀ M' ∈ upperBounds E, M' ≥ M := by rfl

theorem Real.isGLB_def (E : Set Real) (M : Real) :
  IsGLB E M ↔ M ∈ lowerBounds E ∧ ∀ M' ∈ lowerBounds E, M' ≤ M := by rfl

/-- 例 5.5.6 -/
example : IsLUB (.Icc 0 1) (1 : Real) := by
  grind [Real.isLUB_def, Real.Icc_def, Real.upperBound_def]

/-- 例 5.5.7 -/
example : ¬∃ M, IsLUB (∅ : Set Real) M := by simp

/--
命题 5.5.8 最小上界的唯一性

设$`E`是$`ℝ`的一个子集，那么$`E`最多有一个最小上界。
-/
theorem Real.LUB_unique {E : Set Real} {M M' : Real} (h1 : IsLUB E M) (h2 : IsLUB E M') : M = M' := by
  grind [Real.isLUB_def]

theorem Real.bddAbove_def (E : Set Real) : BddAbove E ↔ ∃ M, M ∈ upperBounds E := Set.nonempty_def

theorem Real.bddBelow_def (E : Set Real) : BddBelow E ↔ ∃ M, M ∈ lowerBounds E := Set.nonempty_def

/--
习题 5.5.2
-/
theorem Real.upperBound_between {E : Set Real} {n : ℕ} {L K : ℤ} (hLK : L < K)
  (hK : K * ((1 / (n + 1) : ℚ) : Real) ∈ upperBounds E) (hL : L * ((1 / (n + 1) : ℚ) : Real) ∉ upperBounds E) :
    ∃ m, L < m ∧ m ≤ K ∧ m * ((1 / (n + 1) : ℚ) : Real) ∈ upperBounds E
    ∧ (m - 1) * ((1 / (n + 1) : ℚ) : Real) ∉ upperBounds E := by
  simp_all [upperBound_def]
  obtain ⟨x, hx, hLx⟩ := hL
  by_contra!
  have : ∀ k : ℤ, 0 ≤ k → ∀ x ∈ E, x ≤ (K - k) * (n + 1 : Real)⁻¹ := by
    intro k hpos
    lift k to ℕ using hpos
    induction k with
    | zero => simpa
    | succ k ih =>
      specialize this (K - k) (by
        have : L * (n + 1 : Real)⁻¹ < (K - k) * (n + 1 : Real)⁻¹ := calc
          _ < x := hLx
          _ ≤ _ := ih x hx
        field_simp at this
        exact_mod_cast this
      ) (by simp) (by simp; exact ih)
      simp_all; rwa [← sub_sub]
  specialize this (K - L) (by simp [le_of_lt hLK]) x hx
  simp at this; linarith

/--
习题 5.5.3
-/
theorem Real.upperBound_discrete_unique {E : Set Real} {n : ℕ} {m m' : ℤ}
  (hm1 : (((m : ℚ) / (n + 1) : ℚ) : Real) ∈ upperBounds E)
  (hm2 : (((m : ℚ) / (n + 1) - 1 / (n + 1) : ℚ) : Real) ∉ upperBounds E)
  (hm'1 : (((m' : ℚ) / (n + 1) : ℚ) : Real) ∈ upperBounds E)
  (hm'2 : (((m' : ℚ) / (n + 1) - 1 / (n + 1) : ℚ) : Real) ∉ upperBounds E) :
    m = m' := by
  simp_all [upperBound_def]
  by_contra
  wlog h : m < m'
  · exact this hm'1 hm'2 hm1 hm2 (by grind) (by grind)
  obtain ⟨x, hx, hxm'⟩ := hm'2
  have : (m' - 1 : Real) / (n + 1) < m / (n + 1) := calc
    _ = m' / (n + 1) - (n + 1 : Real)⁻¹ := by field_simp
    _ < x := hxm'
    _ ≤ _ := hm1 x hx
  field_simp at this
  linarith [show m' - 1 < m by exact_mod_cast this]

theorem Sequence.IsCauchy.abs {a : ℕ → ℚ} (ha : (a : Sequence).IsCauchy) :
    ((|a| : ℕ → ℚ) : Sequence).IsCauchy := by
  rw [coe] at *
  intro ε hε; obtain ⟨N, _⟩ := ha ε hε
  use N; simp; grind

theorem Real.LIM.abs_eq {a b : ℕ → ℚ} (ha : (a : Sequence).IsCauchy) (hb : (b : Sequence).IsCauchy)
    (h : LIM a = LIM b) : LIM |a| = LIM |b| := by
  rw [LIM_eq_LIM ha.abs hb.abs, Sequence.equiv_iff]
  rw [LIM_eq_LIM ha hb, Sequence.equiv_iff] at h
  intro ε hε; obtain ⟨N, _⟩ := h ε hε
  use N; simp; grind

theorem Real.LIM_abs_eq_pos {a : ℕ → ℚ} (h : LIM a > 0) (ha : (a : Sequence).IsCauchy) :
    LIM a = LIM |a| := by
  rw [← isPos_iff] at h
  obtain ⟨a', _, hc, h⟩ := h
  rw [h, LIM_eq_LIM hc ha.abs, Sequence.equiv_iff]
  rw [LIM_eq_LIM ha hc, Sequence.equiv_iff] at h
  intro ε hε; obtain ⟨N, h⟩ := h ε hε
  use N; simp
  -- observe : a' n = |a' n|, so |a' n - |a n|| = ||a' n| - |a n|| ≤ |a' n - a n| ≤ ε
  grind

end Chapter5
