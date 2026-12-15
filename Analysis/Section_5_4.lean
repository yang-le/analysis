import Mathlib.Tactic
import Analysis.Section_5_3

namespace Chapter5

/--
定义 5.4.1

设$`(a_n)^\infty_{n = 1}`是一个有理数序列，我们称该序列是*正远离$`0`的*，当且仅当存在一个正有理数$`c > 0`使得$`a_n ≥ c`对所有的$`n ≥ 1`均成立（特别地，整个序列是正的）。
称该序列是*负远离$`0`的*，当且仅当存在一个负有理数$`-c < 0`使得$`a_n ≤ -c`对所有的$`n ≥ 1`均成立（特别地，整个序列是负的）。
-/
abbrev BoundedAwayPos (a : ℕ → ℚ) : Prop :=
  ∃ (c : ℚ), c > 0 ∧ ∀ n, a n ≥ c

abbrev BoundedAwayNeg (a : ℕ → ℚ) : Prop :=
  ∃ (c : ℚ), c > 0 ∧ ∀ n, a n ≤ -c

theorem boundedAwayPos_def (a : ℕ → ℚ) : BoundedAwayPos a ↔ ∃ (c : ℚ), c > 0 ∧ ∀ n, a n ≥ c := by rfl

theorem boundedAwayNeg_def (a : ℕ → ℚ) : BoundedAwayNeg a ↔ ∃ (c : ℚ), c > 0 ∧ ∀ n, a n ≤ -c := by rfl

/-- 例 5.4.2 -/
example : BoundedAwayPos (fun n ↦ 1 + 10 ^ (-(n : ℤ) - 1)) := ⟨1, by norm_num, by intros; simp; positivity⟩

example : BoundedAwayNeg (fun n ↦ -1 - 10 ^ (-(n : ℤ) - 1)) := ⟨1, by norm_num, by intros; simp; positivity⟩

example : ¬BoundedAwayPos (fun n ↦ (-1) ^ n) := by intro ⟨c, h1, h2⟩; specialize h2 1; grind

example : ¬BoundedAwayNeg (fun n ↦ (-1) ^ n) := by intro ⟨c, h1, h2⟩; specialize h2 0; grind

example : BoundedAwayZero (fun n ↦ (-1) ^ n) := ⟨1, by norm_num, by intros; simp⟩

theorem BoundedAwayZero.boundedAwayPos {a : ℕ → ℚ} (ha : BoundedAwayPos a) : BoundedAwayZero a := by
  obtain ⟨c, h1, ha⟩ := ha; use c, h1; intro n; specialize ha n; rwa [abs_of_nonneg (by linarith)]

theorem BoundedAwayZero.boundedAwayNeg {a : ℕ → ℚ} (ha : BoundedAwayNeg a) : BoundedAwayZero a := by
  obtain ⟨c, h1, ha⟩ := ha; use c, h1; intro n; specialize ha n; rw [abs_of_neg (by linarith)]; linarith

theorem not_boundedAwayPos_boundedAwayNeg {a : ℕ → ℚ} : ¬(BoundedAwayPos a ∧ BoundedAwayNeg a) := by
  intro ⟨⟨_, _, h2⟩, ⟨_, _, h4⟩⟩; linarith [h2 0, h4 0]

/--
定义 5.4.3

称一个实数$`x`是*正的*，当且仅当它能够写成某个正远离$`0`的柯西序列$`(a_n)^\infty_{n = 1}`的形式极限$`x = LIM_{n → \infty}a_n`.
称$`x`是*负的*，当且仅当它能够写成某个负远离$`0`的序列$`(a_n)^\infty_{n = 1}`的形式极限$`x = LIM_{n → \infty}a_n`.
-/
abbrev Real.IsPos (x : Real) : Prop :=
  ∃ a : ℕ → ℚ, BoundedAwayPos a ∧ (a : Sequence).IsCauchy ∧ x = LIM a

abbrev Real.IsNeg (x : Real) : Prop :=
  ∃ a : ℕ → ℚ, BoundedAwayNeg a ∧ (a : Sequence).IsCauchy ∧ x = LIM a

theorem Real.isPos_def (x : Real) :
  IsPos x ↔ ∃ a : ℕ → ℚ, BoundedAwayPos a ∧ (a : Sequence).IsCauchy ∧ x = LIM a := by rfl

theorem Real.isNeg_def (x : Real) :
  IsNeg x ↔ ∃ a : ℕ → ℚ, BoundedAwayNeg a ∧ (a : Sequence).IsCauchy ∧ x = LIM a := by rfl

/--
命题 5.4.4 正实数的基本性质

对于任意的实数$`x`，下述三个命题中恰好有一个为真：
1. $`x`是$`0`
2. $`x`是正的
3. $`x`是负的

实数$`x`是负的，当且仅当$`-x`是正的。
如果$`x`和$`y`都是正的，那么$`x + y`和$`xy`都是正的。
-/
theorem Real.trichotomous (x : Real) : x = 0 ∨ x.IsPos ∨ x.IsNeg := by
  by_cases h : x = 0
  · left; assumption
  have ⟨a, ha, hx⟩ := eq_lim x
  rw [← LIM.zero, hx, LIM_eq_LIM ha (Sequence.IsCauchy.const _), Sequence.equiv_iff] at h
  push Not at h; choose c hc h using h
  obtain ⟨N, ha'⟩ := (Sequence.IsCauchy.coe _).mp ha (c / 2) (half_pos hc)
  choose n hn h using h N
  simp [lt_abs] at h; right
  rcases h with h | h
  on_goal 1 => left
  on_goal 2 => right
  all_goals
    use fun x ↦ a (x + N)
    have hcauchy : ((fun x ↦ a (x + N)) : Sequence).IsCauchy := by
      rw [Sequence.IsCauchy.coe] at ha ⊢
      intro ε hε
      obtain ⟨N', ha⟩ := ha ε hε
      use N'; grind
    split_ands
    · use (c / 2), (half_pos hc); intro m
      have := ha' n hn (m + N) (by simp)
      grind
    · exact hcauchy
    · rw [hx, LIM_eq_LIM ha hcauchy, Sequence.equiv_iff]
      rw [Sequence.IsCauchy.coe] at ha
      intro ε hε;
      obtain ⟨N', ha⟩ := ha ε hε
      use N'; grind

theorem Real.not_zero_pos (x : Real) : ¬(x = 0 ∧ x.IsPos) := by
  by_contra ⟨rfl, ⟨_, ⟨ε, hε, _⟩, hc, hx⟩⟩
  rw [← LIM.zero, LIM_eq_LIM (Sequence.IsCauchy.const _) hc, Sequence.equiv_iff] at hx
  choose N hx using hx (ε / 2) (half_pos hε)
  specialize hx N (by simp); grind

theorem Real.nonzero_of_pos {x : Real} (hx : x.IsPos) : x ≠ 0 := by
  have := not_zero_pos x
  simpa [hx] using this

theorem Real.not_zero_neg (x : Real) : ¬(x = 0 ∧ x.IsNeg) := by
  by_contra ⟨rfl, ⟨_, ⟨ε, hε, _⟩, hc, hx⟩⟩
  rw [← LIM.zero, LIM_eq_LIM (Sequence.IsCauchy.const _) hc, Sequence.equiv_iff] at hx
  choose N hx using hx (ε / 2) (half_pos hε)
  specialize hx N (by simp); grind

theorem Real.nonzero_of_neg {x : Real} (hx : x.IsNeg) : x ≠ 0 := by
  have := not_zero_neg x
  simpa [hx] using this

theorem Real.not_pos_neg (x : Real) : ¬(x.IsPos ∧ x.IsNeg) := by
  by_contra ⟨⟨_, ⟨ε1, _, _⟩, hc1, rfl⟩, ⟨_, ⟨ε2, _, _⟩, hc2, h⟩⟩
  rw [LIM_eq_LIM hc1 hc2, Sequence.equiv_iff] at h
  specialize h ((ε1 + ε2) / 2) (by positivity)
  choose N h using h; specialize h N (by simp); grind

@[simp]
theorem Real.neg_iff_pos_of_neg (x : Real) : x.IsNeg ↔ (-x).IsPos := by
  constructor
  · intro ⟨a, ⟨ε, hε, h⟩, hc, hx⟩; use -a
    refine ⟨?_, Sequence.IsCauchy.neg hc, by rw [hx]; exact neg_LIM hc⟩
    use ε, hε; intro n; specialize h n
    simp; grind
  · intro ⟨a, ⟨ε, hε, h⟩, hc, hx⟩; use -a
    refine ⟨?_, Sequence.IsCauchy.neg hc, by simp [← neg_LIM hc, ← hx]⟩
    use ε, hε; intro n; specialize h n
    simp; grind

theorem Real.pos_add {x y : Real} (hx : x.IsPos) (hy : y.IsPos) : (x + y).IsPos := by
  obtain ⟨a, ⟨ε1, _, _⟩, hc1, rfl⟩ := hx
  obtain ⟨b, ⟨ε2, _, _⟩, hc2, rfl⟩ := hy
  use a + b
  refine ⟨?_, Sequence.IsCauchy.add hc1 hc2, LIM_add hc1 hc2⟩
  use ε1 + ε2, (by positivity)
  simp; grind

theorem Real.pos_mul {x y : Real} (hx : x.IsPos) (hy : y.IsPos) : (x * y).IsPos := by
  obtain ⟨a, ⟨ε1, _, _⟩, hc1, rfl⟩ := hx
  obtain ⟨b, ⟨ε2, _, _⟩, hc2, rfl⟩ := hy
  use a * b
  refine ⟨?_, Sequence.IsCauchy.mul hc1 hc2, LIM_mul hc1 hc2⟩
  use ε1 * ε2, (by positivity)
  simp; intro; gcongr <;> grind

theorem Real.pos_of_coe (q : ℚ) : (q : Real).IsPos ↔ q > 0 := by
  constructor
  · intro ⟨_, ⟨ε, _, _⟩, hc, hx⟩
    rw [show q = LIM (fun _ ↦ q) by rw [← ratCast_def _],
        LIM_eq_LIM (Sequence.IsCauchy.const _) hc, Sequence.equiv_iff] at hx
    obtain ⟨N, hx⟩ := hx (ε / 2) (by positivity)
    specialize hx N (by simp); grind
  · intro hq
    use fun _ ↦ q
    refine ⟨?_, Sequence.IsCauchy.const _, by rw [← ratCast_def _]⟩
    use q; simp [hq]

theorem Real.neg_of_coe (q : ℚ) : (q : Real).IsNeg ↔ q < 0 := by
  constructor
  · intro ⟨_, ⟨ε, _, _⟩, hc, hx⟩
    rw [show q = LIM (fun _ ↦ q) by rw [← ratCast_def _],
        LIM_eq_LIM (Sequence.IsCauchy.const _) hc, Sequence.equiv_iff] at hx
    obtain ⟨N, hx⟩ := hx (ε / 2) (by positivity)
    specialize hx N (by simp); grind
  · intro hq
    use fun _ ↦ q
    refine ⟨?_, Sequence.IsCauchy.const _, by rw [← ratCast_def _]⟩
    use -q; simp [hq]

open Classical in
noncomputable abbrev Real.abs (x : Real) : Real := if x.IsPos then x else (if x.IsNeg then -x else 0)

/--
定义 5.4.5 绝对值

设$`x`是实数，如果$`x`是正的，那么我们定义$`x`的*绝对值*$`|x|`等于$`x`；如果$`x`是负的，则定义$`x`的绝对值$`|x|`等于$`-x`；
如果$`x`为零，则定义$`x`的绝对值$`|x|`等于零。
-/
@[simp]
theorem Real.abs_of_pos (x : Real) (hx : x.IsPos) : abs x = x := by simp [abs, hx]

@[simp]
theorem Real.abs_of_neg (x : Real) (hx : x.IsNeg) : abs x = -x := by
  have : ¬x.IsPos := by have := not_pos_neg x; simpa [hx] using this
  simp [abs, hx, this]

@[simp]
theorem Real.abs_of_zero : abs 0 = 0 := by
  have hpos : ¬(0 : Real).IsPos := by have := not_zero_pos 0; simpa using this
  have hneg : ¬(0 : Real).IsNeg := by have := not_zero_neg 0; simpa using this
  simp [abs, hpos, hneg]

/--
定义 5.4.6 实数的序

设$`x`和$`y`是实数，若$`x - y`是一个正实数，则称$`x`*大于*$`y`并记作$`x > y`; 若$`x - y`是一个负实数，则称$`x`*小于*$`y`并记作$`x < y`.
我们定义$`x ≥ y`，当且仅当$`x > y`或$`x = y`，并且可以类似地定义$`x ≤ y`，当且仅当$`x < y`或$`x = y`.
-/
instance Real.instLT : LT Real where
  lt x y := (x - y).IsNeg

instance Real.instLE : LE Real where
  le x y := (x < y) ∨ (x = y)

theorem Real.lt_iff (x y : Real) : x < y ↔ (x - y).IsNeg := by rfl

theorem Real.le_iff (x y : Real) : x ≤ y ↔ (x < y) ∨ (x = y) := by rfl

theorem Real.gt_iff (x y : Real) : x > y ↔ (x - y).IsPos := by simp [lt_iff]

theorem Real.ge_iff (x y : Real) : x ≥ y ↔ (x > y) ∨ (x = y) := by grind [le_iff]

theorem Real.lt_of_coe (q q' : ℚ) : q < q' ↔ (q : Real) < (q' : Real) := by
  rw [lt_iff, ratCast_sub, neg_of_coe]; simp

theorem Real.gt_of_coe (q q' : ℚ) : q > q' ↔ (q : Real) > (q' : Real) :=  Real.lt_of_coe _ _

theorem Real.isPos_iff (x : Real) : x.IsPos ↔ x > 0 := by simp [gt_iff]

theorem Real.isNeg_iff (x : Real) : x.IsNeg ↔ x < 0 := by simp [lt_iff]

/--
命题 5.4.7

命题 4.2.9 中一切关于有理数成立的结论对于实数仍是成立的。
-/
theorem Real.trichotomous' (x y : Real) : x > y ∨ x < y ∨ x = y := by
  rw [gt_iff, lt_iff]
  obtain (h | h | h) := trichotomous (x - y)
  · right; right; grind
  · left; assumption
  · right; left; assumption

theorem Real.not_gt_and_lt (x y : Real) : ¬(x > y ∧ x < y) := by
  rw [gt_iff, lt_iff]; exact not_pos_neg _

theorem Real.not_gt_and_eq (x y : Real) : ¬(x > y ∧ x = y) := by
  rw [gt_iff]
  have := not_zero_pos (x - y)
  contrapose this; aesop

theorem Real.not_lt_and_eq (x y : Real) : ¬(x < y ∧ x = y) := by
  rw [lt_iff]
  have := not_zero_neg (x - y)
  contrapose this; aesop

theorem Real.antisymm (x y : Real) : x < y ↔ y > x := by simp

theorem Real.lt_trans {x y z : Real} (hxy : x < y) (hyz : y < z) : x < z := by
  simp_all [lt_iff]
  simpa using pos_add (x := z - y) hyz hxy

theorem Real.add_lt_add_right {x y : Real} (z : Real) (hxy : x < y) : x + z < y + z := by
  simp_all [lt_iff]

theorem Real.mul_lt_mul_right {x y z : Real} (hxy : x < y) (hz : z.IsPos) : x * z < y * z := by
  rw [antisymm, gt_iff] at hxy ⊢; convert pos_mul hxy hz using 1; ring

theorem Real.mul_le_mul_left {x y z : Real} (hxy : x ≤ y) (hz : z.IsPos) : z * x ≤ z * y := by
  simp_all [le_iff]
  obtain h | h := hxy
  · have := mul_lt_mul_right h hz
    left; rwa [mul_comm, mul_comm z]
  · right; exact Or.inl h

theorem Real.mul_pos_neg {x y : Real} (hx : x.IsPos) (hy : y.IsNeg) : (x * y).IsNeg := by
  rw [isNeg_iff] at hy ⊢
  have := mul_lt_mul_right hy hx
  simp at this; rwa [mul_comm]

open Classical in
noncomputable instance Real.instLinearOrder : LinearOrder Real where
  le_refl a := by simp [le_iff]
  le_trans a b c := by
    simp [le_iff]
    rintro (hab | rfl) (hbc | rfl)
    · exact Or.inl (lt_trans hab hbc)
    · exact Or.inl hab
    · exact Or.inl hbc
    · simp
  lt_iff_le_not_ge a b := by
    simp [le_iff]
    constructor
    · intro hab
      split_ands
      · exact Or.inl hab
      · grind [not_gt_and_lt]
      · grind [not_gt_and_eq]
    · rintro ⟨(hab | rfl), _⟩
      · exact hab
      · grind
  le_antisymm a b := by
    simp [le_iff]
    rintro (hab | rfl) (hba | h) <;> try simp
    · grind [not_gt_and_lt]
    · exact h.symm
  le_total a b := by grind [le_iff, trichotomous']
  toDecidableLE := Classical.decRel _

theorem Real.abs_eq_abs (x : Real) : |x| = abs x := by
  obtain (rfl | h | h) := x.trichotomous
  · simp; grind
  · simp [h]; rw [isPos_iff] at h
    grind [show -x < 0 by simp_all [lt_iff]]
  · simp [h]; rw [isNeg_iff] at h
    grind [show -x > 0 by simp_all [lt_iff]]

/--
命题 5.4.8

设$`x`是一个正实数，那么$`x⁻¹`也是正的。同时，如果$`y`是另一个正数并且$`x > y`，那么$`x⁻¹ < y⁻¹`.
-/
theorem Real.inv_of_pos {x : Real} (hx : x.IsPos) : x⁻¹.IsPos := by
  observe hnon : x ≠ 0
  observe hident : x⁻¹ * x = 1
  have hinv_non : x⁻¹ ≠ 0 := by contrapose! hident; simp [hident]
  have hnonneg : ¬x⁻¹.IsNeg := by
    intro h
    observe : (x * x⁻¹).IsNeg
    have id : -(1 : Real) = (-1 : ℚ) := by simp
    simp only [neg_iff_pos_of_neg, id, pos_of_coe, self_mul_inv hnon] at this
    linarith
  have trich := trichotomous x⁻¹
  simpa [hinv_non, hnonneg] using trich

theorem Real.div_of_pos {x y : Real} (hx : x.IsPos) (hy : y.IsPos) : (x / y).IsPos := by
  rw [div_eq_mul_inv]
  exact pos_mul hx (inv_of_pos hy)

theorem Real.inv_of_gt {x y : Real} (hx : x.IsPos) (hy : y.IsPos) (hxy : x > y) : x⁻¹ < y⁻¹ := by
  observe hxnon : x ≠ 0
  observe hynon : y ≠ 0
  observe hxinv : x⁻¹.IsPos
  by_contra! this
  have : (1 : Real) > 1 := calc
    1 = x * x⁻¹ := (self_mul_inv hxnon).symm
    _ > y * x⁻¹ := mul_lt_mul_right hxy hxinv
    _ ≥ y * y⁻¹ := mul_le_mul_left this hy
    _ = _ := self_mul_inv hynon
  simp at this

end Chapter5
