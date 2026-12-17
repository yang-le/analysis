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

设$`x1`是一个正实数，那么$`x⁻¹`也是正的。同时，如果$`y`是另一个正数并且$`x > y`，那么$`x⁻¹ < y⁻¹`.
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

instance Real.instIsStrictOrderedRing : IsStrictOrderedRing Real where
  add_le_add_left a b := by
    simp [le_iff]
    rintro (hab | rfl) c
    · left; exact add_lt_add_right _ hab
    · right; rfl
  add_le_add_right a b := by
    simp [le_iff]
    rintro (hab | rfl) c
    · left; rw [add_comm, add_comm c]
      exact add_lt_add_right _ hab
    · right; rfl
  mul_lt_mul_of_pos_left a ha b c hbc := by
    simp [lt_iff] at ha hbc ⊢
    rw [← mul_sub]
    exact pos_mul ha hbc
  mul_lt_mul_of_pos_right a ha b c hbc := by
    simp [lt_iff] at ha hbc ⊢
    rw [← sub_mul]
    exact pos_mul hbc ha
  le_of_add_le_add_left a b c := by
    simp [le_iff]
    rintro (h | rfl)
    · left; simp [lt_iff] at h ⊢; assumption
    · right; rfl
  zero_le_one := by
    simp [le_iff, lt_iff]
    change IsPos (1 : ℚ)
    rw [pos_of_coe]; simp

/--
命题 5.4.9 非负实数集是闭的

设$`a_1, a_2, a_3, \cdots`是非负有理数的一个柯西序列，那么$`LIM_{n → \infty}a_n`是非负实数。
-/
theorem Real.LIM_of_nonneg {a : ℕ → ℚ} (ha : ∀ n, a n ≥ 0) (hcauchy : (a : Sequence).IsCauchy) :
    LIM a ≥ 0 := by
  by_contra! hlim
  set x := LIM a
  rw [← isNeg_iff, isNeg_def] at hlim; choose b hb hb_cauchy hlim using hlim
  rw [boundedAwayNeg_def] at hb; choose c cpos hb using hb
  have claim1 : ∀ n, ¬(c / 2).Close (a n) (b n) := by
    intro n; specialize ha n; specialize hb n
    simp [Section_4_3.close_iff]
    calc
      _ < c := by linarith
      _ ≤ a n - b n := by linarith
      _ ≤ _ := le_abs_self _
  have claim2 : ¬(c / 2).EventuallyClose (a : Sequence) (b : Sequence) := by
    contrapose! claim1; rw [Rat.eventaullyClose_iff] at claim1
    choose N claim1 using claim1; use N; grind [Section_4_3.close_iff]
  have claim3 : ¬Sequence.Equiv a b := by contrapose claim2; rw [Sequence.equiv_def] at claim2; solve_by_elim [half_pos]
  simp_rw [x, LIM_eq_LIM hcauchy hb_cauchy] at hlim
  contradiction

/--
推论 5.4.10

设$`(a_n)^\infty_{n = 1}`和$`(b_n)^\infty_{n = 1}`是有理数的柯西序列，并且满足$`a_n ≥ b_n`对所有的$`n ≥ 1`均成立，那么$`LIM_{n → \infty}a_n ≥ LIM_{n → \infty}b_n`.
-/
theorem Real.LIM_mono {a b : ℕ → ℚ} (ha : (a : Sequence).IsCauchy) (hb : (b : Sequence).IsCauchy)
    (hmono : ∀ n, a n ≤ b n) : LIM a ≤ LIM b := by
  have := LIM_of_nonneg (a := b - a) (by intro n; simp [hmono n]) (Sequence.IsCauchy.sub hb ha)
  rw [← Real.LIM_sub hb ha] at this; linarith

/--
注 5.4.11

注意如果把上述推论中的$`≥`用$`>`来代替，那么该推论是不成立的。
-/
theorem Real.LIM_mono_fail :
    ∃ (a b : ℕ → ℚ), (a : Sequence).IsCauchy ∧ (b : Sequence).IsCauchy
    ∧ (∀ n, a n > b n) ∧ ¬LIM a > LIM b := by
  use (fun n ↦ 1 + 1 / ((n : ℚ) + 1))
  use (fun n ↦ 1 - 1 / ((n : ℚ) + 1))
  split_ands
  · exact Sequence.IsCauchy.add (Sequence.IsCauchy.const _) Sequence.IsCauchy.harmonic'
  · exact Sequence.IsCauchy.sub (Sequence.IsCauchy.const _) Sequence.IsCauchy.harmonic'
  · intro n; simp; field_simp; linarith
  · change ¬LIM ((fun n : ℕ ↦ (1 : ℚ)) + fun n : ℕ ↦ 1 / ((n : ℚ) + 1)) > LIM ((fun n : ℕ ↦ (1 : ℚ)) - fun n : ℕ ↦ 1 / ((n : ℚ) + 1))
    rw [← LIM_add (Sequence.IsCauchy.const _) Sequence.IsCauchy.harmonic',
        ← LIM_sub (Sequence.IsCauchy.const _) Sequence.IsCauchy.harmonic',
        LIM.harmonic]
    simp

/--
命题 5.4.12 有理数对实数的界定

设$`x`是一个正实数，那么存在一个正有理数$`q`使得$`q ≤ x`，并且还存在一个正整数$`N`使得$`x ≤ N`.
-/
theorem Real.exists_rat_le_and_nat_gt {x : Real} (hx : x.IsPos) :
    (∃ q : ℚ, q > 0 ∧ (q : Real) ≤ x) ∧ (∃ N : ℕ, x < (N : Real)) := by
  rw [isPos_def] at hx; choose a hbound hcauchy heq using hx
  rw [boundedAwayPos_def] at hbound; choose q hq hbound using hbound
  have := Sequence.isBounded_of_isCauchy hcauchy
  rw [Sequence.isBounded_def] at this; choose r hr this using this
  simp [Sequence.boundedBy_def] at this
  refine ⟨⟨q, hq, ?_⟩, ?_⟩
  · convert LIM_mono (Sequence.IsCauchy.const _) hcauchy hbound
    exact Real.ratCast_def q
  choose N hN using exists_nat_gt r; use N
  calc
    x ≤ r := by
      rw [Real.ratCast_def r]
      convert LIM_mono hcauchy (Sequence.IsCauchy.const r) _
      intro n; specialize this n; simp at this
      exact (le_abs_self _).trans this
    _ < ((N : ℚ) : Real) := by simp [hN]
    _ = N := rfl

/--
推论 5.4.13 阿基米德性质

设$`x`和$`ε`是任意的正实数，那么存在一个正整数$`M`使得$`Mε > x`.
-/
theorem Real.le_mul {ε : Real} (hε : ε.IsPos) (x : Real) : ∃ M : ℕ, M > 0 ∧ M * ε > x := by
  obtain rfl | hx | hx := trichotomous x
  · use 1; simpa [isPos_iff] using hε
  · choose N hN using (exists_rat_le_and_nat_gt (div_of_pos hx hε)).2
    set M := N + 1; refine ⟨M, by positivity, ?_⟩
    replace hN : x / ε < M := hN.trans (by simp [M])
    simp
    convert mul_lt_mul_right hN hε
    rw [isPos_iff] at hε; field_simp
  use 1; simp_all [isPos_iff]; linarith

/--
习题 5.4.3
-/
theorem Real.floor_exist (x : Real) : ∃! n : ℤ, (n : Real) ≤ x ∧ x < (n : Real) + 1 := by
  apply existsUnique_of_exists_of_unique
  wlog hx : x > 0
  · by_cases hx : x = 0
    · use 0; simp [hx]
    · obtain ⟨n, hn1, hn2⟩ := this (-x) (by grind)
      by_cases hx : x = - n
      · use -n; simp [hx]
      · use -n - 1; grind
  · obtain ⟨N, hN⟩ := (exists_rat_le_and_nat_gt ((isPos_iff _ ).mpr hx)).2
    induction N with
    | zero => grind
    | succ N ih =>
      by_cases hx : x < N
      · obtain ⟨n, hn⟩ := ih hx; use n
      · use N; simp_all
  intro y1 y2 ⟨_, hy1⟩ ⟨hy2, _⟩
  wlog hy : y1 < y2; grind
  have : x < x := calc
    x < y1 + 1 := hy1
    _ ≤ y2 := by exact_mod_cast (by simp [hy])
    _ ≤ x := hy2
  linarith

/--
习题 5.4.4
-/
theorem Real.exist_inv_nat_le {x : Real} (hx : x.IsPos) : ∃ N : ℤ, N > 0 ∧ (N : Real)⁻¹ < x := by
  obtain ⟨N, ⟨_, hN⟩, _⟩ := floor_exist x⁻¹
  use N + 1
  have h1 : x⁻¹ > 0 := by simpa [isPos_iff] using hx
  have h2 := h1.trans hN
  refine ⟨by exact_mod_cast h2, ?_⟩
  simp only [← isPos_iff] at h1 h2
  simpa using (inv_of_gt h2 h1 hN)

/--
命题 5.4.14

给定任意两个实数$`x < y`，我们能够找到一个有理数$`q`使得$`x < q < y`.
-/
theorem Real.rat_between {x y : Real} (hxy : x < y) : ∃ q : ℚ, x < (q : Real) ∧ (q : Real) < y := by
  obtain ⟨N, _, _⟩ := exist_inv_nat_le (x := y - x) (by simp [isPos_iff, hxy])
  obtain ⟨M, ⟨_, _⟩, _⟩ := floor_exist (N * x)
  use (M + 1) / N; simp
  constructor
  · calc
      x = N * x / N := by field_simp
      _ < (M + 1) / N := by gcongr
  · calc
      (M + 1) / N ≤ (N * x + 1) / N := by gcongr
      _ = x + 1 / N := by field_simp
      _ < y := by grind

/--
习题 5.4.6
-/
theorem Real.dist_lt_iff (ε x y : Real) : |x - y| < ε ↔ y - ε < x ∧ x < y + ε := by
  constructor
  . intro h
    rw [abs_lt] at h
    split_ands <;> linarith
  · intro h
    rw [abs_lt]
    split_ands <;> linarith

theorem Real.dist_le_iff (ε x y : Real) : |x - y| ≤ ε ↔ y - ε ≤ x ∧ x ≤ y + ε := by grind

/--
习题 5.4.7
-/
theorem Real.le_add_eps_iff (x y : Real) : (∀ ε > 0, x ≤ y + ε) ↔ x ≤ y := by
  refine ⟨?_, by grind⟩
  intro h; contrapose! h
  use (x - y) / 2; grind

theorem Real.dist_le_eps_iff (x y : Real) : (∀ ε > 0, |x - y| ≤ ε) ↔ x = y := by
  refine ⟨?_, by grind⟩
  intro h; contrapose! h
  use |x - y| / 2; grind

/--
习题 5.4.8
-/
theorem Real.LIM_of_le {x : Real} {a : ℕ → ℚ} (hcauchy : (a : Sequence).IsCauchy) (h : ∀ n, a n ≤ x) :
    LIM a ≤ x := by
  by_contra!
  obtain ⟨q, hq1, hq2⟩ := rat_between this
  rw [show q = LIM (fun _ ↦ q) by exact ratCast_def _] at hq2
  have : LIM a ≤ LIM (fun _ ↦ q) := by
    apply LIM_mono hcauchy (Sequence.IsCauchy.const _)
    intro n; specialize h n
    have : a n < (q : Real) := calc
      a n ≤ x := by grind
      _ < q := by exact_mod_cast hq1
    exact le_of_lt (by exact_mod_cast this)
  linarith

theorem Real.LIM_of_ge {x : Real} {a : ℕ → ℚ} (hcauchy : (a : Sequence).IsCauchy) (h : ∀ n, a n ≥ x) :
    LIM a ≥ x := by
  by_contra!
  obtain ⟨q, hq1, hq2⟩ := rat_between this
  rw [show q = LIM (fun _ ↦ q) by exact ratCast_def _] at hq1
  have : LIM (fun _ ↦ q) ≤ LIM a := by
    apply LIM_mono (Sequence.IsCauchy.const _) hcauchy
    intro n; specialize h n
    have : (q : Real) < a n := calc
      q < x := by exact_mod_cast hq2
      _ ≤ a n := by grind
    exact le_of_lt (by exact_mod_cast this)
  linarith

theorem Real.max_eq (x y : Real) : max x y = if x ≥ y then x else y := max_def' x y

theorem Real.min_eq (x y : Real) : min x y = if x ≤ y then x else y := rfl

/--
习题 5.4.9
-/
theorem Real.neg_max (x y : Real) : max x y = -min (-x) (-y) := by
  rw [max_eq, min_eq]
  split_ifs <;> linarith

theorem Real.neg_min (x y : Real) : min x y = -max (-x) (-y) := by simp [neg_max]

theorem Real.max_comm (x y : Real) : max x y = max y x := by
  simp [max_eq]
  split_ifs <;> linarith

theorem Real.max_self (x : Real) : max x x = x := by simp

theorem Real.max_add (x y z : Real) : max (x + z) (y + z) = max x y + z := by
  simp [max_eq]
  split_ifs <;> simp

theorem Real.max_mul (x y : Real) {z : Real} (hz : z.IsPos) : max (x * z) (y * z) = max x y * z := by
  simp [max_eq]; rw [isPos_iff] at hz
  split_ifs <;> nlinarith

example : Decidable (∀ (x y z : Real), z.IsNeg → max (x * z) (y * z) = max x y * z) := by
  apply isFalse; push Not
  use 1, -1, -1; simp [Real.isPos_iff]
  linarith

theorem Real.min_comm (x y : Real) : min x y = min y x := by
  simp [min_eq]
  split_ifs <;> linarith

theorem Real.min_self (x : Real) : min x x = x := by simp

theorem Real.min_add (x y z : Real) : min (x + z) (y + z) = min x y + z := by
  simp [min_eq]
  split_ifs <;> simp

theorem Real.min_mul (x y : Real) {z : Real} (hz : z.IsPos) : min (x * z) (y * z) = min x y * z := by
  simp [min_eq]; rw [isPos_iff] at hz
  split_ifs <;> nlinarith

example : Decidable (∀ (x y z : Real), z.IsNeg → min (x * z) (y * z) = min x y * z) := by
  apply isFalse; push Not
  use 1, -1, -1; simp [Real.isPos_iff]
  linarith

theorem Real.inv_max {x y : Real} (hx : x.IsPos) (hy : y.IsPos) : (max x y)⁻¹ = min x⁻¹ y⁻¹ := by
  simp [max_eq, min_eq]
  split_ifs <;> simp
  · have : x < y := by
      simpa using (inv_of_gt (x := x⁻¹) (y := y⁻¹) (by
        rw [isPos_iff] at hx
        exact (isPos_iff _).mpr (by simp [hx])
      ) (by
        rw [isPos_iff] at hy
        exact (isPos_iff _).mpr (by simp [hy])
      ) (by grind))
    linarith
  · have : y < x := by
      simpa using inv_of_gt (x := y⁻¹) (y := x⁻¹) (by
        rw [isPos_iff] at hy
        exact (isPos_iff _).mpr (by simp [hy])
      ) (by
        rw [isPos_iff] at hx
        exact (isPos_iff _).mpr (by simp [hx])
      ) (by grind)
    linarith

theorem Real.inv_min {x y : Real} (hx : x.IsPos) (hy : y.IsPos) : (min x y)⁻¹ = max x⁻¹ y⁻¹ := by
  simp [max_eq, min_eq]
  split_ifs <;> simp
  · have : y < x := by
      simpa using inv_of_gt (x := y⁻¹) (y := x⁻¹) (by
        rw [isPos_iff] at hy
        exact (isPos_iff _).mpr (by simp [hy])
      ) (by
        rw [isPos_iff] at hx
        exact (isPos_iff _).mpr (by simp [hx])
      ) (by grind)
    linarith
  · have : x < y := by
      simpa using (inv_of_gt (x := x⁻¹) (y := y⁻¹) (by
        rw [isPos_iff] at hx
        exact (isPos_iff _).mpr (by simp [hx])
      ) (by
        rw [isPos_iff] at hy
        exact (isPos_iff _).mpr (by simp [hy])
      ) (by grind))
    linarith

abbrev Real.ratCast_ordered_hom : ℚ →+*o Real where
  toRingHom := ratCast_hom
  monotone' _ _ := by simp

end Chapter5
