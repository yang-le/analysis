import Mathlib.Tactic
import Analysis.Section_4_3

namespace Chapter5

/--
定义 5.1.1 序列

设$`m`是一个整数。
*有理数序列*$`(a_n)_{n = m}^\infty`是一个从集合$`\{n ∈ ℤ : n ≥ m\}`到$`ℚ`的函数，也就是一个映射，它对每一个大于或等于$`m`的整数$`n`都指定了一个有理数$`a_n`。
更通俗地说，一个有理数序列$`(a_n)_{n = m}^\infty`就是一组有理数$`a_m, a_{m + 1}, a_{m + 2}, \cdots`
-/
@[ext]
structure Sequence where
  n₀ : ℤ
  seq : ℤ → ℚ
  vanish : ∀ n < n₀, seq n = 0

instance Sequence.instCoeFun : CoeFun Sequence (fun _ ↦ ℤ → ℚ) where
  coe := fun a ↦ a.seq

@[coe]
def Sequence.ofNatFun (f : ℕ → ℚ) : Sequence where
  n₀ := 0
  seq n := if n ≥ 0 then f n.toNat else 0
  vanish := by grind

#check Sequence.ofNatFun (· ^ 2)

instance : Coe (ℕ → ℚ) Sequence where
  coe := Sequence.ofNatFun

abbrev Sequence.mk' (n₀ : ℤ) (a : {n // n ≥ n₀} → ℚ) : Sequence where
  n₀ := n₀
  seq n := if h : n ≥ n₀ then a ⟨n, h⟩ else 0
  vanish := by grind

lemma Sequence.eval_mk {n n₀ : ℤ} (a : {n // n ≥ n₀} → ℚ) (h : n ≥ n₀) :
    (Sequence.mk' n₀ a) n = a ⟨n, h⟩ := by grind

@[simp]
lemma Sequence.eval_coe (n : ℕ) (a : ℕ → ℚ) : (a : Sequence) n = a n := by norm_cast

@[simp]
lemma Sequence.eval_coe_at_int (n : ℤ) (a : ℕ → ℚ) : (a : Sequence) n = if n ≥ 0 then a n.toNat else 0 := by norm_cast

@[simp]
lemma Sequence.n0_coe (a : ℕ → ℚ) : (a : Sequence).n₀ = 0 := by norm_cast

/--
例 5.1.2
-/
abbrev Sequence.squares : Sequence := ((fun n : ℕ ↦ (n ^ 2 : ℚ)) : Sequence)

example (n : ℕ) : Sequence.squares n = n ^ 2 := Sequence.eval_coe _ _

abbrev Sequence.three : Sequence := ((fun (_ : ℕ) ↦ (3 : ℚ)) : Sequence)

example (n : ℕ) : Sequence.three n = 3 := Sequence.eval_coe _ (fun (_ : ℕ) ↦ (3 : ℚ))

abbrev Sequence.squares_from_three : Sequence := mk' 3 (· ^ 2)

example (n : ℤ) (hn : n ≥ 3) : Sequence.squares_from_three n = n ^ 2 := Sequence.eval_mk _ hn

end Chapter5

/--
定义 5.1.3 $`ε`-稳定性

设$`ε > 0`，序列$`(a_n)_{n = 0}^\infty`是*$`ε`-稳定的*，当且仅当序列元素中的每一对$`a_j`和$`a_k`对任意的自然数$`j`和$`k`都是$`ε`-接近的。
换言之，序列$`a_0, a_1, a_2, \cdots`是$`ε`-稳定的，当且仅当$`d(a_j, a_k) ≤ ε`对任意的$`j`和$`k`均成立。
-/
abbrev Rat.Steady (ε : ℚ) (a : Chapter5.Sequence) : Prop :=
  ∀ n ≥ a.n₀, ∀ m ≥ a.n₀, ε.Close (a n) (a m)

lemma Rat.steady_def (ε : ℚ) (a : Chapter5.Sequence) :
  ε.Steady a ↔ ∀ n ≥ a.n₀, ∀ m ≥ a.n₀, ε.Close (a n) (a m) := by rfl

namespace Chapter5

lemma Rat.Steady.coe (ε : ℚ) (a : ℕ → ℚ) :
    ε.Steady a ↔ ∀ n m : ℕ, ε.Close (a n) (a m) := by
  constructor
  · intro h n m; specialize h n ?_ m ?_ <;> simp_all
  intro h n hn m hm
  lift n to ℕ using hn
  lift m to ℕ using hm
  simp [h n m]

example : (1 : ℚ).Steady ((fun _ : ℕ ↦ (3 : ℚ)) : Sequence) := by
  simp [Rat.Steady.coe, Rat.Close]

example : (1 : ℚ).Steady ((fun _ : ℕ ↦ (3 : ℚ)) : Sequence) := by
  intro n _ m _; simp_all [Sequence.n0_coe, Sequence.eval_coe_at_int, Rat.Close]

/-- 例 5.1.5 -/
example : (1 : ℚ).Steady ((fun n : ℕ ↦ if Even n then (1 : ℚ) else (0 : ℚ)) : Sequence) := by
  rw [Rat.Steady.coe]
  intro n m
  split_ifs <;> simp [Rat.Close]

example : ¬(0.5 : ℚ).Steady ((fun n : ℕ ↦ if Even n then (1 : ℚ) else (0 : ℚ)) : Sequence) := by
  rw [Rat.Steady.coe]
  by_contra h; specialize h 0 1; simp [Rat.Close] at h
  norm_num at h

example : (0.1 : ℚ).Steady ((fun n : ℕ ↦ (10 : ℚ) ^ (-(n : ℤ) - 1)) : Sequence) := by
  rw [Rat.Steady.coe]
  intro n m; unfold Rat.Close
  wlog h : m ≤ n
  · specialize this m n (by linarith); rwa [abs_sub_comm]
  rw [abs_sub_comm, abs_of_nonneg]
  · rw [show (0.1 : ℚ) = (10 : ℚ) ^ (-1 : ℤ) - 0 by norm_num]
    gcongr <;> try grind
    positivity
  linarith [show (10 : ℚ) ^ (-(n : ℤ) - 1) ≤ (10 : ℚ) ^ (-(m : ℤ) - 1) by gcongr; norm_num]

example : ¬(0.01 : ℚ).Steady ((fun n : ℕ ↦ (10 : ℚ) ^ (-(n : ℤ) - 1)) : Sequence) := by
  rw [Rat.Steady.coe]
  by_contra h; specialize h 0 1; simp [Rat.Close] at h
  norm_num at h

example (ε : ℚ) : ¬ε.Steady ((fun n : ℕ ↦ (2 ^ n : ℚ)) : Sequence) := by
  rw [Rat.Steady.coe, ← Rat.num_div_den ε]
  have h' : ∀ (n : ℕ), n > 1 → (2 : ℚ) ^ n - 1 > n := by
    intro n
    induction n with
    | zero => intro; contradiction
    | succ n ih =>
      intro
      obtain (_ | rfl | h) := trichotomous_of LT.lt n 1
      · nlinarith
      · norm_num
      · have := ih h; grind [pow_succ]
  have : ε.den > 0 := by grind [ε.den_nz]
  cases ε.num with
  | ofNat n =>
    by_contra h
    simp [Rat.Close] at h
    field_simp at h
    by_cases hn : n ≤ 1
    · specialize h 2 0; norm_num at h
      have : 3 * ε.den ≤ n := by exact_mod_cast h
      linarith
    · have hn : n > 1 := by omega
      specialize h n 0; norm_num at h
      rw [abs_of_nonneg (by grind)] at h
      have : ((2 : ℚ) ^ n - 1) * ε.den > n := by
        nlinarith [h' _ hn, show (ε.den : ℚ) ≥ 1 by norm_cast]
      linarith
  | negSucc n =>
    by_contra h
    simp [Rat.Close] at h
    field_simp at h
    specialize h 0 0; grind

example (ε : ℚ) (hε : ε > 0) : ε.Steady ((fun _ : ℕ ↦ (2 : ℚ)) : Sequence) := by
  rw [Rat.Steady.coe]; simp [Rat.Close]; positivity

example : (10 : ℚ).Steady ((fun n : ℕ ↦ if n = 0 then (10 : ℚ) else (0 : ℚ)) : Sequence) := by
  rw [Rat.Steady.coe]; intro n m
  split_ifs <;> simp [Rat.Close]

example (ε : ℚ) (hε : ε < 10) : ¬ε.Steady ((fun n : ℕ ↦ if n = 0 then (10 : ℚ) else (0 : ℚ)) : Sequence) := by
  contrapose! hε; rw [Rat.Steady.coe] at hε; specialize hε 0 1; simpa [Rat.Close] using hε

abbrev Sequence.from (a : Sequence) (n₁ : ℤ) : Sequence :=
  mk' (max a.n₀ n₁) (fun n ↦ a (n : ℤ))

lemma Sequence.from_eval (a : Sequence) {n₁ n : ℤ} (hn : n ≥ n₁) :
  (a.from n₁) n = a n := by simp [hn]; intro h; exact (a.vanish _ h).symm

end Chapter5

/--
定义 5.1.6 最终$`ε`-稳定性

设$`ε > 0`，序列$`(a_n)_{n = 0}^\infty`是*最终$`ε`-稳定的*，当且仅当存在某个自然数$`N ≥ 0`使得$`a_N, a_{N + 1}, a_{N + 2}, \cdots`是$`ε`-稳定的。
换言之，序列$`a_N, a_{N + 1}, a_{N + 2}, \cdots`是最终$`ε`-稳定的，当且仅当存在一个$`N ≥ 0`使得$`d(a_j, a_k) ≤ ε`对所有的$`j, k ≥ N`均成立。
-/
abbrev Rat.EventuallySteady (ε : ℚ) (a : Chapter5.Sequence) : Prop := ∃ N ≥ a.n₀, ε.Steady (a.from N)

lemma Rat.eventuallySteady_def (ε : ℚ) (a : Chapter5.Sequence) :
  ε.EventuallySteady a ↔ ∃ N ≥ a.n₀, ε.Steady (a.from N) := by rfl

namespace Chapter5

/--
例 5.1.7
-/
lemma Sequence.ex_5_1_7_a : ¬(0.1 : ℚ).Steady ((fun n : ℕ ↦ (n + 1 : ℚ)⁻¹) : Sequence) := by
  intro h; rw [Rat.Steady.coe] at h; specialize h 0 2; simp [Rat.Close] at h; norm_num at h

lemma Sequence.ex_5_1_7_b : (0.1 : ℚ).Steady (((fun n : ℕ ↦ (n + 1 : ℚ)⁻¹) : Sequence).from 10) := by
  rw [Rat.Steady]
  intro n hn m hm; simp at hn hm
  lift n to ℕ using (by omega)
  lift m to ℕ using (by omega)
  simp_all [Rat.Close]
  wlog h : m ≤ n
  · specialize this m n _ _ _ <;> try omega
    rwa [abs_sub_comm] at this
  rw [abs_sub_comm]
  have : ((n : ℚ) + 1)⁻¹ ≤ ((m : ℚ) + 1)⁻¹ := by gcongr
  rw [abs_of_nonneg (by linarith), show (0.1 : ℚ) = (10 : ℚ)⁻¹ - 0 by norm_num]
  gcongr
  · norm_cast; omega
  positivity

lemma Sequence.ex_5_1_7_c : (0.1 : ℚ).EventuallySteady ((fun n : ℕ ↦ (n + 1 : ℚ)⁻¹) : Sequence) :=
  ⟨10, by simp, ex_5_1_7_b⟩

lemma Sequence.ex_5_1_7_d {ε : ℚ} (hε : ε > 0) :
    ε.EventuallySteady ((fun n : ℕ ↦ if n = 0 then (10 : ℚ) else (0 : ℚ)) : Sequence) := by
  refine ⟨1, by simp, ?_⟩
  rw [Rat.Steady]
  intro n hn m hm; simp at hn hm
  simp [Rat.Close, hn, hm, show ¬n ≤ 0 by omega, show ¬m ≤ 0 by omega]
  positivity

abbrev Sequence.IsCauchy (a : Sequence) : Prop := ∀ ε > (0 : ℚ), ε.EventuallySteady a

lemma Sequence.IsCauchy_def (a : Sequence) :
  a.IsCauchy ↔ ∀ ε > (0 : ℚ), ε.EventuallySteady a := by rfl

/--
定义 5.1.8 柯西序列

有理数序列$`(a_n)_{n = 0}^\infty`被称为*柯西序列*，当且仅当对于任意的有理数$`ε > 0`，序列$`(a_n)_{n = 0}^\infty`是最终$`ε`-稳定的。
即序列$`a_0, a_1, a_2, \cdots`是柯西序列，当且仅当对于任意的$`ε > 0`，存在一个$`N ≥ 0`使得$`d(a_j, a_k) ≤ ε`对所有的$`j, k ≥ N`均成立。
-/
lemma Sequence.IsCauchy.coe (a : ℕ → ℚ) :
    (a : Sequence).IsCauchy ↔ ∀ ε > (0 : ℚ), ∃ N, ∀ j ≥ N, ∀ k ≥ N,
    Section_4_3.dist (a j) (a k) ≤ ε := by
  constructor <;> intro h ε hε
  · choose N hN h' using h ε hε
    lift N to ℕ using hN; use N
    intro j _ k _; simp [Rat.steady_def] at h'; specialize h' j _ k _ <;> try omega
    simp_all; exact h'
  choose N h' using h ε hε
  refine ⟨max N 0, by simp, ?_⟩
  intro n hn m hm; simp at hn hm
  have npos : 0 ≤ n := ?_
  have mpos : 0 ≤ m := ?_
  lift n to ℕ using npos
  lift m to ℕ using mpos
  simp [hn, hm]; specialize h' n _ m _
  all_goals try omega
  norm_cast

lemma Sequence.IsCauchy.mk {n₀ : ℤ} (a : {n // n ≥ n₀} → ℚ) :
    (mk' n₀ a).IsCauchy ↔ ∀ ε > (0 : ℚ), ∃ N ≥ n₀, ∀ j ≥ N, ∀ k ≥ N,
    Section_4_3.dist (mk' n₀ a j) (mk' n₀ a k) ≤ ε := by
  constructor <;> intro h ε hε <;> choose N hN h' using h ε hε
  · refine ⟨N, hN, ?_⟩; dsimp at hN; intro j _ k _
    simp only [Rat.Steady, show max n₀ N = N by omega] at h'
    specialize h' j _ k _ <;> try omega
    simp_all [show n₀ ≤ j by omega, show n₀ ≤ k by omega]
    exact h'
  refine ⟨max n₀ N, by simp, ?_⟩
  intro n _ m _; simp_all
  apply h' n _ m <;> omega

noncomputable def Sequence.sqrt_two : Sequence := (fun n : ℕ ↦ ((⌊(Real.sqrt 2) * 10 ^ n⌋ / 10 ^ n) : ℚ))

/--
例 5.1.10
-/
theorem Sequence.ex_5_1_10_a : (1 : ℚ).Steady sqrt_two := by
  unfold sqrt_two
  rw [Rat.Steady.coe]; intro n m
  simp [Rat.Close]
  have hprox (k : ℕ) : √2 - 1 ≤ ⌊√2 * 10 ^ k⌋ / 10 ^ k ∧ ⌊√2 * 10 ^ k⌋ / 10 ^ k ≤ √2 := by
    have : (1 : ℝ) ≤ 10 ^ k := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ]; linarith
    have : √2 * 10 ^ k - 1 < ⌊√2 * 10 ^ k⌋ := by simp
    have : ⌊√2 * 10 ^ k⌋ ≤ √2 * 10 ^ k := by exact_mod_cast Int.floor_le _
    constructor
    · rw [le_div_iff₀ (by positivity)]
      nlinarith
    · rwa [div_le_iff₀ (by positivity)]
  have : |(⌊√2 * 10 ^ n⌋ : ℝ) / 10 ^ n - ⌊√2 * 10 ^ m⌋ / 10 ^ m| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [hprox m, hprox n]
  exact_mod_cast this

theorem Sequence.ex_5_1_10_b : (0.1 : ℚ).Steady (sqrt_two.from 1) := by
  unfold sqrt_two
  rw [Rat.Steady]
  intro n hn m hm; simp at hn hm
  lift n to ℕ using (by omega)
  lift m to ℕ using (by omega)
  simp_all [Rat.Close]
  have hprox {k : ℕ} (hk : k ≥ 1) : √2 - 0.1 ≤ ⌊√2 * 10 ^ k⌋ / 10 ^ k ∧ ⌊√2 * 10 ^ k⌋ / 10 ^ k ≤ √2 := by
    have : (10 : ℝ) ≤ 10 ^ k := by
      induction k with
      | zero => contradiction
      | succ k ih =>
        by_cases h : k = 0
        · simp [h]
        · have := ih (by omega)
          rw [pow_succ]; linarith
    have : √2 * 10 ^ k - 1 < ⌊√2 * 10 ^ k⌋ := by simp
    have : ⌊√2 * 10 ^ k⌋ ≤ √2 * 10 ^ k := by exact_mod_cast Int.floor_le _
    constructor
    · rw [le_div_iff₀ (by positivity)]
      nlinarith
    · rwa [div_le_iff₀ (by positivity)]
  have : |(⌊√2 * 10 ^ n⌋ : ℝ) / 10 ^ n - ⌊√2 * 10 ^ m⌋ / 10 ^ m| ≤ (0.1 : ℚ) := by
    rw [abs_le]
    constructor <;> nlinarith [hprox hm, hprox hn]
  exact_mod_cast this

theorem Sequence.ex_5_1_10_c : (0.1 : ℚ).EventuallySteady sqrt_two :=
  ⟨1, by simp[sqrt_two], ex_5_1_10_b⟩

/--
命题 5.1.11

定义为$`a_n := 1 / n`的序列$`a_1, a_2, a_3, \cdots`（即序列$`1, 1 / 2, 1 / 3, \cdots`）是柯西序列。
-/
theorem Sequence.IsCauchy.harmonic : (mk' 1 (fun n ↦ (1 : ℚ) / n)).IsCauchy := by
  rw [IsCauchy.mk]
  intro ε hε
  obtain ⟨N, hN : N > 1 / ε⟩ := exists_nat_gt (1 / ε)
  have hN' : N > 0 := by
    observe : (1 / ε) > 0
    have : (N : ℚ) > 0 := lt_trans this hN
    norm_cast at this
  refine ⟨N, by norm_cast, ?_⟩
  intro j hj k hk
  lift j to ℕ using (by linarith)
  lift k to ℕ using (by linarith)
  norm_cast at hj hk
  simp [show j ≥ 1 by linarith, show k ≥ 1 by linarith]

  have hdist : Section_4_3.dist ((1 : ℚ) / j) ((1 : ℚ) / k) ≤ (1 : ℚ) / N := by
    rw [Section_4_3.dist_eq, abs_le']
    have : 1 / j ≤ (1 : ℚ) / N := by gcongr
    observe : (0 : ℚ) ≤ 1 / j
    have : 1 / k ≤ (1 : ℚ) / N := by gcongr
    observe : (0 : ℚ) ≤ 1 / k
    grind
  simp at *; apply hdist.trans
  rw [inv_le_comm₀] <;> try positivity
  order

abbrev BoundedBy {n : ℕ} (a : Fin n → ℚ) (M : ℚ) : Prop := ∀ i, |a i| ≤ M

/--
定义 5.1.12 有界序列

设$`M ≥ 0`是有理数，有限序列$`a_1, a_2, \cdots, a_n`以$`M`*为界*，当且仅当$`|a_i| ≤ M`对任意的$`1 ≤ i ≤ M`均成立。
无限序列$`(a_n)_{n = 1}^\infty`以$`M`*为界*，当且仅当$`|a_i| ≤ M`对任意的$`1 ≤ i`均成立。
一个序列是*有界的*，当且仅当存在一个有理数$`M ≥ 0`使得该序列以$`M`为界。
-/
lemma boundedBy_def {n : ℕ} (a : Fin n → ℚ) (M : ℚ) : BoundedBy a M ↔ ∀ i, |a i| ≤ M := by rfl

abbrev Sequence.BoundedBy (a : Sequence) (M : ℚ) : Prop := ∀ n, |a n| ≤ M

lemma Sequence.boundedBy_def (a : Sequence) (M : ℚ) : a.BoundedBy M ↔ ∀ n, |a n| ≤ M := by rfl

abbrev Sequence.IsBounded (a : Sequence) : Prop := ∃ M ≥ 0, a.BoundedBy M

lemma Sequence.isBounded_def (a : Sequence) : a.IsBounded ↔ ∃ M ≥ 0, a.BoundedBy M := by rfl

/-- 例 5.1.13 -/
example : BoundedBy ![1, -2, 3, -4] 4 := by intro i; fin_cases i <;> norm_num

example : ¬((fun n : ℕ ↦ (-1) ^ n * (n + 1 : ℚ)) : Sequence).IsBounded := by
  rw [Sequence.isBounded_def]
  push Not; intro M hM
  rw [Sequence.boundedBy_def]
  push Not
  obtain ⟨N, hN⟩ := exists_int_gt M
  have h : M < N + 1 := by linarith
  use N
  cases N with
  | ofNat N => simp; exact_mod_cast h
  | negSucc N => simp at hN; linarith

example : ((fun n : ℕ ↦ (-1 : ℚ) ^ n) : Sequence).IsBounded := by
  refine ⟨1, by norm_num, ?_⟩; intro i; by_cases h : 0 ≤ i <;> simp [h]

example : ¬((fun n : ℕ ↦ (-1 : ℚ) ^ n) : Sequence).IsCauchy := by
  rw [Sequence.IsCauchy.coe]
  by_contra h; specialize h (1 / 2 : ℚ) (by norm_num)
  choose N h using h; specialize h N _ (N + 1) _ <;> try omega
  by_cases h' : Even N
  · simp [h'.neg_one_pow, (h'.add_one).neg_one_pow, Section_4_3.dist] at h
    norm_num at h
  observe h₁ : Odd N
  observe h₂ : Even (N + 1)
  simp [h₁.neg_one_pow, h₂.neg_one_pow, Section_4_3.dist] at h
  norm_num at h

/--
引理 5.1.14 有限序列是有界的

任意一个有限序列$`a_1, a_2, \cdots, a_n`都是有界的。
-/
lemma IsBounded.finite {n : ℕ} (a : Fin n → ℚ) : ∃ M ≥ 0, BoundedBy a M := by
  induction' n with n hn
  · use 0; simp
  set a' : Fin n → ℚ := fun m ↦ a m.castSucc
  choose M hpos hM using hn a'
  have h1 : BoundedBy a' (M + |a (Fin.ofNat _ n)|) := fun m ↦ (hM m).trans (by simp)
  have h2 : |a (Fin.ofNat _ n)| ≤ M + |a (Fin.ofNat _ n)| := by simp [hpos]
  refine ⟨M + |a (Fin.ofNat _ n)|, by positivity, ?_⟩
  intro m; obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last m
  · grind
  convert h2; simp

/--
引理 5.1.15 柯西序列是有界的

任意一个柯西序列$`(a_n)_{n = 1}^\infty`是有界的。
-/
lemma Sequence.isBounded_of_isCauchy {a : Sequence} (h : a.IsCauchy) : a.IsBounded := by
  obtain ⟨N, hN, h⟩ := h 1 (by decide)
  rw [Rat.Steady] at h
  obtain ⟨M, hM, h1⟩ := IsBounded.finite (n := (N - a.n₀).toNat) (fun n ↦ a (n + a.n₀))
  have : (a.from N).BoundedBy (1 + |(a.from N) N|) := by
    rw [boundedBy_def]
    specialize h N (by simp [hN])
    intro n
    by_cases hn : N ≤ n
    · simp [Rat.Close] at h
      grind
    · grind
  use max M (1 + |(a.from N) N|)
  simp_all [boundedBy_def]
  intro n
  by_cases hn : N ≤ n
  · right
    specialize this n
    simpa [hn] using this
  · left
    simp [Chapter5.BoundedBy] at h1
    by_cases h : n < a.n₀
    · simpa [a.vanish _ h]
    · specialize h1 ⟨(n - a.n₀).toNat, by grind⟩
      grind

/--
习题 5.1.2
-/
theorem Sequence.isBounded_add {a b : ℕ → ℚ} (ha : (a : Sequence).IsBounded) (hb : (b : Sequence).IsBounded) :
    (a + b : Sequence).IsBounded := by
  obtain ⟨Ma, hMa, ha⟩ := ha
  obtain ⟨Mb, hMb, hb⟩ := hb
  refine ⟨Ma + Mb, by linarith, ?_⟩
  rw [boundedBy_def] at *
  intro n
  by_cases h : 0 ≤ n
  · simp_all; grind
  · simp [h]; linarith

theorem Sequence.isBounded_sub {a b : ℕ → ℚ} (ha : (a : Sequence).IsBounded) (hb : (b : Sequence).IsBounded) :
    (a - b : Sequence).IsBounded := by
  obtain ⟨Ma, hMa, ha⟩ := ha
  obtain ⟨Mb, hMb, hb⟩ := hb
  refine ⟨Ma + Mb, by linarith, ?_⟩
  rw [boundedBy_def] at *
  intro n
  by_cases h : 0 ≤ n
  · simp_all; grind
  · simp [h]; linarith

theorem Sequence.isBounded_mul {a b : ℕ → ℚ} (ha : (a : Sequence).IsBounded) (hb : (b : Sequence).IsBounded) :
    (a * b : Sequence).IsBounded := by
  obtain ⟨Ma, hMa, ha⟩ := ha
  obtain ⟨Mb, hMb, hb⟩ := hb
  refine ⟨Ma * Mb, by nlinarith, ?_⟩
  rw [boundedBy_def] at *
  intro n
  specialize ha n
  specialize hb n
  by_cases h : 0 ≤ n
  · simp_all; gcongr
  · simp [h]; nlinarith

end Chapter5
