import Mathlib.Tactic
import Analysis.Section_5_1

abbrev Rat.CloseSeq (ε : ℚ) (a b : Chapter5.Sequence) : Prop :=
  ∀ n, n ≥ a.n₀ → n ≥ b.n₀ → ε.Close (a n) (b n)

abbrev Rat.EventuallyClose (ε : ℚ) (a b : Chapter5.Sequence) : Prop :=
  ∃ N, ε.CloseSeq (a.from N) (b.from N)

namespace Chapter5

/--
定义 5.2.1 $`ε`-接近的序列

设$`(a_n)_{n = 0}^\infty`和$`(b_n)_{n = 0}^\infty`是两个序列，并且设$`ε > 0`.
序列$`(a_n)_{n = 0}^\infty`是*$`ε`-接近*于序列$`(b_n)_{n = 0}^\infty`的，当且仅当对于任意的$`n ∈ ℕ`均有$`a_n`是$`ε`-接近于$`b_n`的。
换言之，序列$`a_0, a_1, a_2, \cdots`是$`ε`-接近于序列$`b_0, b_1, b_2, \cdots`的，当且仅当对于所有的$`n = 0, 1, 2, \cdots`均有$`|a_n - b_n| ≤ ε`.
-/
lemma Rat.closeSeq_def (ε : ℚ) (a b : Sequence) :
    ε.CloseSeq a b ↔ ∀ n, n ≥ a.n₀ → n ≥ b.n₀ → ε.Close (a n) (b n) := by rfl

/-- 例 5.2.2 -/
example : (0.1 : ℚ).CloseSeq ((fun n : ℕ ↦ ((-1) ^ n : ℚ)) : Sequence)
    ((fun n : ℕ ↦ ((1.1 : ℚ) * (-1) ^ n)) : Sequence) := by
  rw [Rat.closeSeq_def]
  intro n hn _
  simp at hn
  simp [Rat.Close, hn]
  field_simp; simp; linarith

example : ¬(0.1 : ℚ).Steady ((fun n : ℕ ↦ ((-1) ^ n : ℚ)) : Sequence) := by
  rw [Rat.steady_def]
  push Not
  use 0, by simp, 1, by simp
  simp [Rat.Close]
  linarith

example : ¬(0.1 : ℚ).Steady ((fun n : ℕ ↦ ((1.1 : ℚ) * (-1) ^ n)) : Sequence) := by
  rw [Rat.steady_def]
  push Not
  use 0, by simp, 1, by simp
  simp [Rat.Close]
  linarith

/--
定义 5.2.3 最终$`ε`-接近的序列

设$`(a_n)_{n = 0}^\infty`和$`(b_n)_{n = 0}^\infty`是两个序列，并且设$`ε > 0`.
序列$`(a_n)_{n = 0}^\infty`是*最终$`ε`-接近*于序列$`(b_n)_{n = 0}^\infty`的，当且仅当存在一个$`N ≥ 0`使得序列$`(a_n)_{n = N}^\infty`和序列$`(b_n)_{n = N}^\infty`是$`ε`-接近的。
换言之，序列$`a_0, a_1, a_2, \cdots`是最终$`ε`-接近于序列$`b_0, b_1, b_2, \cdots`的，当且仅当存在一个$`N ≥ 0`使得对所有的$`n ≥ N`均有$`|a_n - b_n| ≤ ε`.
-/
lemma Rat.eventuallyClose_def (ε : ℚ) (a b : Sequence) :
    ε.EventuallyClose a b ↔ ∃ N, ε.CloseSeq (a.from N) (b.from N) := by rfl

lemma Rat.eventaullyClose_iff (ε : ℚ) (a b : ℕ → ℚ) :
    ε.EventuallyClose (a : Sequence) (b : Sequence) ↔ ∃ N, ∀ n ≥ N, |a n - b n| ≤ ε := by
  rw [eventuallyClose_def]
  constructor
  · intro ⟨N, hN⟩
    unfold Rat.CloseSeq at hN
    use N.toNat
    intro n
    by_cases hn : n ≥ N <;> simp_all
    exact hN n (by simp) hn
  · intro ⟨N, hN⟩
    use N; simp_all
    intro n
    by_cases hn : n ≥ N <;> simp_all
    by_cases h : 0 ≤ n <;> simp [h]
    · exact hN n.toNat (by simp [h, hn])
    · omega

/-- 例 5.2.5 -/
example : ¬(0.1 : ℚ).CloseSeq ((fun n : ℕ ↦ (1 : ℚ) + 10 ^ (-(n : ℤ) - 1)) : Sequence)
    ((fun n : ℕ ↦ (1 : ℚ) - 10 ^ (-(n : ℤ) - 1)) : Sequence) := by
  rw [Rat.closeSeq_def]
  push Not
  use 0; simp_all
  unfold Rat.Close
  norm_num

example : (0.1 : ℚ).EventuallyClose ((fun n : ℕ ↦ (1 : ℚ) + 10 ^ (-(n : ℤ) - 1)) : Sequence)
    ((fun n : ℕ ↦ (1 : ℚ) - 10 ^ (-(n : ℤ) - 1)) : Sequence) := by
  use 1
  rw [Rat.closeSeq_def]
  intro n; simp_all
  intro hn; unfold Rat.Close
  simp [show 0 ≤ n by omega]
  rw [show -n - 1 = -(n + 1) by grind, zpow_neg]
  have : (10 : ℚ) ^ (n + 1) ≥ 100 := by
    change 10 ^ (2 : ℤ) ≤ (10 : ℚ) ^ (n + 1)
    gcongr; decide; omega
  have : ((10 : ℚ) ^ (n + 1))⁻¹ ≤ 100⁻¹ := by gcongr
  ring; grind

example : (0.01 : ℚ).EventuallyClose ((fun n : ℕ ↦ (1 : ℚ) + 10 ^ (-(n : ℤ) - 1)) : Sequence)
    ((fun n : ℕ ↦ (1 : ℚ) - 10 ^ (-(n : ℤ) - 1)) : Sequence) := by
  use 2
  rw [Rat.closeSeq_def]
  intro n; simp_all
  intro hn; unfold Rat.Close
  simp [show 0 ≤ n by omega]
  rw [show -n - 1 = -(n + 1) by grind, zpow_neg]
  have : (10 : ℚ) ^ (n + 1) ≥ 1000 := by
    change 10 ^ (3 : ℤ) ≤ (10 : ℚ) ^ (n + 1)
    gcongr; decide; omega
  have : ((10 : ℚ) ^ (n + 1))⁻¹ ≤ 1000⁻¹ := by gcongr
  ring; grind

/--
定义 5.2.6 等价序列

两个序列$`(a_n)_{n = 0}^\infty`和$`(b_n)_{n = 0}^\infty`是*等价*的，当且仅当对于每一个有理数$`ε > 0`，序列$`(a_n)_{n = 0}^\infty`和$`(b_n)_{n = 0}^\infty`是最终$`ε`-接近的。
换言之，$`a_0, a_1, a_2, \cdots`和$`b_0, b_1, b_2, \cdots`是等价的，当且仅当对于每一个有理数$`ε > 0`，存在一个$`N ≥ 0`使得$`|a_n - b_n| ≤ ε`对所有的$`n ≥ N`均成立。
-/
abbrev Sequence.Equiv (a b : ℕ → ℚ) : Prop :=
  ∀ ε > (0 : ℚ), ε.EventuallyClose (a : Sequence) (b : Sequence)

lemma Sequence.equiv_def (a b : ℕ → ℚ) :
  Equiv a b ↔ ∀ (ε : ℚ), ε > 0 → ε.EventuallyClose (a : Sequence) (b : Sequence) := by rfl

lemma Sequence.equiv_iff (a b : ℕ → ℚ) : Equiv a b ↔ ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - b n| ≤ ε := by
  rw [equiv_def]
  constructor <;> intro h ε hε
  · specialize h ε hε
    rwa [Rat.eventaullyClose_iff] at h
  · rw [Rat.eventaullyClose_iff]
    exact h ε hε

/--
命题 5.2.8

设$`(a_n)_{n = 1}^\infty`和$`(b_n)_{n = 1}^\infty`是两个序列，其中$`a_n = 1 + 10^{-n}, b_n = 1 - 10^{-n}`.
那么序列$`(a_n)_{n = 1}^\infty`和$`(b_n)_{n = 1}^\infty`是等价的。

注：此命题断定了$`1.0000\cdots = 0.9999\cdots`.
-/
lemma Sequence.equiv_example :
    Equiv (fun n : ℕ ↦ (1 : ℚ) + 10 ^ (-(n : ℤ) - 1)) (fun n : ℕ ↦ (1 : ℚ) - 10 ^ (-(n : ℤ) - 1)) := by
  set a := fun n : ℕ ↦ (1 : ℚ) + 10 ^ (-(n : ℤ) - 1)
  set b := fun n : ℕ ↦ (1 : ℚ) - 10 ^ (-(n : ℤ) - 1)
  rw [equiv_iff]
  intro ε hε
  have hab (n : ℕ) : |a n - b n| = 2 * 10 ^ (-(n : ℤ) - 1) := calc
    _ = |((1 : ℚ) + 10 ^ (-(n : ℤ) - 1)) - ((1 : ℚ) - 10 ^ (-(n : ℤ) - 1))| := rfl
    _ = |2 * (10 : ℚ) ^ (-(n : ℤ) - 1)| := by ring_nf
    _ = _ := abs_of_nonneg (by positivity)
  have hab' (N : ℕ) : ∀ n ≥ N, |a n - b n| ≤ 2 * 10 ^ (-(N : ℤ) - 1) := by
    intro n hn; rw [hab n]; gcongr; norm_num
  have hN : ∃ N : ℕ, 2 * (10 : ℚ) ^ (-(N : ℤ) - 1) ≤ ε := by
    have hN' (N : ℕ) : 2 * (10 : ℚ) ^ (-(N : ℤ) - 1) ≤ 2 / (N + 1) := calc
      _ = 2 / (10 : ℚ) ^ (N + 1) := by
        field_simp
        simp [← Section_4_3.pow_eq_zpow, ← zpow_add₀ (show 10 ≠ (0 : ℚ) by norm_num)]
      _ ≤ _ := by
        gcongr
        apply le_trans _ (pow_le_pow_left₀ (show 0 ≤ (2 : ℚ) by norm_num)
          (show (2 : ℚ) ≤ 10 by norm_num) _)
        convert Nat.cast_le.mpr (Section_4_3.two_pow_geq (N + 1)) using 1 <;> try infer_instance
        all_goals simp
    choose N hN using exists_nat_gt (2 / ε)
    refine ⟨N, (hN' N).trans ?_⟩
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hN
    grind [mul_comm]
  choose N hN using hN; use N; intro n hn
  linarith [hab' N n hn]

/--
习题 5.2.1
-/
theorem Sequence.isCauchy_of_equiv {a b : ℕ → ℚ} (hab : Equiv a b) :
    (a : Sequence).IsCauchy ↔ (b : Sequence).IsCauchy := by
  rw [equiv_iff] at hab
  constructor <;>
  · intro h ε hε
    specialize h (ε / 3) (by simp [hε])
    specialize hab (ε / 3) (by simp [hε])
    obtain ⟨N1, hab⟩ := hab
    obtain ⟨N2, hN2, h⟩ := h
    use max (max N1 N2) (b : Sequence).n₀; simp
    intro n hn m hm
    simp at hn hm
    lift n to ℕ using (by omega)
    lift m to ℕ using (by omega)
    specialize h n (by simp [hn]) m (by simp [hm])
    simp_all [Rat.Close]; grind

/--
习题 5.2.2
-/
theorem Sequence.isBounded_of_eventuallyClose {ε : ℚ} {a b : ℕ → ℚ} (hab : ε.EventuallyClose a b) :
    (a : Sequence).IsBounded ↔ (b : Sequence).IsBounded := by
  have {ε : ℚ} {a b : ℕ → ℚ} (hab : ε.EventuallyClose a b) : (a : Sequence).IsBounded → (b : Sequence).IsBounded := by
    intro ⟨Ma, hMa, ha⟩
    obtain ⟨N, hab⟩ := hab
    obtain ⟨Mb, hMb, hb⟩ := IsBounded.finite (n := N.toNat) (b ·)
    use max Mb (Ma + ε); simp [hMb]
    intro n
    specialize ha n
    by_cases hN : N ≤ 0
    · by_cases hn : 0 ≤ n
      · lift n to ℕ using hn
        specialize hab n (by simp; omega) (by simp; omega)
        unfold Rat.Close at hab
        simp_all; grind
      · simp [hn]; exact Or.inl hMb
    · by_cases hn : n ≥ N
      · lift n to ℕ using (by omega)
        specialize hab n (by simp; omega) (by simp; omega)
        unfold Rat.Close at hab
        simp_all; grind
      · specialize hb ⟨n.toNat, by omega⟩
        simp; grind
  refine ⟨this hab, ?_⟩
  exact this (show ε.EventuallyClose b a by
    obtain ⟨N, hab⟩ := hab
    use N; rw [Rat.closeSeq_def] at *
    unfold Rat.Close at *; grind
  )

end Chapter5
