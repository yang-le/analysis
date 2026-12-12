import Mathlib.Tactic

def Rat.Close (ε : ℚ) (x y : ℚ) := |x - y| ≤ ε

namespace Section_4_3

/--
定义 4.3.1 绝对值

如果$`x`是一个有理数，那么$`x`的*绝对值*$`|x|`有如下定义：
若$`x`是正的，则$`|x| := x`；若$`x`是负的，则$`|x| := -x`：若$`x`为零，则$`|x| := 0`.
-/
abbrev abs (x : ℚ) : ℚ := if x > 0 then x else (if x < 0 then -x else 0)

theorem abs_of_pos {x : ℚ} (hx : 0 < x) : abs x = x := by grind

theorem abs_of_neg {x : ℚ} (hx : x < 0) : abs x = -x := by grind

theorem abs_of_zero : abs 0 = 0 := rfl

theorem abs_eq_abs (x : ℚ) : abs x = |x| := by grind

abbrev dist (x y : ℚ) := |x - y|

/--
定义 4.3.2 距离

设$`x, y`是有理数，量$`|x - y|`被称为$`x`和$`y`之间的*距离*，有时记作$`d(x, y)`，于是$`d(x, y) := |x - y|`.
-/
theorem dist_eq (x y : ℚ) : dist x y = |x - y| := rfl

/--
命题 4.3.3 绝对值和距离的基本性质

设$`x, y, z`是有理数。
1. （绝对值的非退化性）我们有$`|x| ≥ 0`. 另外，$`|x| = 0`当且仅当$`x`为零。
2. （绝对值的三角不等式）我们有$`|x + y| ≤ |x| + |y|`
3. 不等式$`-y ≤ x ≤ y`成立，当且仅当$`y ≥ |x|`. 特别地，$`-|x| ≤ x ≤ |x|`.
4. （绝对值的可乘性）$`|xy| = |x||y|`. 特别地，$`|-x| = |x|`.
5. （距离的非退化性）$`d(x, y) ≥ 0`. 另外，$`d(x, y) = 0`当且仅当$`x = y`.
6. （距离的对称性）$`d(x, y) = d(y, x)`.
7. （距离的三角不等式）$`d(x, z) ≤ d(x, y) + d(y, z)`.
-/
theorem abs_nonneg (x : ℚ) : |x| ≥ 0 := by grind

theorem abs_eq_zero_iff (x : ℚ) : |x| = 0 ↔ x = 0 := by grind

theorem abs_add (x y : ℚ) : |x + y| ≤ |x| + |y| := by grind

theorem abs_le_iff (x y : ℚ) : - y ≤ x ∧ x ≤ y ↔ |x| ≤ y := by grind

theorem le_abs (x : ℚ) : -|x| ≤ x ∧ x ≤ |x| := by grind

theorem abs_mul (x y : ℚ) : |x * y| = |x| * |y| := by grind

theorem abs_neg (x : ℚ) : |-x| = |x| := by grind

theorem dist_nonneg (x y : ℚ) : dist x y ≥ 0 := by grind

theorem dist_eq_zero_iff (x y : ℚ) : dist x y = 0 ↔ x = y := by grind

theorem dist_symm (x y : ℚ) : dist x y = dist y x := by grind

theorem dist_le (x y z : ℚ) : dist x z ≤ dist x y + dist y z := by grind

/--
定义 4.3.4 $`ε`-接近性

设$`ε > 0`是一个有理数，并且设$`x, y`是有理数。我们称$`y`是$`ε`-接近于$`x`的，当且仅当$`d(y, x) ≤ ε`.
-/
theorem close_iff (ε x y : ℚ) : ε.Close x y ↔ |x - y| ≤ ε := by rfl

/-- 例 4.3.6 -/
example : (0.1 : ℚ).Close (0.99 : ℚ) (1.01 : ℚ) := by rw [close_iff]; linarith

example : ¬(0.01 : ℚ).Close (0.99 : ℚ) (1.01 : ℚ) := by rw [close_iff]; linarith

example (ε : ℚ) (hε : ε > 0) : ε.Close 2 2 := by rw [close_iff]; grind

theorem close_refl (x : ℚ) : (0 : ℚ).Close x x := by rw [close_iff]; simp

/--
命题 4.3.7

设$`x, y, z, w`是有理数。
1. 如果$`x = y`，那么对任意的$`ε > 0`，$`x`都是$`ε`-接近$`y`的。反过来，如果对于任意的$`ε > 0`，$`x`都是$`ε`-接近$`y`的，那么$`x = y`.
2. 设$`ε > 0`，如果$`x`是$`ε`-接近$`y`的，那么$`y`也是$`ε`-接近$`x`的。
3. 设$`ε, δ > 0`，如果$`x`是$`ε`-接近$`y`的，并且$`y`是$`δ`-接近$`z`的，那么$`x`和$`z`是$`(ε + δ)`-接近的。
4. 设$`ε, δ > 0`，如果$`x`和$`y`是$`ε`-接近的，并且$`z`和$`w`是$`δ`-接近的，那么$`x + z`和$`y + w`是$`(ε + δ)`-接近的，并且$`x - z`和$`y - w`也是$`(ε + δ)`-接近的。
5. 设$`ε > 0`，如果$`x`是$`ε`-接近$`y`的，那么对任意的$`ε' > ε`，$`x`和$`y`也是$`ε'`-接近的。
6. 设$`ε > 0`，如果$`y`和$`z`都是$`ε`-接近$`x`的，并且$`w`位于$`y`和$`z`之间（即$`y ≤ w ≤ z`或$`z ≤ w ≤ y`），那么$`w`也是$`ε`-接近$`x`的。
7. 设$`ε > 0`，如果$`x`和$`y`是$`ε`-接近的，并且$`z`不为零，那么$`xz`和$`yz`是$`ε|z|`-接近的。
8. 设$`ε, δ > 0`，如果$`x`和$`y`是$`ε`-接近的，并且$`z`和$`w`是$`δ`-接近的，那么$`xz`和$`yw`是$`ε|z| + δ|x| + εδ`-接近的。
-/
theorem eq_if_close (x y : ℚ) : x = y ↔ ∀ ε : ℚ, ε > 0 → ε.Close x y := by
  refine ⟨by grind [close_iff], ?_⟩
  intro h
  by_contra
  let ε' := |x - y|
  have := h (ε' / 2) (show ε' / 2 > 0 by grind)
  grind [close_iff]

theorem close_symm (ε x y : ℚ) : ε.Close x y ↔ ε.Close y x := by grind [close_iff]

theorem close_trans {ε δ x y z : ℚ} (hxy : ε.Close x y) (hyz : δ.Close y z) :
  (ε + δ).Close x z := by grind [close_iff]

theorem add_close {ε δ x y z w : ℚ} (hxy : ε.Close x y) (hzw : δ.Close z w) :
  (ε + δ).Close (x + z) (y + w) := by grind [close_iff]

theorem sub_close {ε δ x y z w : ℚ} (hxy : ε.Close x y) (hzw : δ.Close z w) :
  (ε + δ).Close (x - z) (y - w) := by grind [close_iff]

theorem close_mono {ε ε' x y : ℚ} (hxy : ε.Close x y) (hε : ε' ≥ ε) :
  ε'.Close x y := by grind [close_iff]

theorem close_between {ε x y z w : ℚ} (hxy : ε.Close x y) (hxz : ε.Close x z)
  (hbetween : (y ≤ w ∧ w ≤ z) ∨ (z ≤ w ∧ w ≤ y)) : ε.Close x w := by grind [close_iff]

theorem close_mul_right {ε x y z : ℚ} (hxy : ε.Close x y) :
    (ε * |z|).Close (x * z) (y * z) := by
  rw [close_iff] at hxy
  rw [close_iff, ← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right hxy (abs_nonneg _)

theorem close_mul_mul {ε δ x y z w : ℚ} (hxy : ε.Close x y) (hzw : δ.Close z w) :
    (ε * |z| + δ * |x| + ε * δ).Close (x * z) (y * w) := by
  have hε : ε ≥ 0 := le_trans (abs_nonneg _) hxy
  set a := y - x
  have ha : y = x + a := by grind
  have haε : |a| ≤ ε := by rwa [close_symm, close_iff] at hxy
  set b := w - z
  have hb : w = z + b := by grind
  have hbδ : |b| ≤ δ := by rwa [close_symm, close_iff] at hzw
  have : y * w = x * z + a * z + x * b + a * b := by grind
  rw [close_symm, close_iff]
  calc
    _ = |a * z + b * x + a * b| := by grind
    _ ≤ |a * z + b * x| + |a * b| := abs_add _ _
    _ ≤ |a * z| + |b * x| + |a * b| := by grind [abs_add]
    _ = |a| * |z| + |b| * |x| + |a| * |b| := by grind [abs_mul]
    _ ≤ _ := by gcongr

theorem close_mul_mul' {ε δ x y z w : ℚ} (hxy : ε.Close x y) (hzw : δ.Close z w) :
    (ε * |z| + δ * |y|).Close (x * z) (y * w) := by
  have hε : ε ≥ 0 := le_trans (abs_nonneg _) hxy
  set a := x - y
  have ha : x = a + y := by grind
  have haε : |a| ≤ ε := by rwa [close_iff] at hxy
  set b := z - w
  have hb : w = z - b := by grind
  have hbδ : |b| ≤ δ := by rwa [close_iff] at hzw
  rw [close_iff, ha, hb]
  calc
    _ = |a * z + b * y| := by grind
    _ ≤ |a * z| + |b * y| := abs_add _ _
    _ = |a| * |z| + |b| * |y| := by grind
    _ ≤ _ := by gcongr

/--
定义 4.3.9 自然数次幂的指数运算

设$`x`是一个有理数，为了把$`x`升到$`0`次幂，我们定义$`x^0 := 1`；特别地，我们定义$`0^0 := 1`.
现在归纳性地假设对于某个自然数$`n`，$`x^n`已经被定义了，于是我们定义$`x^{n + 1} := x^n × x`.
-/
lemma pow_zero (x : ℚ) : x ^ 0 = 1 := _root_.pow_zero x

example : (0 : ℚ) ^ 0 = 1 := pow_zero 0

lemma pow_succ (x : ℚ) (n : ℕ) : x ^ (n + 1) = x ^ n * x := _root_.pow_succ x n

/--
命题 4.3.10 指数运算的性质I

设$`x, y`是有理数，并且设$`n`和$`m`是自然数。
1. 我们有$`x^nx^m = x^{n + m}, (x^n)^m = x^{nm}, (xy)^n = x^ny^n`.
2. 假设$`n > 0`，那么$`x^n = 0`当且仅当$`x = 0`.
3. 如果$`x ≥ y ≥ 0`，那么$`x^n ≥ y^n ≥ 0`. 如果$`x > y ≥ 0`并且$`n > 0`，那么$`x^n > y^n ≥ 0`.
4. 我们有$`|x^n| = |x|^n`.
-/
theorem pow_add (x : ℚ) (m n : ℕ) : x ^ n * x ^ m = x ^ (n + m) := by ring

theorem pow_mul (x : ℚ) (m n : ℕ) : (x ^ n) ^ m = x ^ (n * m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, pow_add, mul_add, mul_one]

theorem mul_pow (x y : ℚ) (n : ℕ) : (x * y) ^ n = x ^ n * y ^ n := by ring

theorem pow_eq_zero (x : ℚ) (n : ℕ) (hn : 0 < n) : x ^ n = 0 ↔ x = 0 := by
  induction n with
  | zero => contradiction
  | succ n ih => simp [pow_succ]; intros; assumption

theorem pow_nonneg {x : ℚ} (n : ℕ) (hx : x ≥ 0) : x ^ n ≥ 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ]; nlinarith

theorem pow_pos {x : ℚ} (n : ℕ) (hx : x > 0) : x ^ n > 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ]; nlinarith

theorem pow_ge_pow (x y : ℚ) (n : ℕ) (hxy : x ≥ y) (hy : y ≥ 0) : x ^ n ≥ y ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ]; exact mul_le_mul ih hxy hy (by grind [pow_nonneg])

theorem pow_gt_pow (x y : ℚ) (n : ℕ) (hxy : x > y) (hy : y ≥ 0) (hn : n > 0) : x ^ n > y ^ n := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases hy : y = 0
    · grind [pow_pos]
    · by_cases hn : n = 0
      · simp [hn, hxy]
      · simp [pow_succ]; exact mul_lt_mul (ih (by grind)) (by nlinarith) (by grind) (by grind [pow_nonneg])

theorem pow_abs (x : ℚ) (n : ℕ) : |x| ^ n = |x ^ n| := by simp

/--
定义 4.3.11 负整数次幂的指数运算

设$`x`是一个不为零的有理数，那么对任意的负整数$`-n`，我们定义$`x^{-n} := 1 / x^n`.
-/
theorem zpow_neg (x : ℚ) (n : ℕ) : x ^ (-(n : ℤ)) = 1 / (x ^ n) := by simp

example (x : ℚ) : x ^ (-3 : ℤ) = 1 / (x ^ 3) := zpow_neg x 3

example (x : ℚ) : x ^ (-3 : ℤ) = 1 / (x * x * x) := by convert zpow_neg x 3; ring

theorem pow_eq_zpow (x : ℚ) (n : ℕ) : x ^ (n : ℤ) = x ^ n := zpow_natCast x n

/--
命题 4.3.12 指数运算的性质II

设$`x, y`是不为零的有理数，并且设$`n`和$`m`是整数。
1. 我们有$`x^nx^m = x^{n + m}, (x^n)^m = x^{nm}, (xy)^n = x^ny^n`.
2. 如果$`x ≥ y > 0`，那么当$`n`为正数时有$`x^n ≥ y^n > 0`，当$`n`为负数时有$`0 < x^n ≤ y^n`.
3. 如果$`x, y ≥ 0, n ≠ 0`并且$`x^n = y^n`，那么$`x = y`.
4. 我们有$`|x^n| = |x|^n`.
-/
theorem zpow_add (x : ℚ) (n m : ℤ) (hx : x ≠ 0) : x ^ n * x ^ m = x ^ (n + m) := by
  have hmix (n m : ℕ) : x ^ n * x ^ (Int.negSucc m) = x ^ (n + Int.negSucc m) := by
    by_cases h : n ≤ m
    · obtain ⟨k, rfl⟩ := le_iff_exists_add.mp h
      simp [show Int.negSucc (n + k) = -n - k - 1 by grind]
      field_simp; ring;
      rw [show x ^ ((-1 : ℤ) - n - k) = 1 / x ^ (1 + n + k) by rw [← zpow_neg]; grind,
          show x ^ ((-1 : ℤ) - k) = 1 / x ^ (1 + k) by rw [← zpow_neg]; grind]
      field
    · have h : m ≤ n - 1 := by omega
      obtain ⟨k, hk⟩ := le_iff_exists_add.mp h
      simp [show Int.negSucc m = -m - 1 by grind]
      field_simp; ring
      rw [show x ^ ((-1 : ℤ) - m) = 1 / x ^ (1 + m) by rw [← zpow_neg]; grind,
          show (-1 : ℤ) - m + n = k by grind, pow_eq_zpow]
      field_simp; grind [pow_add]
  cases n with
  | ofNat n =>
    cases m with
    | ofNat m => simp [pow_add]; congr
    | negSucc m => simp [← hmix]
  | negSucc n =>
    cases m with
    | ofNat m => simp [add_comm _ (m : ℤ), ← hmix]; field_simp
    | negSucc m =>
      simp [show Int.negSucc n + Int.negSucc m = -n - m - 2 by grind,
            show x ^ (-n - m - (2 : ℤ)) = 1 / x ^ (n + m + 2) by rw [← zpow_neg]; grind]
      ring

theorem zpow_mul (x : ℚ) (n m : ℤ) : (x ^ n) ^ m = x ^ (n * m) := by
  cases n with
  | ofNat n =>
    cases m with
    | ofNat m => simp [pow_mul]; congr
    | negSucc m =>
      simp [pow_mul, show n * Int.negSucc m = - n * (m + 1) by grind]; congr
  | negSucc n =>
    cases m with
    | ofNat m =>
      simp [show Int.negSucc n * m = -(n + 1) * m by grind, pow_mul,
            show x ^ ((-1 + (-n : ℤ)) * m) = 1 / x ^ ((n + 1) * m) by rw [← zpow_neg]; grind]
    | negSucc m =>
      simp [pow_mul, show Int.negSucc n * Int.negSucc m = (n + 1) * (m + 1) by grind]
      congr

theorem mul_zpow (x y : ℚ) (n : ℤ) : (x * y) ^ n = x ^ n * y ^ n := by
  cases n with
  | ofNat n => simp [mul_pow]
  | negSucc n => simp; field_simp; ring;

theorem zpow_pos {x : ℚ} (n : ℤ) (hx : x > 0) : x ^ n > 0 := by
  cases n with
  | ofNat n => simp [pow_pos _ hx]
  | negSucc n => simp [pow_pos _ (by omega)]

theorem zpow_ge_zpow {x y : ℚ} {n : ℤ} (hxy : x ≥ y) (hy : y > 0) (hn : n > 0) : x ^ n ≥ y ^ n := by
  cases n with
  | ofNat n => simp [pow_ge_pow x y n hxy (by grind)]
  | negSucc n => contradiction

theorem zpow_ge_zpow_ofneg {x y : ℚ} {n : ℤ} (hxy : x ≥ y) (hy : y > 0) (hn : n < 0) : x ^ n ≤ y ^ n := by
  cases n with
  | ofNat n => contradiction
  | negSucc n =>
    have := pow_pos (n + 1) (show x > 0 by grind)
    simp; field_simp; exact pow_ge_pow _ _ _ hxy (by grind)

theorem zpow_inj {x y : ℚ} {n : ℤ} (hx : x > 0) (hy : y > 0) (hn : n ≠ 0) (hxy : x ^ n = y ^ n) : x = y := by
  cases n with
  | ofNat n =>
    simp at hxy
    by_contra
    wlog h : x > y
    · exact this hy hx _ hn hxy.symm (by grind) (by grind)
    · have := pow_gt_pow _ _ n h (by grind) (by grind)
      linarith
  | negSucc n =>
    simp at hxy
    by_contra
    wlog h : x > y
    · exact this hy hx _ hn hxy.symm (by grind) (by grind)
    · have := pow_gt_pow _ _ (n + 1) h (by grind) (by grind)
      linarith

theorem zpow_abs (x : ℚ) (n : ℤ) : |x| ^ n = |x ^ n| := by simp

/--
习题 4.3.5
-/
theorem two_pow_geq (N : ℕ) : 2 ^ N ≥ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · rw [hn]; simp
    · change 2 ^ n * 2 ≥ n + 1
      trans n * 2
      · simp [ih]
      · simp
        rw [lt_iff_exists_add]
        use n; omega

end Section_4_3
