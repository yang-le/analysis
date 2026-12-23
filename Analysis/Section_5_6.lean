import Mathlib.Tactic
import Analysis.Section_5_5

namespace Chapter5

/--
定义 5.6.1 实数的自然数次幂

设$`x`是一个实数，为了把$`x`升到$`0`次幂，我们定义$`x^0 := 1`.
现在递归地假设对于某个自然数$`n`已经定义了$`x^n`，那么我们定义$`x^{n + 1} := x^n × x`.
-/
lemma Real.pow_zero (x : Real) : x ^ 0 = 1 := rfl

lemma Real.pow_succ (x : Real) (n : ℕ) : x ^ (n + 1) = (x ^ n) * x := rfl

lemma Real.pow_of_coe (q : ℚ) (n : ℕ) : (q : Real) ^ n = (q ^ n : ℚ) := by induction' n with n hn <;> simp

theorem Real.pow_add (x : Real) (m n : ℕ) : x ^ n * x ^ m = x ^ (n + m) := by
  induction n with
  | zero => rw [pow_zero, one_mul, zero_add]
  | succ n ih => rw [pow_succ, mul_comm _ x, mul_assoc, ih, mul_comm, ← pow_succ, add_assoc, add_comm m, ← add_assoc]

theorem Real.pow_mul (x : Real) (m n : ℕ) : (x ^ n) ^ m = x ^ (n * m) := by ring

theorem Real.mul_pow (x y : Real) (n : ℕ) : (x * y) ^ n = x ^ n * y ^ n := by ring

theorem Real.pow_eq_zero (x : Real) (n : ℕ) (hn : 0 < n) : x ^ n = 0 ↔ x = 0 := by simp; omega

theorem Real.pow_nonneg {x : Real} (n : ℕ) (hx : x ≥ 0) : x ^ n ≥ 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; nlinarith

theorem Real.pow_pos {x : Real} (n : ℕ) (hx : x > 0) : x ^ n > 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; nlinarith

theorem Real.pow_ge_pow (x y : Real) (n : ℕ) (hxy : x ≥ y) (hy : y ≥ 0) : x ^ n ≥ y ^ n := by gcongr

theorem Real.pow_gt_pow (x y : Real) (n : ℕ) (hxy : x > y) (hy : y ≥ 0) (hn : n > 0) : x ^ n > y ^ n := by gcongr

theorem Real.pow_abs (x : Real) (n : ℕ) : |x| ^ n = |x ^ n| := by simp

/--
定义 5.6.2 实数的整数次幂

设$`x`是一个非零实数，那么对任意的负整数$`-n`，我们定义$`x^{-n} := 1 / x^n`.
-/
lemma Real.pow_eq_pow (x : Real) (n : ℕ) : x ^ (n : ℤ) = x ^ n := by rfl

@[simp]
lemma Real.zpow_zero (x : Real) : x ^ (0 : ℤ) = 1 := by rfl

lemma Real.zpow_neg {x : Real} (n : ℕ) : x ^ (-n : ℤ) = 1 / (x ^ n) := by simp

theorem Real.zpow_add (x : Real) (n m : ℤ) (hx : x ≠ 0) : x ^ n * x ^ m = x ^ (n + m) := by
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
          show (-1 : ℤ) - m + n = k by grind, pow_eq_pow]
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

theorem Real.zpow_mul (x : Real) (n m : ℤ) : (x ^ n) ^ m = x ^ (n * m) := by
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

theorem Real.mul_zpow (x y : Real) (n : ℤ) : (x * y) ^ n = x ^ n * y ^ n := by
  cases n with
  | ofNat n => simp [mul_pow]
  | negSucc n => simp; field_simp; ring;

theorem Real.zpow_pos {x : Real} (n : ℤ) (hx : x > 0) : x ^ n > 0 := by
  cases n with
  | ofNat n => simp [pow_pos _ hx]
  | negSucc n => simp [pow_pos _ (by omega)]

theorem Real.zpow_ge_zpow {x y : Real} {n : ℤ} (hxy : x ≥ y) (hy : y ≥ 0) (hn : n > 0) : x ^ n ≥ y ^ n := by
  cases n with
  | ofNat n => simp [pow_ge_pow x y n hxy (by grind)]
  | negSucc n => contradiction

theorem Real.zpow_ge_zpow_ofneg {x y : Real} {n : ℤ} (hxy : x ≥ y) (hy : y > 0) (hn : n < 0) : x ^ n ≤ y ^ n := by
  cases n with
  | ofNat n => contradiction
  | negSucc n =>
    have := pow_pos (n + 1) (show x > 0 by grind)
    simp; field_simp; exact pow_ge_pow _ _ _ hxy (by grind)

theorem Real.zpow_inj {x y : Real} {n : ℤ} (hx : x > 0) (hy : y > 0) (hn : n ≠ 0) (hxy : x ^ n = y ^ n) : x = y := by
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

theorem Real.zpow_abs (x : Real) (n : ℤ) : |x| ^ n = |x ^ n| := by simp

/--
定义 5.6.4

设$`x ≥ 0`是一个非负实数，且$`n ≥ 1`是一个正整数，我们定义$`x^{1 / n}`（也称作$`x`的*$`n`次根*）为
$$`x^{1 / n} := \sup\{y ∈ ℝ : y ≥ 0 ∧ y^n ≤ x\}`
我们一般把$`x^{1 / 2}`写作$`\sqrt x`.
-/
noncomputable abbrev Real.root (x : Real) (n : ℕ) : Real := sSup {y : Real | y ≥ 0 ∧ y ^ n ≤ x}

noncomputable abbrev Real.sqrt (x : Real) := x.root 2

/--
引理 5.6.5 $`n`次根的存在性

设$`x ≥ 0`是一个非负实数，且$`n ≥ 1`是一个正整数，那么集合$`E := \{y ∈ ℝ : y ≥ 0 ∧ y^n ≤ x\}`是非空的并且有上界。
特别地，$`x^{1 / n}`是一个实数。
-/
theorem Real.rootset_nonempty {x : Real} (hx : x ≥ 0) (n : ℕ) (hn : n ≥ 1) : {y : Real | y ≥ 0 ∧ y ^ n ≤ x}.Nonempty := by
  use 0
  simp [show (0 : Real) ^ n = 0 by simp; linarith, hx]

theorem Real.rootset_bddAbove {x : Real} (n : ℕ) (hn : n ≥ 1) : BddAbove {y : Real | y ≥ 0 ∧ y ^ n ≤ x} := by
  rw [_root_.bddAbove_def]
  obtain h | h := le_or_gt x 1
  · use 1; intro y hy; simp at hy
    by_contra! hy'
    replace hy' : 1 < y ^ n := calc
      1 < y := hy'
      _ = y ^ 1 := by simp
      _ ≤ y ^ n := by gcongr; exact le_of_lt hy'
    linarith
  use x; intro y hy; simp at hy
  by_contra! hy'
  replace hy' : x < y ^ n := calc
    x < y := hy'
    _ = y ^ 1 := by simp
    _ ≤ y ^ n := by gcongr; exact le_of_lt (h.trans hy')
  linarith

/--
引理 5.6.6

设$`x, y ≥ 0`是非负实数，且$`n, m ≥ 1`是正整数。
1. $`y = x^{1 / n}`当且仅当$`y^n = x`
2. $`x^{1 / n}`是一个非负实数
3. $`x > y`当且仅当$`x^{1 / n} > y^{1 / n}`
4. 如果$`x > 1`，那么$`x^{1 / k}`是关于$`k`的一个减函数。如果$`x < 1`，那么$`x^{1 / k}`是关于$`k`的一个增函数。如果$`x = 1`，那么对于所有的$`k`均有$`x^{1 / k} = 1`
5. $`(xy)^{1 / n} = x^{1 / n}y^{1 / n}`
6. $`(x^{1 / n})^{1 / m} = x^{1 / nm}`
-/
theorem Real.eq_root_iff_pow_eq {x y : Real} (hx : x ≥ 0) (hy : y ≥ 0) {n : ℕ} (hn : n ≥ 1) :
    y = x.root n ↔ y ^ n = x := by
  simp [root]
  constructor
  · intro hsup
    set E := {y : Real | 0 ≤ y ∧ y ^ n ≤ x}
    have hbdd : BddAbove E := rootset_bddAbove _ hn
    have hnon : E.Nonempty := rootset_nonempty hx _ hn
    have claim3 : IsLUB E y := by grind [ExtendedReal.sSup_of_bounded]
    obtain h | h | h := trichotomous' (y ^ n) x
    · have : ∃ ε, 0 < ε ∧ ε < y ∧ (y - ε) ^ n > x := by
        have hy : y > 0 := by
          by_contra!
          have : y = 0 := by grind
          rw [this, show (0 : Real) ^ n = 0 by simp; omega] at h
          linarith
        set ε := min (y / 2) ((y ^ n - x) / (2 * n * y ^ (n - 1)))
        have hε1 : ε ≤ y / 2 := min_le_left _ _
        have hε1' : ε < y := calc
          _ ≤ y / 2 := hε1
          _ < y := by simp [hy]
        have hε2 : ε ≤ (y ^ n - x) / (2 * n * y ^ (n - 1)) := min_le_right _ _
        refine ⟨ε, by positivity, hε1', ?_⟩
        have : ∀ n : ℕ, ∀ y ε : Real, y > 0 → ε < y → (y - ε) ^ n ≥ y ^ n - n * y ^ (n - 1) * ε := by
          intro n y ε _ _
          induction n with
          | zero => simp
          | succ n _ =>
            rw [pow_succ]
            calc
              _ ≥ (y ^ n - n * y ^ (n - 1) * ε) *  (y - ε) := by gcongr
              _ = y ^ (n + 1) - (n + 1) * y ^ n * ε + n * y ^ (n - 1) * ε ^ 2 := by
                ring; simp
                by_cases hn : n = 0
                · left; right; assumption
                · left; left; rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
              _ ≥ y ^ (n + 1) - (n + 1) * y ^ n * ε := by simp; positivity
              _ = _ := by simp
        calc
          _ ≥ y ^ n - n * y ^ (n - 1) * ε := this _ _ _ hy hε1'
          _ ≥ y ^ n - n * y ^ (n - 1) * ((y ^ n - x) / (2 * n * y ^ (n - 1))) := by gcongr
          _ = (y ^ n + x) / 2 := by field_simp; ring
          _ > x := by linarith
      choose ε _ hε2 hε3 using this
      have : y - ε ∈ upperBounds E := by
        simp [upperBound_def, E]
        intro _ _ hx'2
        have := hx'2.trans (le_of_lt hε3)
        contrapose! this
        exact pow_gt_pow _ _ _ this (by simp [le_of_lt hε2]) (by omega)
      have : y ≤ y - ε := by grind [isLUB_def]
      linarith
    · have : ∃ ε, 0 < ε ∧ (y + ε) ^ n < x := by
        set ε := min 1 ((x - y ^ n) / (2 * n * (y + 1) ^ (n - 1)))
        have hε1 : ε ≤ 1 := min_le_left _ _
        have hε2 : ε ≤ (x - y ^ n) / (2 * n * (y + 1) ^ (n - 1)) := min_le_right _ _
        refine ⟨ε, by positivity, ?_⟩
        have : ∀ n : ℕ, ∀ y ε : Real, y ≥ 0 → ε ≥ 0 → (y + ε) ^ n ≤ y ^ n + n * (y + ε) ^ (n - 1) * ε := by
          intro n y ε _ _
          induction n with
          | zero => simp
          | succ n _ =>
            rw [pow_succ]
            calc
              _ ≤ (y ^ n + n * (y + ε) ^ (n  - 1) * ε) * (y + ε) := by gcongr
              _ = y ^ n * (y + ε) + n * (y + ε) ^ (n - 1) * ε * (y + ε) := by rw [add_mul]
              _ = y ^ n * (y + ε) + n * (y + ε) ^ n * ε := by
                by_cases hn : n = 0
                · simp [hn]
                · rw [mul_assoc, mul_comm ε _, mul_assoc, ← mul_assoc _ _ ε, ← pow_succ, Nat.sub_add_cancel (by omega), ← mul_assoc]
              _ ≤ y ^ (n + 1) + (y + ε) ^ n * ε + n * (y + ε) ^ n * ε := by rw [mul_add, pow_succ]; gcongr; linarith
              _ = _ := by simp; ring
        calc
          _ ≤ y ^ n + n * (y + ε) ^ (n - 1) * ε := this _ _ _ hy (by positivity)
          _ ≤ y ^ n + n * (y + 1) ^ (n - 1) * ((x - y ^ n) / (2 * n * (y + 1) ^ (n - 1))) := by gcongr
          _ = (y ^ n + x) / 2 := by field_simp; ring
          _ < x := by linarith
      choose ε _ _ using this
      have : y + ε ≤ y := claim3.1 (by grind)
      linarith
    · assumption
  · intro hy'
    set E := {y : Real | 0 ≤ y ∧ y ^ n ≤ x}
    have hbdd : BddAbove E := rootset_bddAbove _ hn
    have hnon : E.Nonempty := rootset_nonempty hx _ hn
    apply LUB_unique ?_ (ExtendedReal.sSup_of_bounded hnon hbdd)
    rw [isLUB_def]
    constructor
    · simp [upperBound_def]
      rintro x' ⟨hx'1, hx'2⟩
      rw [← hy'] at hx'2
      contrapose! hx'2
      exact pow_gt_pow _ _ _ hx'2 hy (by omega)
    · intro M' hM'
      simp [upperBound_def] at hM'
      have : y ∈ E := by simp [E, hy, hy']
      exact hM' _ this

theorem Real.root_nonneg {x : Real} (hx : x ≥ 0) {n : ℕ} (hn : n ≥ 1) : x.root n ≥ 0 := by
  simp [root]
  set E := {y : Real | 0 ≤ y ∧ y ^ n ≤ x}
  have hbdd : BddAbove E := rootset_bddAbove _ hn
  have hnon : E.Nonempty := rootset_nonempty hx _ hn
  have hsup : IsLUB E (sSup E) := by grind [ExtendedReal.sSup_of_bounded]
  by_contra!
  have : 0 ∈ E := by simp [E, show (0 : Real) ^ n = 0 by simp; omega, hx]
  have : 0 < sSup E := by grind [upperBound_def, hsup.1]
  linarith

theorem Real.root_pos {x : Real} (hx : x ≥ 0) {n : ℕ} (hn : n ≥ 1) : x.root n > 0 ↔ x > 0 := by
  simp [root]
  set E := {y : Real | 0 ≤ y ∧ y ^ n ≤ x}
  have hbdd : BddAbove E := rootset_bddAbove _ hn
  have hnon : E.Nonempty := rootset_nonempty hx _ hn
  have hsup : IsLUB E (sSup E) := by grind [ExtendedReal.sSup_of_bounded]
  constructor
  · intro hroot
    by_contra
    have : x = 0 := by grind
    have : 0 ∈ upperBounds E := by
      intro x' hx'
      simp [E, this] at hx'
      by_contra!
      have : 0 < x' ^ n := calc
        _ = (0 : Real) ^ n := by rw [show (0 : Real) ^ n = 0 by simp; omega]
        _ < _ := by gcongr
      linarith
    grind [isLUB_def]
  · intro hx
    by_contra!
    set ε := min (1 / 2) (x / 2)
    have hε : ε > 0 := by positivity
    have : ε ∈ E := by
      simp [E, le_of_lt hε]
      by_cases hx : x < 1
      · have : ∀ n : ℕ, ∀ ε x : Real, n ≥ 1 → ε > 0 → x ≥ 0 → x < 1 → ε ≤ x / 2 → ε ^ n ≤ x := by
          intro n ε x hn hε1 hx1 hx2 hε2
          induction n with
          | zero => linarith
          | succ n ih =>
            by_cases hn : n = 0
            · simp [hn]; linarith
            · specialize ih (by omega)
              rw [pow_succ]; nlinarith
        exact this _ _ _ hn hε (by assumption) hx (min_le_right _ _)
      · have : ε ≤ 1 / 2 := min_le_left _ _
        calc
          ε ^ n ≤ 1 ^ n := by gcongr; linarith
          _ ≤ x := by simpa using hx
    have : ε < sSup E := by grind [upperBound_def, hsup.1]
    linarith

theorem Real.pow_of_root {x : Real} (hx : x ≥ 0) {n : ℕ} (hn : n ≥ 1) : (x.root n) ^ n = x := by
  rw [← eq_root_iff_pow_eq hx (root_nonneg hx hn) hn]

theorem Real.root_of_pow {x : Real} (hx : x ≥ 0) {n : ℕ} (hn : n ≥ 1) : (x ^ n).root n = x := by
  symm; rw [eq_root_iff_pow_eq (x := x ^ n) (by
    rw [← show (0 : Real) ^ n = 0 by simp; omega]
    gcongr
  ) hx hn]

theorem Real.root_mono {x y : Real} (hx : x ≥ 0) (hy : y ≥ 0) {n : ℕ} (hn : n ≥ 1) : x > y ↔ x.root n > y.root n := by
  constructor
  · intro hxy
    rw [← pow_of_root hx hn, ← pow_of_root hy hn] at hxy
    contrapose! hxy
    exact pow_ge_pow _ _ _ hxy (root_nonneg hx hn)
  · intro hxy
    rw [← pow_of_root hx hn, ← pow_of_root hy hn]
    gcongr; exact root_nonneg hy hn

theorem Real.root_mono_of_gt_one {x : Real} (hx : x > 1) {k l : ℕ} (hkl : k > l) (hl : l ≥ 1) : x.root k < x.root l := by
  have : ∀ n : ℕ, n ≥ 1 → x.root n > 1 := by
    intro n hn
    rw [← root_of_pow (x := 1) (by simp) hn]
    simp; change x.root n > root 1 n
    rwa [← root_mono (by linarith) (by simp) hn]
  set y1 := x.root k
  set y2 := x.root l
  have hy1 : y1 ^ k = x := by simp [y1]; rw [pow_of_root (by linarith) (by omega)]
  have hy2 : y2 ^ l = x := by simp [y2]; rw [pow_of_root (by linarith) (by omega)]
  rw [← hy2] at hy1
  by_contra!
  have : y2 ^ l < y1 ^ k := calc
    _ ≤ y1 ^ l := by gcongr; grind
    _ < _ := by gcongr; grind
  linarith

theorem Real.root_mono_of_lt_one {x : Real} (hx0 : 0 < x) (hx : x < 1) {k l : ℕ} (hkl : k > l) (hl : l ≥ 1) : x.root k > x.root l := by
  have : ∀ n : ℕ, n ≥ 1 → x.root n < 1 := by
    intro n hn
    rw [← root_of_pow (x := 1) (by simp) hn]
    simp; change root 1 n > x.root n
    rwa [← root_mono (by simp) (by linarith) hn]
  set y1 := x.root k
  set y2 := x.root l
  have hy1 : y1 ^ k = x := by simp [y1]; rw [pow_of_root (by linarith) (by omega)]
  have hy2 : y2 ^ l = x := by simp [y2]; rw [pow_of_root (by linarith) (by omega)]
  rw [← hy2] at hy1
  by_contra!
  have : y1 ^ k < y2 ^ l := calc
    _ ≤ y2 ^ k := by gcongr; simp [y1, root_nonneg (le_of_lt hx0) (n := k) (by omega)]
    _ = y2 ^ l * y2 ^ (k - l) := by rw [pow_add]; congr; grind
    _ < y2 ^ l * 1 ^ (k - l) := by
      gcongr; simp [hy2, hx0]
      simp [y2, root_nonneg (le_of_lt hx0) (by omega)]
      omega; grind
    _ = _ := by simp
  linarith

theorem Real.root_mono_of_one {k : ℕ} (hk : k ≥ 1) : (1 : Real).root k = 1 := by
  nth_rw 1 [show 1 = (1 : Real) ^ k by simp]
  rw [root_of_pow (by simp) hk]

theorem Real.root_mul {x y : Real} (hx : x ≥ 0) (hy : y ≥ 0) {n : ℕ} (hn : n ≥ 1) : (x * y).root n = (x.root n) * (y.root n) := by
  symm
  rw [eq_root_iff_pow_eq (by nlinarith) (by nlinarith [root_nonneg hx hn, root_nonneg hy hn]) hn]
  ring; rw [pow_of_root (by linarith) hn, pow_of_root (by linarith) hn]

theorem Real.root_root {x : Real} (hx : x ≥ 0) {n m : ℕ} (hn : n ≥ 1) (hm : m ≥ 1) : (x.root n).root m = x.root (n * m) := by
  symm
  rw [eq_root_iff_pow_eq (root_nonneg hx hn) (root_nonneg hx (by nlinarith)) hm,
      eq_root_iff_pow_eq hx (by
        rw [← show (0 : Real) ^ m = 0 by simp; omega]
        gcongr; exact root_nonneg hx (by nlinarith)
      ) hn]
  ring; rw [pow_of_root hx (by nlinarith)]

theorem Real.root_one {x : Real} (hx : x > 0) : x.root 1 = x := by
  rw [show x.root 1 = (x.root 1) ^ 1 by simp, pow_of_root (le_of_lt hx) (by simp)]

theorem Real.pow_root_cancel {y z : Real} (hy : y > 0) (hz : z > 0) {n : ℕ} (hn : n ≥ 1) (h : y ^ n = z ^ n) : y = z := by
  rw [← root_of_pow (le_of_lt hy) hn, ← root_of_pow (le_of_lt hz) hn, h]

example : ¬(∀ (y : Real) (z : Real) (n : ℕ) (_ : n ≥ 1) (_ : y ^ n = z ^ n), y = z) := by
  simp; refine ⟨(-3), 3, 2, ?_, ?_, ?_⟩ <;> norm_num

/--
定义 5.6.7

设$`x > 0`是一个正实数，$`q`是一个有理数。为了定义$`x^q`，我们记$`q = a / b`，其中$`a`是整数且$`b`是正整数，并且定义
$$`x^q := (x^{1 / b})^a`
-/
noncomputable abbrev Real.ratPow (x : Real) (q : ℚ) : Real := (x.root q.den) ^ (q.num)

noncomputable instance Real.instRatPow : Pow Real ℚ where
  pow x q := x.ratPow q

theorem Rat.eq_quot (q : ℚ) : ∃ a : ℤ, ∃ b : ℕ, b > 0 ∧ q = a / b := by
  use q.num, q.den; have := q.den_nz
  refine ⟨by omega, (Rat.num_div_den q).symm⟩

/--
引理 5.6.8

设$`a, a'`是整数，$`b, b'`是正整数，并且满足$`a / b = a' / b'`. 设$`x`是一个正实数，那么$`(x^{1 / b'})^{a'} = (x^{1 / b})^a`.
-/
theorem Real.pow_root_eq_pow_root {a a' : ℤ} {b b' : ℕ} (hb : b > 0) (hb' : b' > 0) (hq : (a / b : ℚ) = (a' / b' : ℚ))
    {x : Real} (hx : x > 0) : (x.root b') ^ (a') = (x.root b) ^ (a) := by
  wlog ha : a > 0 generalizing a b a' b'
  · simp at ha
    obtain ha | ha := le_iff_lt_or_eq.mp ha
    · replace hq : ((-a : ℤ) / b : ℚ) = ((-a' : ℤ) / b' : ℚ) := by
        push_cast at *; ring_nf at *; simp [hq]
      specialize this hb hb' hq (by linarith)
      simpa [zpow_neg] using this
    have : a' = 0 := by
      simp [ha] at hq
      field_simp at hq
      simp at hq
      symm; exact_mod_cast hq
    simp_all
  have : a' > 0 := by
    field_simp at hq
    have : (b * a' : ℚ) > 0 := calc
      (b * a' : ℚ) = a * b' := by rw [← hq]
      _ > 0 := by exact_mod_cast (by nlinarith)
    have : b * a' > 0 := by exact_mod_cast this
    nlinarith
  field_simp at hq
  lift a to ℕ using by order
  lift a' to ℕ using by order
  norm_cast at *
  set y := x.root (a * b')
  have h1 : y = (x.root b').root a := by rw [root_root, mul_comm] <;> linarith
  have h2 : y = (x.root b).root a' := by rw [root_root, ← hq] <;> linarith
  have h3 : y ^ a = x.root b' := by rw [h1]; apply pow_of_root (root_nonneg _ _) <;> linarith
  have h4 : y ^ a' = x.root b := by rw [h2]; apply pow_of_root (root_nonneg _ _) <;> linarith
  rw [← h3, pow_mul, mul_comm, ← pow_mul, h4]

theorem Real.ratPow_def {x : Real} (hx : x > 0) (a : ℤ) {b : ℕ} (hb : b > 0) : x ^ (a / b : ℚ) = (x.root b) ^ a := by
  set q := (a / b : ℚ)
  convert pow_root_eq_pow_root hb _ _ hx
  · have := q.den_nz; omega
  rw [Rat.num_div_den q]

theorem Real.ratPow_eq_root {x : Real} (hx : x > 0) {n : ℕ} (hn : n ≥ 1) : x ^ (1 / n : ℚ) = x.root n := by
  convert ratPow_def hx 1 (by linarith); simp

theorem Real.ratPow_eq_pow {x : Real} (hx : x > 0) (n : ℤ) : x ^ (n : ℚ) = x ^ n := by
  convert ratPow_def hx n (b := 1) (by simp); simp
  nth_rw 2 [show x = x ^ 1 by simp]
  rw [root_of_pow (le_of_lt hx) (by simp)]

/--
引理 5.6.9

设$`x, y > 0`是正实数，且$`q`和$`r`是有理数。
1. $`x^q`是一个正实数。
2. $`x^{q + r} = x^qx^r`且$`(x^q)^r = x^{qr}`.
3. $`x^{-q} = 1 / x^q`.
4. 如果$`q > 0`，那么$`x > y`当且仅当$`x^q > y^q`.
5. 如果$`x > 1`，那么$`x^q > x^r`当且仅当$`q > r`. 如果$`x < 1`，那么$`x^q > x^r`当且仅当$`q < r`.
-/
theorem Real.ratPow_pos {x : Real} (hx : x > 0) (q : ℚ) : x ^ q > 0 := by
  change (x.root q.den) ^ (q.num) > 0
  have : x.root q.den > 0 := (root_pos (le_of_lt hx) (by have := q.den_nz; omega)).mpr hx
  cases q.num with
  | ofNat n =>
    by_cases h : n = 0
    · simp [h]
    · simp; rw [← show 0 ^ n = (0 : Real) by simp; omega]; gcongr
  | negSucc n =>
    simp; rw [← show 0 ^ (n + 1) = (0 : Real) by simp]; gcongr

theorem Real.ratPow_add {x : Real} (hx : x > 0) (q r : ℚ) : x ^ (q + r) = x ^ q * x ^ r := by
  obtain ⟨a1, b1, hb1, rfl⟩ := Rat.eq_quot q
  obtain ⟨a2, b2, hb2, rfl⟩ := Rat.eq_quot r
  field_simp
  have := ratPow_def hx (a1 * b2 + b1 * a2) (b := b1 * b2) (by nlinarith)
  push_cast at this
  rw [this, ← zpow_add _ _ _ (by linarith [(root_pos (le_of_lt hx) (n := b1 * b2) (by nlinarith)).mpr hx]),
      ← ratPow_def hx (a1 * b2) (by nlinarith), ← ratPow_def hx (b1 * a2) (by nlinarith)]
  push_cast
  rw [show (a1 : ℚ) * b2 / (b1 * b2) = a1 / b1 by field_simp,
      show (b1 : ℚ) * a2 / (b1 * b2) = a2 / b2 by field_simp]

theorem Real.ratPow_ratPow {x : Real} (hx : x > 0) (q r : ℚ) : (x ^ q) ^ r = x ^ (q * r) := by
  obtain ⟨a1, b1, hb1, rfl⟩ := Rat.eq_quot q
  obtain ⟨a2, b2, hb2, rfl⟩ := Rat.eq_quot r
  field_simp
  have := ratPow_def hx (a1 * a2) (b := b1 * b2) (by nlinarith)
  push_cast at this
  have hpos : x.root b1 ^ a1 > 0 := by
    rw [← ratPow_def hx a1 hb1]
    exact ratPow_pos hx _
  rw [ratPow_def hx a1 hb1, ratPow_def hpos a2 hb2, this, ← zpow_mul _ a1 a2]
  congr; symm
  rw [eq_root_iff_pow_eq (le_of_lt hpos) (by
    rw [← ratPow_def hx a1 (by nlinarith)]
    exact le_of_lt (ratPow_pos hx _)
  ) (by omega)]
  have := by exact_mod_cast (zpow_mul (x.root (b1 * b2)) a1 b2)
  rw [this, ← ratPow_def hx _ (by nlinarith), ← ratPow_def hx a1 hb1]
  push_cast
  rw [show (a1 : ℚ) * b2 / (b1 * b2) = a1 / b1 by field_simp]

theorem Real.ratPow_neg {x : Real} (hx : x > 0) (q : ℚ) : x ^ (-q) = 1 / x ^ q := by
  obtain ⟨a1, b1, hb1, rfl⟩ := Rat.eq_quot q
  rw [ratPow_def hx a1 hb1, show -(a1 / b1 : ℚ) = -a1 / b1 by ring,
      show 1 / x.root b1 ^ a1 = (x.root b1 ^ a1) ^ (-1 : ℤ) by simp,
      zpow_mul, ← ratPow_def hx (a1 * -1) hb1]
  simp

theorem Real.ratPow_mono {x y : Real} (hx : x > 0) (hy : y > 0) {q : ℚ} (h : q > 0) : x > y ↔ x ^ q > y ^ q := by
  obtain ⟨a1, b1, hb1, rfl⟩ := Rat.eq_quot q
  rw [ratPow_def hx a1 hb1, ratPow_def hy a1 hb1]
  constructor
  · intro hxy
    have hpos : a1 > 0 := by field_simp at h; simpa using h
    have := (root_mono (le_of_lt hx) (le_of_lt hy) (by linarith)).mp hxy
    have := zpow_ge_zpow (le_of_lt this) (root_nonneg (le_of_lt hy) hb1) hpos
    have : x.root b1 ^ a1 ≠ y.root b1 ^ a1 := by
      by_contra
      linarith [zpow_inj ((root_pos (le_of_lt hx) hb1).mpr hx) ((root_pos (le_of_lt hy) hb1).mpr hy) (by linarith) this]
    grind
  · intro hxy
    contrapose! hxy
    refine zpow_ge_zpow ?_ (root_nonneg (le_of_lt hx) hb1) (by field_simp at h; simpa using h)
    obtain hxy | hxy := le_of_lt_or_eq hxy
    · exact le_of_lt ((root_mono (le_of_lt hy) (le_of_lt hx) (by linarith)).mp hxy)
    · rw [hxy]

theorem Real.ratPow_mono_of_gt_one {x : Real} (hx : x > 1) {q r : ℚ} : x ^ q > x ^ r ↔ q > r := by
  constructor
  · intro h
    have : x ^ r > 0 := ratPow_pos (by linarith) r
    have : x ^ q * (1 / x ^ r) > 1 := by
      field_simp; assumption
    rw [← ratPow_neg (by linarith), ← ratPow_add (by linarith)] at this
    ring_nf at this
    change r < q
    rw [Rat.lt_iff_sub_pos]
    obtain ⟨a, b, hb, hqr⟩ := Rat.eq_quot (q - r)
    rw [hqr] at this ⊢
    rw [ratPow_def (by linarith) a hb] at this
    cases a with
    | ofNat a => by_contra; simp_all
    | negSucc a =>
      contrapose! this
      simp_all; field_simp
      nth_rw 2 [show (1 : Real) = 1 / 1 by simp]; gcongr
      rw [show (1 : Real) = 1 ^ (a + 1) by simp]; gcongr
      by_contra!
      have := (root_mono (x := x) (y := 1) (by linarith) (by simp) (n := b) (by omega)).mp hx
      rw [show (1 : Real) = 1 ^ b by simp, root_of_pow (by simp) (by omega)] at this
      linarith
  · intro h
    contrapose! h
    have : x ^ q > 0 := ratPow_pos (by linarith) q
    have : x ^ r * (1 / x ^ q) ≥ 1 := by
      field_simp; assumption
    rw [← ratPow_neg (by linarith), ← ratPow_add (by linarith)] at this
    ring_nf at this
    rw [Rat.le_iff_sub_nonneg]
    obtain ⟨a, b, hb, hqr⟩ := Rat.eq_quot (r - q)
    rw [hqr] at this ⊢
    rw [ratPow_def (by linarith) a hb] at this
    cases a with
    | ofNat a =>
      by_contra; simp_all
      field_simp at this
      simp at this
      linarith
    | negSucc a =>
      contrapose! this
      simp_all; field_simp
      nth_rw 2 [show (1 : Real) = 1 / 1 by simp]; gcongr
      rw [show (1 : Real) = 1 ^ (a + 1) by simp]; gcongr
      have := (root_mono (x := x) (y := 1) (by linarith) (by simp) (n := b) (by omega)).mp hx
      rwa [show (1 : Real) = 1 ^ b by simp, root_of_pow (by simp) (by omega)] at this

theorem Real.ratPow_mono_of_lt_one {x : Real} (hx0 : 0 < x) (hx : x < 1) {q r : ℚ} : x ^ q > x ^ r ↔ q < r := by
  constructor
  · intro h
    have : x ^ q > 0 := ratPow_pos (by linarith) q
    have : x ^ r * (1 / x ^ q) < 1 := by
      field_simp; assumption
    rw [← ratPow_neg (by linarith), ← ratPow_add (by linarith)] at this
    ring_nf at this
    rw [Rat.lt_iff_sub_pos]
    obtain ⟨a, b, hb, hqr⟩ := Rat.eq_quot (r - q)
    rw [hqr] at this ⊢
    rw [ratPow_def (by linarith) a hb] at this
    cases a with
    | ofNat a => by_contra; simp_all
    | negSucc a =>
      contrapose! this
      simp_all; field_simp
      rw [show (1 : Real) = 1 / 1 by simp]; gcongr
      rw [show (0 : Real) = 0 ^ (a + 1) by simp]; gcongr
      on_goal 2 => simp
      on_goal 2 => rw [show (1 : Real) = 1 ^ (a + 1) by simp]; gcongr
      on_goal 1 2 =>
        have := (root_mono (x := x) (y := 0) (by linarith) (by simp) (n := b) (by omega)).mp hx0
        rw [← (pow_eq_zero 0 b hb).mpr (by rfl), root_of_pow (by simp) (by omega)] at this
      assumption; exact le_of_lt this
      have := (root_mono (x := 1) (y := x) (by linarith) (le_of_lt hx0) (n := b) (by omega)).mp hx
      rw [show (1 : Real) = 1 ^ b by simp, root_of_pow (by simp) (by omega)] at this
      exact le_of_lt this
  · intro h
    contrapose! h
    have : x ^ r > 0 := ratPow_pos (by linarith) r
    have : x ^ q * (1 / x ^ r) ≤ 1 := by
      field_simp; assumption
    rw [← ratPow_neg (by linarith), ← ratPow_add (by linarith)] at this
    ring_nf at this
    rw [Rat.le_iff_sub_nonneg]
    obtain ⟨a, b, hb, hqr⟩ := Rat.eq_quot (q - r)
    rw [hqr] at this ⊢
    rw [ratPow_def (by linarith) a hb] at this
    cases a with
    | ofNat a => field_simp; simp
    | negSucc a =>
      contrapose! this
      simp_all
      rw [show (1 : Real) = 1⁻¹ by simp]; gcongr
      rw [show (0 : Real) = 0 ^ (a + 1) by simp]; gcongr
      on_goal 2 => rw [show (1 : Real) = 1 ^ (a + 1) by simp]; gcongr
      on_goal 1 2 =>
        have := (root_mono (x := x) (y := 0) (by linarith) (by simp) (n := b) (by omega)).mp hx0
        rw [← (pow_eq_zero 0 b hb).mpr (by rfl), root_of_pow (by simp) (by omega)] at this
      assumption; exact le_of_lt this
      have := (root_mono (x := 1) (y := x) (by linarith) (le_of_lt hx0) (n := b) (by omega)).mp hx
      rwa [show (1 : Real) = 1 ^ b by simp, root_of_pow (by simp) (by omega)] at this

theorem Real.ratPow_mul {x y : Real} (hx : x > 0) (hy : y > 0) (q : ℚ) : (x * y) ^ q = x ^ q * y ^ q := by
  obtain ⟨a1, b1, hb1, rfl⟩ := Rat.eq_quot q
  rw [ratPow_def hx a1 hb1, ratPow_def hy a1 hb1, ratPow_def (by nlinarith) a1 hb1,
      root_mul (le_of_lt hx) (le_of_lt hy) hb1, mul_zpow]

/--
习题 5.6.3
-/
theorem Real.pow_even (x : Real) {n : ℕ} (hn : Even n) : x ^ n ≥ 0 := by
  obtain ⟨n, rfl⟩ := hn
  rw [show n + n = n * 2 by ring, ← pow_mul]
  nlinarith

/--
习题 5.6.4
-/
theorem Real.abs_eq_sqrt (x : Real) : |x| = (x ^ 2).root 2 := by
  obtain h | h | h := x.trichotomous' 0
  · rw [root_of_pow (le_of_lt h) (by simp), _root_.abs_of_pos h]
  · rw [eq_root_iff_pow_eq (by nlinarith) (by simp) (by simp)]; simp
  · simp [h]
    rw [show (0 : Real) = 0 ^ 2 by simp, root_of_pow (by simp) (by simp)]
    simp

/--
习题 5.6.5
-/
theorem Real.max_ratPow {x y : Real} (hx : x > 0) (hy : y > 0) {q : ℚ} (hq : q > 0) :
    max (x ^ q) (y ^ q) = (max x y) ^ q := by
  wlog h : x ≥ y
  · specialize this hy hx hq (by linarith)
    rwa [max_comm, max_comm x _]
  obtain h | h := le_of_lt_or_eq h
  · have := (ratPow_mono hx hy hq).mp h
    grind
  · simp [h]

theorem Real.min_ratPow {x y : Real} (hx : x > 0) (hy : y > 0) {q : ℚ} (hq : q > 0) :
    min (x ^ q) (y ^ q) = (min x y) ^ q := by
  wlog h : x ≥ y
  · specialize this hy hx hq (by linarith)
    rwa [min_comm, min_comm x _]
  obtain h | h := le_of_lt_or_eq h
  · have := (ratPow_mono hx hy hq).mp h
    grind
  · simp [h]

theorem Real.max_ratPow_neg {x y : Real} (hx : x > 0) (hy : y > 0) {q : ℚ} (hq : q < 0) :
    max (x ^ q) (y ^ q) = (min x y) ^ q := by
  wlog h : x ≥ y
  · specialize this hy hx hq (by linarith)
    rwa [max_comm, min_comm]
  obtain h | h := le_of_lt_or_eq h
  · have : 1 / x ^ (-q) < 1 / y ^ (-q) := by
      gcongr
      exact ratPow_pos hy (-q)
      exact (ratPow_mono hx hy (q := -q) (by simp [hq])).mp h
    rw [show q = - -q by simp, ratPow_neg hx, ratPow_neg hy,
        max_eq_right_of_lt this, min_eq_right_of_lt h, ← ratPow_neg hy]
  · simp [h]

theorem Real.min_ratPow_neg {x y : Real} (hx : x > 0) (hy : y > 0) {q : ℚ} (hq : q < 0) :
    min (x ^ q) (y ^ q) = (max x y) ^ q := by
  wlog h : x ≥ y
  · specialize this hy hx hq (by linarith)
    rwa [min_comm, max_comm]
  obtain h | h := le_of_lt_or_eq h
  · have : 1 / x ^ (-q) < 1 / y ^ (-q) := by
      gcongr
      exact ratPow_pos hy (-q)
      exact (ratPow_mono hx hy (q := -q) (by simp [hq])).mp h
    rw [show q = - -q by simp, ratPow_neg hx, ratPow_neg hy,
        min_eq_left_of_lt this, max_eq_left_of_lt h, ← ratPow_neg hx]
  · simp [h]

example : ∀ (x : Real), x > 0 → x ^ (0 : ℚ) = 1 := by
  intro x hx
  have := Real.ratPow_eq_pow hx 0
  push_cast at this
  simp [this]

end Chapter5
