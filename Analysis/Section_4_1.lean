import Mathlib.Tactic
import Mathlib.Algebra.Group.MinimalAxioms

namespace Section_4_1

/--
定义 4.1 整数

*整数*是形如$`a —— b`的表达式，其中$`a`和$`b`都是自然数。
两个整数被看作是相等的，$`a —— b = c —— d`，当且仅当$`a + d = c + b`。
令$`ℤ`表示由全体整数构成的集合。
-/
structure PreInt where
  minuend : ℕ
  substrahend : ℕ

instance PreInt.instSetoid : Setoid PreInt where
  r a b := a.minuend + b.substrahend = b.minuend + a.substrahend
  iseqv := {
    refl := by simp
    symm := by omega
    trans := by
      intro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩ h1 h2; simp_all
      have h3 := congrArg₂ (· + ·) h1 h2
      have : (a + f) + (c + d) = (e + b) + (c + d) := calc
        (a + f) + (c + d) = a + d + (c + f) := by abel
        _ = c + b + (e + d) := h3
        _ = (e + b) + (c + d) := by abel
      exact Nat.add_right_cancel this
  }

@[simp]
theorem PreInt.eq (a b c d : ℕ) : (⟨a, b⟩ : PreInt) ≈ ⟨c, d⟩ ↔ a + d = c + b := by rfl

abbrev Int := Quotient PreInt.instSetoid

abbrev Int.formalDiff (a b : ℕ) : Int := Quotient.mk PreInt.instSetoid ⟨a, b⟩

infix:100 " —— " => Int.formalDiff

theorem Int.eq (a b c d : ℕ) : a —— b = c —— d ↔ a + d = c + b :=
  ⟨Quotient.exact, by intro h; exact Quotient.sound h⟩

instance Int.decidableEq : DecidableEq Int := by
  intro a b
  have : ∀ (n : PreInt) (m : PreInt),
      Decidable (Quotient.mk PreInt.instSetoid n = Quotient.mk PreInt.instSetoid m) := by
    intro ⟨a, b⟩ ⟨c, d⟩
    rw [eq]
    exact decEq _ _
  exact Quotient.recOnSubsingleton₂ a b this

theorem Int.eq_diff (n : Int) : ∃ a b, n = a —— b := by apply n.ind _; intro ⟨a, b⟩; use a, b

/--
引理 4.1.3 加法是定义明确的

设$`a, b, a', b', c, d`是自然数。如果$`(a —— b) = (a' —— b')`，那么有$`(a —— b) + (c —— d) = (a' —— b') + (c —— d)`和
$`(c —— d) + (a —— b) = (c —— d) + (a' —— b')`. 因此加法是定义明确的运算（相等的输入给出相等的输出）。
-/
instance Int.instAdd : Add Int where
  add := Quotient.lift₂ (fun ⟨a, b⟩ ⟨c, d⟩ ↦ (a + c) —— (b + d)) (by
    intro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ h1 h2
    simp [eq] at *
    omega
  )

/--
定义 4.1.2 两个整数的和

$`(a —— b) + (c —— d) := (a + c) —— (b + d)`
-/
theorem Int.add_eq (a b c d : ℕ) : a —— b + c —— d = (a + c) —— (b + d) := Quotient.lift₂_mk _ _ _ _

/--
引理 4.1.3 乘法是定义明确的

设$`a, b, a', b', c, d`是自然数。如果$`(a —— b) = (a' —— b')`，那么有$`(a —— b) × (c —— d) = (a' —— b') × (c —— d)`和
$`(c —— d) × (a —— b) = (c —— d) × (a' —— b')`. 因此乘法是定义明确的运算（相等的输入给出相等的输出）。
-/
theorem Int.mul_congr_left (a b a' b' c d : ℕ) (h : a —— b = a' —— b') :
    (a * c + b * d) —— (a * d + b * c) = (a' * c + b' * d) —— (a' * d + b' * c) := by
  simp only [eq] at *
  calc
    _ = c * (a + b') + d * (a' + b) := by ring
    _ = c * (a' + b) + d * (a + b') := by rw [h]
    _ = _ := by ring

theorem Int.mul_congr_right (a b c d c' d' : ℕ) (h : c —— d = c' —— d') :
    (a * c + b * d) —— (a * d + b * c) = (a * c' + b * d') —— (a * d' + b * c') := by
  simp only [eq] at *
  calc
    _ = a * (c + d') + b * (c' + d) := by ring
    _ = a * (c' + d) + b * (c + d') := by rw [h]
    _ = _ := by ring

theorem Int.mul_congr {a b c d a' b' c' d' : ℕ} (h1 : a —— b = a' —— b') (h2 : c —— d = c' —— d') :
    (a * c + b * d) —— (a * d + b * c) = (a' * c' + b' * d') —— (a' * d' + b' * c') := by
  rw [mul_congr_left a b a' b' c d h1, mul_congr_right a' b' c d c' d' h2]

instance Int.instMul : Mul Int where
  mul := Quotient.lift₂ (fun ⟨a, b⟩ ⟨c, d⟩ ↦ (a * c + b * d) —— (a * d + b * c)) (by
    intro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ h1 h2
    exact mul_congr (Quotient.eq.mpr h1) (Quotient.eq.mpr h2)
  )

/--
定义 4.1.2 两个整数的乘积

$`(a —— b) × (c —— d) := (ac + bd) —— (ad + bc)`
-/
theorem Int.mul_eq (a b c d : ℕ) : a —— b * c —— d = (a * c + b * d) —— (a * d + b * c) := Quotient.lift₂_mk _ _ _ _

instance Int.instOfNat {n : ℕ} : OfNat Int n where
  ofNat := n —— 0

instance Int.instNatCast : NatCast Int where
  natCast n := n —— 0

theorem Int.ofNat_eq (n : ℕ) : ofNat(n) = n —— 0 := rfl

theorem Int.natCast_eq (n : ℕ) : (n : Int) = n —— 0 := rfl

@[simp]
theorem Int.natCast_ofNat (n : ℕ) : ((ofNat(n) : ℕ) : Int) = ofNat(n) := by rfl

@[simp]
theorem Int.ofNat_inj (n m : ℕ) : (ofNat(n) : Int) = (ofNat(m) : Int) ↔ ofNat(n) = ofNat(m) := by
  simp only [ofNat_eq, eq, add_zero]; rfl

@[simp]
theorem Int.natCast_inj (n m : ℕ) : (n : Int) = (m : Int) ↔ n = m := by
  simp only [natCast_eq, eq, add_zero]

example : 3 = 3 —— 0 := rfl

example : 3 = 4 —— 1 := by rw [Int.ofNat_eq, Int.eq]

lemma Int.cast_eq_0_iff_eq_0 (n : ℕ) : (n : Int) = 0 ↔ n = 0 := natCast_inj _ _

/--
定义 4.1.4 整数的负运算

如果$`(a —— b)`是一个整数，那么我们定义它的负数$`-(a —— b)`为整数$`(b —— a)`。
特别地，如果$`n = n —— 0`是一个正自然数，那么我们可以定义它的负数为$`-n = 0 —— n`.
-/
instance Int.instNeg : Neg Int where
  neg := Quotient.lift (fun ⟨a, b⟩ ↦ b —— a) (by
    intro ⟨a, b⟩ ⟨c, d⟩ h
    simp [eq] at *
    omega
  )

theorem Int.neg_eq (a b : ℕ) : -(a —— b) = b —— a := rfl

example : -(3 —— 5) = 5 —— 3 := rfl

abbrev Int.IsPos (x : Int) : Prop := ∃ (n : ℕ), n > 0 ∧ x = n

abbrev Int.IsNeg (x : Int) : Prop := ∃ (n : ℕ), n > 0 ∧ x = -n

/--
引理 4.1.5 整数的三歧性

设$`x`是一个整数，那么下述三个命题中恰好有一个为真:
1. $`x`是零
2. $`x`是正自然数$`n`
3. $`x`是正自然数$`n`的负数$`-n`
-/
theorem Int.trichotomous (x : Int) : x = 0 ∨ x.IsPos ∨ x.IsNeg := by
  obtain ⟨a, b, rfl⟩ := eq_diff x
  obtain h_lt | rfl | h_gt := _root_.trichotomous (r := LT.lt) a b
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt h_lt
    right; right; refine ⟨c + 1, by linarith, ?_⟩
    simp_rw [natCast_eq, neg_eq, eq]; abel
  · left; simp_rw [ofNat_eq, eq, add_zero, zero_add]
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt h_gt
  right; left; refine ⟨c + 1, by linarith, ?_⟩
  simp_rw [natCast_eq, eq]; abel

theorem Int.not_pos_zero (x : Int) : x = 0 ∧ x.IsPos → False := by
  rintro ⟨rfl, ⟨n, _, _⟩⟩; simp_all [← natCast_ofNat]

theorem Int.not_neg_zero (x : Int) : x = 0 ∧ x.IsNeg → False := by
  rintro ⟨rfl, ⟨n, _, hn⟩⟩; simp_rw [← natCast_ofNat, natCast_eq, neg_eq, eq] at hn
  linarith

theorem Int.not_pos_neg (x : Int) : x.IsPos ∧ x.IsNeg → False := by
  rintro ⟨⟨n, _, rfl⟩, ⟨m, _, hm⟩⟩; simp_rw [natCast_eq, neg_eq, eq] at hm
  linarith

/--
命题 4.1.6 整数的代数定律

设$`x, y, z`是整数，那么我们有
- $`x + y = y + x`
- $`(x + y) + z = x + (y + z)`
- $`x + 0 = 0 + x = x`
- $`x + (-x) = (-x) + x = 0`
- $`xy = yx`
- $`(xy)z = x(yz)`
- $`x1 = 1x = x`
- $`x(y + z) = xy + xz`
- $`(y + z)x = yx + zx`
-/
instance Int.instAddGroup : AddGroup Int :=
  AddGroup.ofLeftAxioms (by
    intro a b c
    obtain ⟨a1, a2, rfl⟩ := eq_diff a
    obtain ⟨b1, b2, rfl⟩ := eq_diff b
    obtain ⟨c1, c2, rfl⟩ := eq_diff c
    simp only [add_eq, Nat.add_assoc]
  ) (by
    intro a
    obtain ⟨a1, a2, rfl⟩ := eq_diff a
    change 0 —— 0 + a1 —— a2 = a1 —— a2
    simp [add_eq]
  ) (by
    intro a
    obtain ⟨a1, a2, rfl⟩ := eq_diff a
    change (a2 + a1) —— (a1 + a2) = 0 —— 0
    simp [eq, Nat.add_comm]
  )

instance Int.instAddCommGroup : AddCommGroup Int where
  add_comm := by
    intro a b
    obtain ⟨a1, a2, rfl⟩ := eq_diff a
    obtain ⟨b1, b2, rfl⟩ := eq_diff b
    simp [add_eq, Nat.add_comm]

instance Int.instCommMonoid : CommMonoid Int where
  mul_comm := by
    intro a b
    obtain ⟨a1, a2, rfl⟩ := eq_diff a
    obtain ⟨b1, b2, rfl⟩ := eq_diff b
    simp [mul_eq, Nat.mul_comm, Nat.add_comm]
  mul_assoc := by
    intro x y z
    obtain ⟨a, b, rfl⟩ := eq_diff x
    obtain ⟨c, d, rfl⟩ := eq_diff y
    obtain ⟨e, f, rfl⟩ := eq_diff z
    simp_rw [mul_eq]; congr 1 <;> ring
  one_mul := by
    intro a
    obtain ⟨a1, a2, rfl⟩ := eq_diff a
    change 1 —— 0 * a1 —— a2 = a1 —— a2
    simp [mul_eq]
  mul_one := by
    intro a
    obtain ⟨a1, a2, rfl⟩ := eq_diff a
    change a1 —— a2 * 1 —— 0 = a1 —— a2
    simp [mul_eq]

instance Int.instCommRing : CommRing Int where
  left_distrib := by
    intro a b c
    obtain ⟨a1, a2, rfl⟩ := eq_diff a
    obtain ⟨b1, b2, rfl⟩ := eq_diff b
    obtain ⟨c1, c2, rfl⟩ := eq_diff c
    simp [mul_eq, add_eq, eq]; ring
  right_distrib := by
    intro a b c
    obtain ⟨a1, a2, rfl⟩ := eq_diff a
    obtain ⟨b1, b2, rfl⟩ := eq_diff b
    obtain ⟨c1, c2, rfl⟩ := eq_diff c
    simp [mul_eq, add_eq, eq]; ring
  zero_mul := by
    intro a
    obtain ⟨a1, a2, rfl⟩ := eq_diff a
    change 0 —— 0 * a1 —— a2 = 0 —— 0
    simp [mul_eq]
  mul_zero := by
    intro a
    obtain ⟨a1, a2, rfl⟩ := eq_diff a
    change a1 —— a2 * 0 —— 0 = 0 —— 0
    simp [mul_eq]

theorem Int.sub_eq (a b : Int) : a - b = a + (-b) := by rfl

theorem Int.sub_eq_formal_sub (a b : ℕ) : (a : Int) - (b : Int) = a —— b := by
  change (a —— 0) - (b —— 0) = a —— b
  simp [sub_eq, neg_eq, add_eq]

/--
命题 4.1.8 整数没有零因子

设$`a, b`是整数，并且满足$`ab = 0`。那么$`a = 0`或$`b = 0`（或$`a = b = 0`）
-/
theorem Int.mul_eq_zero {a b : Int} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  obtain ⟨a1, a2, rfl⟩ := eq_diff a
  obtain ⟨b1, b2, rfl⟩ := eq_diff b
  change a1 —— a2 * b1 —— b2 = 0 —— 0 at h
  change a1 —— a2 = 0 —— 0 ∨ b1 —— b2 = 0 —— 0
  simp [mul_eq, eq] at *
  by_cases hb : b1 ≥ b2
  · have : a1 * (b1 - b2) = a2 * (b1 - b2) := by
      simp [Nat.mul_sub]
      apply Nat.eq_sub_of_add_eq
      rw [Nat.add_comm, ← Nat.add_sub_assoc, Nat.add_comm, h]
      simp; exact Nat.mul_le_mul_left _ (by order)
    simp at this; grind
  · have : a2 * (b2 - b1) = a1 * (b2 - b1) := by
      simp [Nat.mul_sub]
      apply Nat.eq_sub_of_add_eq
      rw [Nat.add_comm, ← Nat.add_sub_assoc, h]
      simp; exact Nat.mul_le_mul_left _ (by order)
    simp at this; grind

/--
推论 4.1.9 整数的消去律

如果$`a, b, c`是整数，并且满足$`ac = bc`以及$`c`不为零，那么$`a = b`.
-/
theorem Int.mul_right_cancel₀ (a b c : Int) (h : a * c = b * c) (hc : c ≠ 0) : a = b := by
  have : (a - b) * c = 0 := by
    obtain ⟨a1, a2, rfl⟩ := eq_diff a
    obtain ⟨b1, b2, rfl⟩ := eq_diff b
    obtain ⟨c1, c2, rfl⟩ := eq_diff c
    change (a1 —— a2 - b1 —— b2) * c1 —— c2 = 0 —— 0
    simp [sub_eq, neg_eq, add_eq, mul_eq, eq] at *
    linarith
  grind only [mul_eq_zero]

end Section_4_1
