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

end Section_4_1
