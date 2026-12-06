import Mathlib.Tactic
import Mathlib.Algebra.Group.MinimalAxioms

namespace Section_4_2

/--
定义 4.2.1 有理数

*有理数*是形如$`a // b`的表达式，其中$`a, b`是整数，并且$`b`不为零，$`a // 0`不是有理数。
两个有理数被看作是相等的，即$`a // b = c // d`，当且仅当$`ad = cb`.
全体有理数构成的集合记作$`ℚ`.
-/
structure PreRat where
  numerator : ℤ
  denominator : ℤ
  nonzero : denominator ≠ 0

instance PreRat.instSetoid : Setoid PreRat where
  r a b := a.numerator * b.denominator = b.numerator * a.denominator
  iseqv := {
    refl := by simp
    symm := by intros; symm; assumption
    trans := by
      intro x y z hxy hyz
      have : x.numerator * y.numerator * z.denominator = y.numerator * x.denominator * z.numerator := by grind
      by_cases h : y.numerator = 0
      · simp [h, y.nonzero] at hxy hyz
        simp [hxy, hyz]
      · rw [mul_comm x.numerator y.numerator, mul_assoc, mul_assoc] at this
        rw [mul_left_cancel₀ h this, mul_comm]
  }

@[simp]
theorem PreRat.eq (a b c d : ℤ) (hb : b ≠ 0) (hd : d ≠ 0) :
    (⟨a, b, hb⟩ : PreRat) ≈ ⟨c, d, hd⟩ ↔ a * d = c * b := by rfl

abbrev Rat := Quotient PreRat.instSetoid

abbrev Rat.formalDiv (a b : ℤ) : Rat :=
  Quotient.mk PreRat.instSetoid (if h : b ≠ 0 then ⟨a, b, h⟩ else ⟨0, 1, by decide⟩)

infix:100 " // " => Rat.formalDiv

theorem Rat.eq (a c : ℤ) {b d : ℤ} (hb : b ≠ 0) (hd : d ≠ 0) : a // b = c // d ↔ a * d = c * b := by
  simp [formalDiv, hb, hd, Quotient.eq]

theorem Rat.eq_diff (n : Rat) : ∃ a b, b ≠ 0 ∧ n = a // b := by
  apply Quotient.ind _ n; intro ⟨a, b, h⟩
  refine ⟨a, b, h, ?_⟩
  simp [formalDiv, h]

instance Rat.decidableEq : DecidableEq Rat := by
  intro a b
  exact Quotient.recOnSubsingleton₂ a b (by intros; simp [Quotient.eq]; exact decEq _ _)

/--
引理 4.2.3

有理数上的和、乘积以及负运算都是定义明确的。
也就是说，如果用一个与$`a // b`相等的有理数$`a' // b'`来代替$`a // b`作为以上几种运算的输入，那么得到的输出结果保持不变，而且对$`c // d`同样有类似的结果。
-/
instance Rat.add_inst : Add Rat where
  add := Quotient.lift₂ (fun ⟨a, b, h1⟩ ⟨c, d, h2⟩ ↦ (a * d + b * c) // (b * d)) (by
    intro ⟨a, b, h1⟩ ⟨c, d, h2⟩ ⟨a', b', h1'⟩ ⟨c', d', h2'⟩ h3 h4
    simp_all [Quotient.eq]
    linear_combination d * d' * h3 + b * b' * h4
  )

instance Rat.mul_inst : Mul Rat where
  mul := Quotient.lift₂ (fun ⟨a, b, h1⟩ ⟨c, d, h2⟩ ↦ (a * c) // (b * d)) (by
    intro ⟨a, b, h1⟩ ⟨c, d, h2⟩ ⟨a', b', h1'⟩ ⟨c', d', h2'⟩ h3 h4
    simp_all [Quotient.eq]; grind
  )

instance Rat.neg_inst : Neg Rat where
  neg := Quotient.lift (fun ⟨a, b, h1⟩ ↦ (-a) // b) (by
    intro ⟨a, b, h1⟩ ⟨a', b', h1'⟩ h2
    simp_all [Quotient.eq]
  )

/--
定义 4.2.2 有理数的加法

如果$`a // b`和$`c // d`是有理数，我们定义它们的和为
$$`(a // b) + (c // d) := (ad + bc) // (bd)`
-/
theorem Rat.add_eq (a c : ℤ) {b d : ℤ} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a // b) + (c // d) = (a * d + b * c) // (b * d) := by
  simp only [formalDiv, hb, hd, ne_eq, not_false_eq_true, ↓reduceDIte]; rfl

/--
定义 4.2.2 有理数的乘法

如果$`a // b`和$`c // d`是有理数，我们定义它们的乘积为
$$`(a // b) * (c // d) := (ac) // (bd)`
-/
theorem Rat.mul_eq (a c : ℤ) {b d : ℤ} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a // b) * (c // d) = (a * c) // (b * d) := by
  simp only [formalDiv, hb, hd, ne_eq, not_false_eq_true, ↓reduceDIte]; rfl

/--
定义 4.2.2 有理数的负运算

如果$`a // b`是有理数，我们定义负运算为
$$`-(a // b) := (-a) // b`
-/
theorem Rat.neg_eq (a : ℤ) {b : ℤ} (hb : b ≠ 0) : -(a // b) = (-a) // b := by
  convert Quotient.lift_mk _ _ _ <;> simp [hb]

instance Rat.instIntCast : IntCast Rat where
  intCast a := a // 1

instance Rat.instNatCast : NatCast Rat where
  natCast n := (n : ℤ) // 1

instance Rat.instOfNat {n : ℕ} : OfNat Rat n where
  ofNat := (n : ℤ) // 1

theorem Rat.coe_Int_eq (a : ℤ) : (a : Rat) = a // 1 := rfl

theorem Rat.coe_Nat_eq (n : ℕ) : (n : Rat) = n // 1 := rfl

theorem Rat.of_Nat_eq (n : ℕ) : (ofNat(n) : Rat) = (ofNat(n) : Nat) // 1 := rfl

theorem Rat.natCast_succ (n : ℕ) : ((n + 1 : ℕ) : Rat) = (n : Rat) + 1 := by
  change (n + 1) // 1 = n // 1 + 1 // 1
  simp [add_eq]

lemma Rat.intCast_add (a b : ℤ) : (a : Rat) + (b : Rat) = (a + b : ℤ) := by
  change (a // 1) + (b // 1) = (a + b) // 1
  simp [add_eq]

lemma Rat.intCast_mul (a b : ℤ) : (a : Rat) * (b : Rat) = (a * b : ℤ) := by
  change (a // 1) * (b // 1) = (a * b) // 1
  simp [mul_eq]

lemma Rat.intCast_neg (a : ℤ) : -(a : Rat) = (-a : ℤ) := rfl

theorem Rat.coe_Int_inj : Function.Injective (fun n : ℤ ↦ (n : Rat)) := by
  intro x1 x2 h
  change x1 // 1 = x2 // 1 at h
  simp [eq] at h
  assumption

instance Rat.instInv : Inv Rat where
  inv := Quotient.lift (fun ⟨a, b, h1⟩ ↦ b // a) (by
    intro ⟨a, b, h1⟩ ⟨a', b', h1'⟩ h2
    by_cases h : a = 0
    · simp_all [Quotient.eq]
    · by_cases h' : a' = 0 <;> simp_all [eq]
      linarith
  )

lemma Rat.inv_eq (a : ℤ) {b : ℤ} (hb : b ≠ 0) : (a // b)⁻¹ = b // a := by
  convert Quotient.lift_mk _ _ _ <;> simp [hb]

@[simp]
theorem Rat.inv_zero : (0 : Rat)⁻¹ = 0 := rfl

/--
命题 4.2.4 有理数的代数定律

设$`x, y, z`是有理数，那么下列代数定律成立
- $`x + y = y + x`
- $`(x + y) + z = x + (y + z)`
- $`x + 0 = 0 + x = x`
- $`x + (-x) = (-x) + x = 0`
- $`xy = yx`
- $`(xy)z = x(yz)`
- $`x1 = 1x = x`
- $`x(y + z) = xy + xz`
- $`(y + z)x = yx + zx`

如果$`x`不为零，那么我们还有
- $`xx⁻¹ = x⁻¹x = 1`

上述十个等式有一个统称，它们断定有理数集$`ℚ`构成了一个*域*。这比作为一个交换环更好。
-/
instance Rat.addGroup_inst : AddGroup Rat :=
AddGroup.ofLeftAxioms (by
  intro x y z
  obtain ⟨a, b, hb, rfl⟩ := eq_diff x
  obtain ⟨c, d, hd, rfl⟩ := eq_diff y
  obtain ⟨e, f, hf, rfl⟩ := eq_diff z
  have hbd : b * d ≠ 0 := Int.mul_ne_zero hb hd
  have hdf : d * f ≠ 0 := Int.mul_ne_zero hd hf
  have hbdf : b * d * f ≠ 0 := Int.mul_ne_zero hbd hf
  rw [add_eq _ _ hb hd, add_eq _ _ hbd hf, add_eq _ _ hd hf,
      add_eq _ _ hb hdf, ← mul_assoc b, eq _ _ hbdf hbdf]
  ring
) (by
  intro x
  obtain ⟨a, b, hb, rfl⟩ := eq_diff x
  change 0 // 1 + a // b = a // b
  simp [add_eq, hb]
) (by
  intro x
  obtain ⟨a, b, hb, rfl⟩ := eq_diff x
  change -a // b + a // b = 0 // 1
  simp [neg_eq, add_eq, hb, eq]
  ring
)

instance Rat.instAddCommGroup : AddCommGroup Rat where
  add_comm x y := by
    obtain ⟨a, b, hb, rfl⟩ := eq_diff x
    obtain ⟨c, d, hd, rfl⟩ := eq_diff y
    simp [add_eq, eq, hb, hd]
    ring

instance Rat.instCommMonoid : CommMonoid Rat where
  mul_comm x y := by
    obtain ⟨a, b, hb, rfl⟩ := eq_diff x
    obtain ⟨c, d, hd, rfl⟩ := eq_diff y
    simp [mul_eq, eq, hb, hd]
    ring
  mul_assoc x y z := by
    obtain ⟨a, b, hb, rfl⟩ := eq_diff x
    obtain ⟨c, d, hd, rfl⟩ := eq_diff y
    obtain ⟨e, f, hf, rfl⟩ := eq_diff z
    simp [mul_eq, eq, hb, hd, hf]
    ring
  one_mul x := by
    obtain ⟨a, b, hb, rfl⟩ := eq_diff x
    change 1 // 1 * a // b = a // b
    simp [mul_eq, hb]
  mul_one x := by
    obtain ⟨a, b, hb, rfl⟩ := eq_diff x
    change a // b * 1 // 1 = a // b
    simp [mul_eq, hb]

instance Rat.instCommRing : CommRing Rat where
  left_distrib x y z := by
    obtain ⟨a, b, hb, rfl⟩ := eq_diff x
    obtain ⟨c, d, hd, rfl⟩ := eq_diff y
    obtain ⟨e, f, hf, rfl⟩ := eq_diff z
    simp [mul_eq, add_eq, eq, hb, hd, hf]
    ring
  right_distrib x y z := by
    obtain ⟨a, b, hb, rfl⟩ := eq_diff x
    obtain ⟨c, d, hd, rfl⟩ := eq_diff y
    obtain ⟨e, f, hf, rfl⟩ := eq_diff z
    simp [mul_eq, add_eq, eq, hb, hd, hf]
    ring
  zero_mul x := by
    obtain ⟨a, b, hb, rfl⟩ := eq_diff x
    change 0 // 1 * a // b = 0 // 1
    simp [mul_eq, eq, hb]
  mul_zero x := by
    obtain ⟨a, b, hb, rfl⟩ := eq_diff x
    change a // b * 0 // 1 = 0 // 1
    simp [mul_eq, eq, hb]
  natCast_succ := natCast_succ

instance Rat.instRatCast : RatCast Rat where
  ratCast q := q.num // q.den

theorem Rat.ratCast_inj : Function.Injective (fun n : ℚ ↦ (n : Rat)) := by
  intro x1 x2 h
  change x1.num // x1.den = x2.num // x2.den at h
  simp [eq] at h
  exact Rat.eq_iff_mul_eq_mul.mpr h

theorem Rat.coe_Rat_eq (a : ℤ) {b : ℤ} (hb : b ≠ 0) : (a / b : ℚ) = a // b := by
  set q := (a / b : ℚ)
  set num : ℤ := q.num
  set den : ℤ := (q.den : ℤ)
  have hden : den ≠ 0 := by simp [den, q.den_nz]
  change num // den = a // b
  rw [eq _ _ hden hb]
  qify
  have hq : num / den = q := Rat.num_div_den q
  rwa [div_eq_div_iff] at hq <;> simp [hden, hb]

instance Rat.instDivInvMonoid : DivInvMonoid Rat where

theorem Rat.div_eq (q r : Rat) : q / r = q * r⁻¹ := by rfl

instance Rat.instField : Field Rat where
  exists_pair_ne := by
    use 0 // 1, 1 // 1
    by_contra
    simp [eq] at this
  mul_inv_cancel x h := by
    obtain ⟨a, b, hb, rfl⟩ := eq_diff x
    change a // b * (a // b)⁻¹ = 1 // 1
    have ha : a ≠ 0 := by
      revert h; contrapose; intro h
      change a // b = 0 // 1
      simpa [eq, hb]
    simp [inv_eq, mul_eq, ha, hb, eq, mul_comm]
  inv_zero := rfl
  ratCast_def := by
    intro q
    set num := q.num
    set den := q.den
    have hden : (den : ℤ) ≠ 0 := by simp [den, q.den_nz]
    rw [← Rat.num_div_den q]
    convert coe_Rat_eq _ hden
    rw [coe_Int_eq, coe_Nat_eq, div_eq, inv_eq, mul_eq, eq] <;> simp [num, den, q.den_nz]
  qsmul := _
  nnqsmul := _

example : (3 // 4) / (5 // 6) = 9 // 10 := by
  change (3 // 4) * (5 // 6)⁻¹ = 9 // 10
  simp [Rat.inv_eq, Rat.mul_eq, Rat.eq]

theorem Rat.sub_eq (a b : Rat) : a - b = a + (-b) := by rfl

def Rat.coe_int_hom : ℤ →+* Rat where
  toFun n := (n : Rat)
  map_zero' := rfl
  map_one' := rfl
  map_add' := by simp
  map_mul' := by simp

/--
定义 4.2.6

称一个有理数$`x`是*正*的，当且仅当存在两个正整数$`a, b`使得$`x = a / b`。
$`x`是*负*的，当且仅当存在某个正有理数$`y`使得$`x = -y`（即存在两个正整数$`a, b`使得$`x = (-a) / b`）
-/
def Rat.isPos (q : Rat) : Prop := ∃ a b : ℤ, a > 0 ∧ b > 0 ∧ q = a / b

def Rat.isNeg (q : Rat) : Prop := ∃ r : Rat, r.isPos ∧ q = -r

/--
引理 4.2.7 有理数的三歧性

设$`x`是一个有理数，那么下述三个命题中恰好有一个为真：
1. $`x`等于$`0`
2. $`x`是一个正有理数
3. $`x`是一个负有理数
-/
theorem Rat.trichotomous (x : Rat) : x = 0 ∨ x.isPos ∨ x.isNeg := by
  obtain ⟨a, b, hb, rfl⟩ := eq_diff x
  obtain (ha | rfl | ha) := _root_.trichotomous (r := LT.lt) a 0
  · by_cases h : b < 0
    · right; left
      use -a, -b
      simp [ha, hb, h, div_eq, coe_Int_eq, inv_eq, mul_eq]
    · right; right
      use -a // b; simp
      use -a, b
      simp [ha, hb, show b > 0 by omega, div_eq, coe_Int_eq, inv_eq, mul_eq]
  · left
    simp [hb, of_Nat_eq, eq]
  · by_cases h : b < 0
    · right; right
      use a / (-b)
      constructor
      · use a, -b
        simp [ha, h]
      · simp [hb, div_eq, coe_Int_eq, inv_eq, mul_eq]
    · right; left
      use a, b
      simp [ha, hb, show 0 < b by omega, div_eq, coe_Int_eq, inv_eq, mul_eq]

theorem Rat.not_zero_and_pos (x : Rat) : ¬(x = 0 ∧ x.isPos) := by
  obtain ⟨a, b, hb, rfl⟩ := eq_diff x
  by_contra ⟨h1, ⟨a', b', ha', hb', h⟩⟩
  simp [hb, of_Nat_eq, eq] at h1
  simp [h1, hb, show b' ≠ 0 by omega, div_eq, coe_Int_eq, inv_eq, mul_eq, eq] at h
  omega

theorem Rat.not_zero_and_neg (x : Rat) : ¬(x = 0 ∧ x.isNeg) := by
  obtain ⟨a, b, hb, rfl⟩ := eq_diff x
  by_contra ⟨h1, ⟨r, ⟨⟨a', b', ha', hb', h⟩, hr⟩⟩⟩
  simp [h1, h, show b' ≠ 0 by omega, coe_Int_eq, of_Nat_eq, div_eq, inv_eq, mul_eq, neg_eq, eq] at hr
  omega

theorem Rat.not_pos_and_neg (x : Rat) : ¬(x.isPos ∧ x.isNeg) := by
  obtain ⟨a, b, hb, rfl⟩ := eq_diff x
  by_contra ⟨⟨a', b', ha', hb', h'⟩, ⟨r, ⟨⟨a'', b'', ha'', hb'', h''⟩, hr⟩⟩⟩
  simp [h', h'', show b' ≠ 0 by omega, show b'' ≠ 0 by omega, div_eq, coe_Int_eq, inv_eq, mul_eq, neg_eq, eq] at hr
  have := mul_pos ha' hb''
  have := mul_pos ha'' hb'
  omega

/--
定义 4.2.8 有理数的序

设$`x, y`是有理数，我们称$`x > y`当且仅当$`x - y`是一个正有理数，称$`x < y`当且仅当$`x - y`是一个负有理数。
记$`x ≥ y`当且仅当$`x > y`或$`x = y`，并且可以类似地定义$`x ≤ y`.
-/
instance Rat.instLT : LT Rat where
  lt x y := (x - y).isNeg

instance Rat.instLE : LE Rat where
  le x y := (x < y) ∨ (x = y)

theorem Rat.lt_iff (x y : Rat) : x < y ↔ (x - y).isNeg := by rfl

theorem Rat.le_iff (x y : Rat) : x ≤ y ↔ (x < y) ∨ (x = y) := by rfl

theorem Rat.gt_iff (x y : Rat) : x > y ↔ (x - y).isPos := by
  constructor
  · intro ⟨r, h1, h2⟩
    grind
  · intro h
    simp [lt_iff]
    use x - y; simpa

theorem Rat.ge_iff (x y : Rat) : x ≥ y ↔ (x > y) ∨ (x = y) := by grind only [le_iff]

/--
命题 4.2.9 有理数上序的基本性质

设$`x, y, z`是有理数，那么下列性质成立：
1. （序的三歧性）命题$`x = y, x < y`和$`x > y`中恰有一个为真。
2. （序是反对称的）我们有$`x < y`当且仅当$`y > x`.
3. （序是可传递的）如果$`x < y`且$`y < z`，那么$`x < z`.
4. （加法保持序不变）如果$`x < y`，那么$`x + z < y + z`.
5. （正的乘法保持序不变）如果$`x < y`且$`z`是正的，那么$`xz < yz`.
-/
theorem Rat.trichotomous' (x y : Rat) : x > y ∨ x < y ∨ x = y := by
  by_cases h : x ≤ y <;> rw [le_iff] at h
  · exact Or.inr h
  · left
    rw [gt_iff]
    rw [lt_iff] at h
    grind only [trichotomous]

theorem Rat.not_gt_and_lt (x y : Rat) : ¬(x > y ∧ x < y) := by
  rw [gt_iff, lt_iff]
  exact not_pos_and_neg _

theorem Rat.not_gt_and_eq (x y : Rat) : ¬(x > y ∧ x = y) := by
  rw [gt_iff]
  grind only [not_zero_and_pos]

theorem Rat.not_lt_and_eq (x y : Rat) : ¬(x < y ∧ x = y) := by
  rw [lt_iff]
  grind only [not_zero_and_neg]

theorem Rat.antisymm (x y : Rat) : x < y ↔ y > x := by simp

theorem Rat.lt_trans {x y z : Rat} (hxy : x < y) (hyz : y < z) : x < z := by
  rw [lt_iff] at *
  obtain ⟨r1, ⟨⟨a1, b1, a1pos, b1pos, h1ab⟩, hr1⟩⟩ := hxy
  obtain ⟨r2, ⟨⟨a2, b2, a2pos, b2pos, h2ab⟩, hr2⟩⟩ := hyz
  use z - x; simp
  rw [show z - x = r1 + r2 by grind]
  use a1 * b2 + a2 * b1, b1 * b2
  split_ands
  on_goal 1 2 => positivity
  simp [h1ab, h2ab, show b1 ≠ 0 by omega, show b2 ≠ 0 by omega, coe_Int_eq, div_eq, inv_eq, mul_eq, add_eq, mul_comm]

theorem Rat.add_lt_add_right {x y : Rat} (z : Rat) (hxy : x < y) : x + z < y + z := by simpa [lt_iff]

theorem Rat.mul_lt_mul_right {x y z : Rat} (hxy : x < y) (hz : z.isPos) : x * z < y * z := by
  rw [lt_iff] at *
  use y * z - x * z; simp
  obtain ⟨r1, ⟨⟨a1, b1, a1pos, b1pos, h1ab⟩, hr1⟩⟩ := hxy
  obtain ⟨a2, b2, a2pos, b2pos, h2ab⟩ := hz
  use a1 * a2, b1 * b2
  split_ands
  on_goal 1 2 => positivity
  rw [show y * z - x * z = r1 * z by grind]
  simp [h1ab, h2ab, show b1 ≠ 0 by omega, show b2 ≠ 0 by omega, coe_Int_eq, div_eq, inv_eq, mul_eq]

instance Rat.decidableRel : DecidableRel (· ≤ · : Rat → Rat → Prop) := by
  intro n m
  have : ∀ (n : PreRat) (m : PreRat),
      Decidable (Quotient.mk PreRat.instSetoid n ≤ Quotient.mk PreRat.instSetoid m) := by
    intro ⟨a, b, hb⟩ ⟨c, d, hd⟩
    cases (0 : ℤ).decLe (b * d) with
      | isTrue hbd =>
        cases (a * d).decLe (b * c) with
          | isTrue h =>
            apply isTrue
            by_cases a * d = b * c
            · right; simpa [Quotient.eq, mul_comm]
            · left
              have : a * d < b * c := by omega
              rw [lt_iff]
              use c // d - a // b
              constructor
              · use b * c - a * d, b * d
                split_ands
                on_goal 1 2 => positivity
                simp [hb, hd, coe_Int_eq, div_eq, inv_eq, mul_eq, sub_eq, neg_eq, add_eq, mul_comm]
              · grind
          | isFalse h =>
            apply isFalse
            simp at h
            suffices : (⟦{ numerator := a, denominator := b, nonzero := hb }⟧ : Rat) > ⟦{ numerator := c, denominator := d, nonzero := hd }⟧
            · by_contra (h | h)
              · grind [not_gt_and_lt]
              · grind [not_gt_and_eq]
            · rw [gt_iff]
              use a * d - b * c, b * d
              split_ands
              on_goal 1 2 => positivity
              have : ↑(a * d - b * c) / ↑(b * d) = a // b - c // d := by
                simp [hb, hd, coe_Int_eq, div_eq, inv_eq, mul_eq, sub_eq, neg_eq, add_eq]
              grind
      | isFalse hbd =>
        cases (b * c).decLe (a * d) with
          | isTrue h =>
            apply isTrue
            by_cases a * d = b * c
            · right; simpa [Quotient.eq, mul_comm]
            · left
              have : a * d > b * c := by omega
              rw [lt_iff]
              use c // d - a // b
              constructor
              · use a * d - b * c, -b * d
                split_ands
                on_goal 1 2 => grind
                simp [hb, hd, coe_Int_eq, div_eq, inv_eq, mul_eq, sub_eq, neg_eq, add_eq, mul_comm, eq]; ring
              · grind
          | isFalse h =>
            apply isFalse
            simp at h
            suffices : (⟦{ numerator := a, denominator := b, nonzero := hb }⟧ : Rat) > ⟦{ numerator := c, denominator := d, nonzero := hd }⟧
            · by_contra (h | h)
              · grind [not_gt_and_lt]
              · grind [not_gt_and_eq]
            · rw [gt_iff]
              use b * c - a * d, -b * d
              split_ands
              on_goal 1 2 => grind
              have : ↑(a * d - b * c) / ↑(b * d) = a // b - c // d := by
                simp [hb, hd, coe_Int_eq, div_eq, inv_eq, mul_eq, sub_eq, neg_eq, add_eq]
              grind
  exact Quotient.recOnSubsingleton₂ n m this

instance Rat.instLinearOrder : LinearOrder Rat where
  le_refl a := by simp [le_iff]
  le_trans a b c hab hbc := by
    simp [le_iff] at *
    grind [lt_trans]
  lt_iff_le_not_ge a b := by
    simp [le_iff]
    refine ⟨?_, by grind⟩
    intro hab
    refine ⟨by grind, ?_⟩
    grind [not_gt_and_lt, not_lt_and_eq]
  le_antisymm a b hab hba := by
    simp [le_iff] at *
    grind [not_gt_and_lt, not_lt_and_eq]
  le_total a b := by
    simp [le_iff]
    grind [trichotomous']
  toDecidableLE := decidableRel

instance Rat.instIsStrictOrderedRing : IsStrictOrderedRing Rat where
  add_le_add_left a b hab c := by
    rw [le_iff] at *
    grind [add_lt_add_right]
  add_le_add_right a b hab c := by
    rw [le_iff] at *
    grind [add_lt_add_right, add_comm]
  mul_lt_mul_of_pos_left a ha b c hbc := by
    change a > 0 at ha
    simp [gt_iff] at ha
    grind [mul_lt_mul_right, mul_comm]
  mul_lt_mul_of_pos_right a ha b c hbc := by
    change a > 0 at ha
    simp [gt_iff] at ha
    grind [mul_lt_mul_right]
  le_of_add_le_add_left a b c h := by
    rw [le_iff] at *
    obtain (h | h) := h
    · left
      have := add_lt_add_right (-a) h
      simp at this
      assumption
    · right
      simp at h
      assumption
  zero_le_one := by decide

/--
习题 4.2.6
-/
theorem Rat.mul_lt_mul_right_of_neg (x y z : Rat) (hxy : x < y) (hz : z.isNeg) : x * z > y * z := by
  obtain ⟨z', hz'⟩ := hz
  have := mul_lt_mul_right hxy hz'.1
  rw [show z' = -z by simp [hz'.2]] at this
  grind

abbrev Rat.equivRat : Rat ≃ ℚ where
  toFun := Quotient.lift (fun ⟨a, b, h⟩ ↦ a / b) (by
    intro ⟨a, b, hb⟩ ⟨c, d, hd⟩ h
    simp at *
    field_simp
    exact_mod_cast (by simpa [mul_comm] using h)
  )
  invFun := fun n : ℚ ↦ (n : Rat)
  left_inv n := by
    obtain ⟨a, b, hb⟩ := n
    simp [hb, coe_Int_eq, div_eq, inv_eq, mul_eq]
    simp [hb, formalDiv]; rfl
  right_inv n := by
    simp [Rat.cast, RatCast.ratCast, Rat.num_div_den]

abbrev Rat.equivRat_order : Rat ≃o ℚ where
  toEquiv := equivRat
  map_rel_iff' := by
    intro x y
    obtain ⟨a, b, hb, rfl⟩ := eq_diff x
    obtain ⟨c, d, hd, rfl⟩ := eq_diff y
    simp [hb, hd]
    constructor
    · intro h
      by_cases h : a / (b : ℚ) = c / d
      · right
        simp [hb, hd, eq, mul_comm]
        field_simp [hb, hd] at h
        exact_mod_cast h
      · left
        have h : (a : ℚ) / b < c / d := by grind
        use (b * c - a * d) // (b * d)
        simp [hb, hd, sub_eq, neg_eq, add_eq, eq]; ring
        simp [← coe_Rat_eq (b * c - a * d) (show b * d ≠ 0 by
          by_contra
          rw [mul_eq_zero] at this
          grind
        )]
        by_cases hbd : (b : ℚ) * d > 0
        · use (b * c - a * d), b * d; simp
          constructor
          · have := mul_lt_mul_of_pos_right h hbd
            rw [show (a : ℚ) / b * (b * d) = a * d by field,
                show (c : ℚ) / d * (b * d) = b * c by field] at this
            exact_mod_cast this
          · exact_mod_cast hbd
        · have hbd : (b : ℚ) * d < 0 := by
            by_contra
            have : (b : ℚ) * d = 0 := by grind
            simp [mul_eq_zero] at this
            grind
          use (a * d - b * c), -b * d
          simp [hb, hd, coe_Int_eq, div_eq, inv_eq, mul_eq, sub_eq, neg_eq, add_eq, eq]
          ring; simp; constructor
          · have := mul_lt_mul_of_neg_right h hbd
            rw [show (a : ℚ) / b * (b * d) = a * d by field,
                show (c : ℚ) / d * (b * d) = b * c by field] at this
            exact_mod_cast this
          · exact_mod_cast hbd
    · intro h
      by_cases h : a // b = c // d
      · have : (a : ℚ) / b = c / d := by
          simp [hb, hd, eq] at h
          apply mul_right_cancel₀ (show (b : ℚ) * d ≠ 0 by
            by_contra
            simp [mul_eq_zero] at this
            grind
          )
          rw [show (a : ℚ) / b * (b * d) = a * d by field,
              show (c : ℚ) / d * (b * d) = c * b by field]
          exact_mod_cast h
        simp [this]
      · have h : c // d > a // b := by grind
        have : (a : ℚ) / b < c / d := by
          rw [gt_iff] at h
          obtain ⟨x, y, xpos, ypos, h⟩ := h
          simp [hb, hd, show y ≠ 0 by omega, coe_Int_eq, div_eq, inv_eq, mul_eq, sub_eq, neg_eq, add_eq, eq] at h
          change (c * b - d * a) * y = x * (d * b) at h
          by_cases hbd : d * b > 0
          · have : d * a < c * b := by
              have : x * (d * b) > 0 := by nlinarith
              rw [← h] at this
              nlinarith
            suffices : (d : ℚ) * a < c * b
            · have := div_lt_div_of_pos_right this (show (b : ℚ) * d > 0 by
                rw [mul_comm] at hbd
                exact_mod_cast hbd
              )
              rwa [show (d : ℚ) * a / (b * d) = a / b by field,
                   show (c : ℚ) * b / (b * d) = c / d by field] at this
            · exact_mod_cast this
          · have hbd : d * b < 0 := by
              by_contra
              have : b * d = 0 := by grind
              simp [mul_eq_zero] at this
              grind
            have : c * b < d * a := by
              have : x * (d * b) < 0 := by nlinarith
              rw [← h] at this
              nlinarith
            suffices : (c : ℚ) * b < d * a
            · have := div_lt_div_of_neg_of_lt (show (b : ℚ) * d < 0 by
                rw [mul_comm] at hbd
                exact_mod_cast hbd
              ) this
              rwa [show (d : ℚ) * a / (b * d) = a / b by field,
                   show (c : ℚ) * b / (b * d) = c / d by field] at this
            · exact_mod_cast this
        grind

abbrev Rat.equivRat_ring : Rat ≃+* ℚ where
  toEquiv := equivRat
  map_add' x y := by
    obtain ⟨a, b, hb, rfl⟩ := eq_diff x
    obtain ⟨c, d, hd, rfl⟩ := eq_diff y
    dsimp only [HAdd.hAdd, Add.add]
    simp [hb, hd]
    change (a * d + b * c : ℚ) / (b * d) = a / b + c / d
    field_simp
  map_mul' x y := by
    obtain ⟨a, b, hb, rfl⟩ := eq_diff x
    obtain ⟨c, d, hd, rfl⟩ := eq_diff y
    dsimp only [HMul.hMul, Mul.mul]
    simp [hb, hd]
    change (a * c / (b * (d : ℚ))) = (a / b) * (c / d)
    field_simp

def Rat.equivRat_ring_symm : ℚ ≃+* Rat := Rat.equivRat_ring.symm

end Section_4_2
