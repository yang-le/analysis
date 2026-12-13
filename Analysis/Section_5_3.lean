import Mathlib.Tactic
import Analysis.Section_5_2
import Mathlib.Algebra.Group.MinimalAxioms

namespace Chapter5

@[ext]
class CauchySequence extends Sequence where
  zero : n₀ = 0
  cauchy : toSequence.IsCauchy

theorem CauchySequence.ext' {a b : CauchySequence} (h : a.seq = b.seq) : a = b := by
  apply CauchySequence.ext _ h
  rw [a.zero, b.zero]

abbrev CauchySequence.mk' {a : ℕ → ℚ} (ha : (a : Sequence).IsCauchy) : CauchySequence where
  n₀ := 0
  seq := (a : Sequence).seq
  vanish := by aesop
  zero := rfl
  cauchy := ha

@[simp]
theorem CauchySequence.coe_eq {a : ℕ → ℚ} (ha : (a : Sequence).IsCauchy) :
  (mk' ha).toSequence = (a : Sequence) := rfl

instance CauchySequence.instCoeFun : CoeFun CauchySequence (fun _ ↦ ℕ → ℚ) where
  coe a n := a.toSequence (n : ℤ)

@[simp]
theorem CauchySequence.coe_to_sequence (a : CauchySequence) :
    ((a : ℕ → ℚ) : Sequence) = a.toSequence := by
  apply Sequence.ext (by simp [Sequence.n0_coe, a.zero])
  ext n; by_cases h : n ≥ 0 <;> simp_all
  rw [a.vanish]; rwa [a.zero]

@[simp]
theorem CauchySequence.coe_coe {a : ℕ → ℚ} (ha : (a : Sequence).IsCauchy) : mk' ha = a := by rfl

/--
命题 5.3.3 形式极限是定义明确的

设$`x = LIM_{n → \infty}a_n, y = LIM_{n → \infty}b_n`和$`z = LIM_{n → \infty}c_n`都是实数。
于是根据下文实数相等的定义，我们有$`x = x`. 而且如果$`x = y`，那么$`y = x`. 最后，如果$`x = y`且$`y = z`，那么$`x = z`.
-/
theorem Sequence.equiv_trans {a b c : ℕ → ℚ} (hab : Equiv a b) (hbc : Equiv b c) :
    Equiv a c := by
  rw [equiv_iff] at *
  intro ε hε
  obtain ⟨N1, hab⟩ := hab (ε / 2) (by simp[hε])
  obtain ⟨N2, hbc⟩ := hbc (ε / 2) (by simp[hε])
  use max N1 N2
  intro n hn
  specialize hab n (by omega)
  specialize hbc n (by omega)
  grind

instance CauchySequence.instSetoid : Setoid CauchySequence where
  r := fun a b ↦ Sequence.Equiv a b
  iseqv := {
    refl x := by
      rw [Sequence.equiv_iff]
      intros; use 0; grind
    symm := by
      intro x y h
      rw [Sequence.equiv_iff] at *
      intro ε hε
      obtain ⟨N, h⟩ := h ε hε
      use N; intro n hn; grind
    trans := Sequence.equiv_trans
  }

theorem CauchySequence.equiv_iff (a b : CauchySequence) : a ≈ b ↔ Sequence.Equiv a b := by rfl

theorem Sequence.IsCauchy.const (a : ℚ) : ((fun _ : ℕ ↦ a) : Sequence).IsCauchy := by
  intro ε hε
  use 0; simp
  intro n hn m hm
  simp at hn hm
  simp [hn, hm, Rat.Close]
  linarith

instance CauchySequence.instZero : Zero CauchySequence where
  zero := CauchySequence.mk' (a := fun _ : ℕ ↦ 0) (Sequence.IsCauchy.const (0 : ℚ))

abbrev Real := Quotient CauchySequence.instSetoid

open Classical in
noncomputable abbrev LIM (a : ℕ → ℚ) : Real :=
  Quotient.mk _ (if h : (a : Sequence).IsCauchy then CauchySequence.mk' h else (0 : CauchySequence))

theorem LIM_def {a : ℕ → ℚ} (ha : (a : Sequence).IsCauchy) :
    LIM a = Quotient.mk _ (CauchySequence.mk' ha) := by
  rw [LIM, dite_eq_left ha]

/--
定义 5.3.1 实数

*实数*被定义为形如$`LIM_{n → \infty}a_n`的对象，其中$`(a_n)_{n = 1}^\infty`是有理数的一个柯西序列。
称两个实数$`LIM_{n → \infty}a_n`和$`LIM_{n → \infty}b_n`是相等的，当且仅当$`(a_n)_{n = 1}^\infty`和$`(b_n)_{n = 1}^\infty`是等价的柯西序列。
由全体实数构成的集合记作$`ℝ`.
-/
theorem Real.eq_lim (x : Real) : ∃ (a : ℕ → ℚ), (a : Sequence).IsCauchy ∧ x = LIM a := by
  apply Quotient.ind _ x; intro a; use (a : ℕ → ℚ)
  observe : ((a : ℕ → ℚ) : Sequence) = a.toSequence
  rw [this, LIM_def (by convert a.cauchy)]
  refine ⟨a.cauchy, ?_⟩
  congr; ext n; simp; replace := congr($this n); simp_all

theorem Real.LIM_eq_LIM {a b : ℕ → ℚ} (ha : (a : Sequence).IsCauchy) (hb : (b : Sequence).IsCauchy) :
    LIM a = LIM b ↔ Sequence.Equiv a b := by
  constructor
  · intro h; replace h := Quotient.exact h
    rwa [dite_eq_left ha, dite_eq_left hb, CauchySequence.equiv_iff] at h
  intro h; apply Quotient.sound
  rwa [dite_eq_left ha, dite_eq_left hb, CauchySequence.equiv_iff]

/--
引理 5.3.6 柯西序列的和是柯西序列

设$`x = LIM_{n → \infty}a_n`和$`y = LIM_{n → \infty}b_n`是*实数*，那么$`x + y`也是一个实数（即$`(a_n + b_n)_{n = 1}^\infty`是有理数的一个柯西序列）。
-/
theorem Sequence.IsCauchy.add {a b : ℕ → ℚ} (ha : (a : Sequence).IsCauchy) (hb : (b : Sequence).IsCauchy) :
    (a + b : Sequence).IsCauchy := by
  rw [coe] at *
  intro ε hε
  choose N1 ha using ha _ (half_pos hε)
  choose N2 hb using hb _ (half_pos hε)
  use max N1 N2
  intro j hj k hk
  have h1 := ha j ?_ k ?_ <;> try omega
  have h2 := hb j ?_ k ?_ <;> try omega
  simp [Section_4_3.dist] at *; rw [← Rat.Close] at *
  convert Section_4_3.add_close h1 h2
  linarith

/--
引理 5.3.7 等价的柯西序列之和是等价的

设$`x = LIM_{n → \infty}a_n, y = LIM_{n → \infty}b_n`和$`x' = LIM_{n → \infty}a'_n`是*实数*。
设$`x = x'`，那么我们有$`x + y = x' + y`.
-/
theorem Sequence.add_equiv_left {a a' : ℕ → ℚ} (b : ℕ → ℚ) (haa' : Equiv a a') :
    Equiv (a + b) (a' + b) := by
  rw [equiv_def] at *
  intro ε hε
  specialize haa' ε hε
  rw [Rat.eventuallyClose_def] at *
  choose N haa' using haa'; use N
  simp [Rat.closeSeq_def] at *
  intro n hn hN _ _
  specialize haa' n hn hN hn hN
  simp [hn, hN] at *
  convert Section_4_3.add_close haa' (Section_4_3.close_refl (b n.toNat))
  simp

theorem Sequence.add_equiv_right {b b' : ℕ → ℚ} (a : ℕ → ℚ) (hbb' : Equiv b b') :
  Equiv (a + b) (a + b') := by simp_rw [add_comm]; exact add_equiv_left _ hbb'

theorem Sequence.add_equiv {a b a' b' : ℕ → ℚ} (haa' : Equiv a a') (hbb' : Equiv b b') :
  Equiv (a + b) (a' + b') := equiv_trans (add_equiv_left _ haa') (add_equiv_right _ hbb')

noncomputable instance Real.add_inst : Add Real where
  add := fun x y ↦
    Quotient.liftOn₂ x y (fun a b ↦ LIM (a + b)) (by
      intro a b a' b' _ _
      change LIM ((a : ℕ → ℚ) + (b : ℕ → ℚ)) = LIM ((a' : ℕ → ℚ) + (b' : ℕ → ℚ))
      rw [LIM_eq_LIM]
      · solve_by_elim [Sequence.add_equiv]
      all_goals apply Sequence.IsCauchy.add <;> rw [CauchySequence.coe_to_sequence] <;> convert @CauchySequence.cauchy ?_
    )

/--
定义 5.3.4 实数的加法

设$`x = LIM_{n → \infty}a_n`和$`y = LIM_{n → \infty}b_n`是实数，那么我们定义它们的和$`x + y`为$`x + y := LIM_{n → \infty}(a_n + b_n)`.
-/
theorem Real.LIM_add {a b : ℕ → ℚ} (ha : (a : Sequence).IsCauchy) (hb : (b : Sequence).IsCauchy) :
    LIM a + LIM b = LIM (a + b) := by
  rw [LIM_def ha, LIM_def hb]
  change LIM ((CauchySequence.mk' ha : ℕ → ℚ) + (CauchySequence.mk' hb : ℕ → ℚ)) = _
  simp only [CauchySequence.coe_coe]

/--
命题 5.3.10 乘法是定义明确的

设$`x = LIM_{n → \infty}a_n, y = LIM_{n → \infty}b_n`和$`x' = LIM_{n → \infty}a'_n`是实数，那么$`xy`也是实数。
另外，如果$`x = x'`，那么$`xy = x'y`.
-/
theorem Sequence.IsCauchy.mul {a b : ℕ → ℚ} (ha : (a : Sequence).IsCauchy) (hb : (b : Sequence).IsCauchy) :
    (a * b : Sequence).IsCauchy := by
  obtain ⟨Ma, hMa, ha'⟩ := isBounded_of_isCauchy ha
  obtain ⟨Mb, hMb, hb'⟩ := isBounded_of_isCauchy hb
  rw [coe] at *
  intro ε hε
  choose N1 ha using ha (ε / (2 * (1 + Mb))) (by
    have : 2 * (1 + Mb) > 0 := by linarith
    aesop
  )
  choose N2 hb using hb (ε / (2 * (1 + Ma))) (by
    have : 2 * (1 + Ma) > 0 := by linarith
    aesop
  )
  use max N1 N2
  intro j hj k hk
  have h1 := ha j ?_ k ?_ <;> try omega
  have h2 := hb j ?_ k ?_ <;> try omega
  simp [Section_4_3.dist] at *; rw [← Rat.Close] at *
  apply (Section_4_3.close_mul_mul' h1 h2).trans
  have : |b j| ≤ Mb := hb' j
  have : |a k| ≤ Ma := ha' k
  field_simp; nlinarith

theorem Sequence.mul_equiv_left {a a' : ℕ → ℚ} (b : ℕ → ℚ) (hb : (b : Sequence).IsCauchy) (haa' : Equiv a a') :
    Equiv (a * b) (a' * b) := by
  obtain ⟨Mb, hMb, hb'⟩ := isBounded_of_isCauchy hb
  rw [equiv_def] at *
  intro ε hε
  specialize haa' (ε / (1 + Mb)) (by
    have : 1 + Mb > 0 := by linarith
    aesop
  )
  rw [Rat.eventuallyClose_def] at *
  choose N haa' using haa'; use N
  simp [Rat.closeSeq_def] at *
  intro n hn hN _ _
  specialize haa' n hn hN hn hN
  simp [hn, hN] at *
  apply (Section_4_3.close_mul_right haa').trans
  have : |b n.toNat| ≤ Mb := hb' n.toNat
  field_simp; linarith

theorem Sequence.mul_equiv_right {b b' : ℕ → ℚ} (a : ℕ → ℚ) (ha : (a : Sequence).IsCauchy) (hbb' : Equiv b b') :
  Equiv (a * b) (a * b') := by simp_rw [mul_comm]; exact mul_equiv_left a ha hbb'

theorem Sequence.mul_equiv {a b a' b' : ℕ → ℚ} (ha : (a : Sequence).IsCauchy) (hb' : (b' : Sequence).IsCauchy)
    (haa' : Equiv a a') (hbb' : Equiv b b') : Equiv (a * b) (a' * b') :=
  equiv_trans (mul_equiv_right _ ha hbb') (mul_equiv_left _ hb' haa')

/--
定义 5.3.9 实数的乘法

设$`x = LIM_{n → \infty}a_n`和$`y = LIM_{n → \infty}b_n`是实数，那么我们定义乘积$`xy`为$`xy := LIM_{n → \infty}(a_nb_n)`
-/
noncomputable instance Real.mul_inst : Mul Real where
  mul := fun x y ↦
    Quotient.liftOn₂ x y (fun a b ↦ LIM (a * b)) (by
      intro a b a' b' haa' hbb'
      change LIM ((a : ℕ → ℚ) * (b : ℕ → ℚ)) = LIM ((a' : ℕ → ℚ) * (b' : ℕ → ℚ))
      rw [LIM_eq_LIM]
      · exact Sequence.mul_equiv (by rw [CauchySequence.coe_to_sequence]; exact a.cauchy) (by rw [CauchySequence.coe_to_sequence]; exact b'.cauchy) haa' hbb'
      all_goals apply Sequence.IsCauchy.mul <;> rw [CauchySequence.coe_to_sequence] <;> convert @CauchySequence.cauchy ?_
    )

theorem Real.LIM_mul {a b : ℕ → ℚ} (ha : (a : Sequence).IsCauchy) (hb : (b : Sequence).IsCauchy) :
    LIM a * LIM b = LIM (a * b) := by
  rw [LIM_def ha, LIM_def hb]
  change LIM ((CauchySequence.mk' ha : ℕ → ℚ) * (CauchySequence.mk' hb : ℕ → ℚ)) = _
  simp only [CauchySequence.coe_coe]

instance Real.instRatCast : RatCast Real where
  ratCast := fun q ↦ Quotient.mk _ ((CauchySequence.mk' (a := fun _ ↦ q) (Sequence.IsCauchy.const q)))

theorem Real.ratCast_def (q : ℚ) : (q : Real) = LIM (fun _ ↦ q) := by rw [LIM_def]; rfl

/--
习题 5.3.3
-/
@[simp]
theorem Real.ratCast_inj (q r : ℚ) : (q : Real) = (r : Real) ↔ q = r := by
  refine ⟨?_, by intro h; rw[h]⟩
  intro h
  rw [ratCast_def, ratCast_def, LIM_eq_LIM (Sequence.IsCauchy.const _) (Sequence.IsCauchy.const _), Sequence.equiv_iff] at h
  by_contra
  obtain ⟨N, h⟩ := h (|q - r| / 2) (by grind)
  specialize h N (by simp); grind

instance Real.instOfNat {n : ℕ} : OfNat Real n where
  ofNat := ((n : ℚ) : Real)

instance Real.instNatCast : NatCast Real where
  natCast n := ((n : ℚ) : Real)

@[simp]
theorem Real.LIM.zero : LIM (fun _ ↦ (0 : ℚ)) = 0 := by rw [← ratCast_def 0]; rfl

instance Real.instIntCast : IntCast Real where
  intCast n := ((n : ℚ) : Real)

theorem Real.ratCast_add (a b : ℚ) : (a : Real) + (b : Real) = (a + b : ℚ) := by
  simp [ratCast_def, LIM_add (Sequence.IsCauchy.const _) (Sequence.IsCauchy.const _)]
  rfl

theorem Real.ratCast_mul (a b : ℚ) : (a : Real) * (b : Real) = (a * b : ℚ) := by
  simp [ratCast_def, LIM_mul (Sequence.IsCauchy.const _) (Sequence.IsCauchy.const _)]
  rfl

noncomputable instance Real.instNeg : Neg Real where
  neg x := ((-1 : ℚ) : Real) * x

theorem Real.neg_ratCast (a : ℚ) : (-a : Real) = (-a : ℚ) := by
  simp [ratCast_def]
  rw [show LIM (fun _ ↦ -a) = LIM fun _ ↦ (-1) * a by simp,
      show LIM (fun _ ↦ (-1) * a) = LIM ((fun _ ↦ -1) * fun _ ↦ a) by rfl,
      ← LIM_mul (Sequence.IsCauchy.const _) (Sequence.IsCauchy.const _),
      show LIM (fun _ ↦ -1) = (-1 : ℚ) by rw [← ratCast_def _]]
  rfl

theorem Real.neg_LIM {a : ℕ → ℚ} (ha : (a : Sequence).IsCauchy) : -LIM a = LIM (-a) := by
  change ((-1 : ℚ) : Real) * LIM a = LIM (-a)
  rw [ratCast_def, LIM_mul (Sequence.IsCauchy.const _) ha, show -a = -1 * a by simp]
  rfl

theorem Sequence.IsCauchy.neg {a : ℕ → ℚ} (ha : (a : Sequence).IsCauchy) :
    ((-a : ℕ → ℚ) : Sequence).IsCauchy := by
  rw [show -a = -1 * a by simp]
  exact IsCauchy.mul (IsCauchy.const (-1 : ℚ)) ha

/--
命题 5.3.11

命题 4.1.6 中所有的代数定律不仅对于整数成立，对于实数也是成立的。
-/
noncomputable instance Real.addGroup_inst : AddGroup Real :=
  AddGroup.ofLeftAxioms (by
    intro a b c
    obtain ⟨a, ha, rfl⟩ := eq_lim a
    obtain ⟨b, hb, rfl⟩ := eq_lim b
    obtain ⟨c, hc, rfl⟩ := eq_lim c
    rwa [LIM_add, LIM_add, LIM_add, LIM_add, add_assoc] <;>
    apply Sequence.IsCauchy.add <;>
    assumption
  ) (by
    intro a
    obtain ⟨a, ha, rfl⟩ := eq_lim a
    rw [← LIM.zero, LIM_add (Sequence.IsCauchy.const _) ha]
    congr; simp; rfl
  ) (by
    intro a
    obtain ⟨a, ha, rfl⟩ := eq_lim a
    rw [neg_LIM ha, LIM_add (Sequence.IsCauchy.neg ha) ha]
    simp; change LIM (fun _ ↦ (0 : ℚ)) = 0; simp
  )

theorem Real.sub_eq_add_neg (x y : Real) : x - y = x + (-y) := rfl

theorem Sequence.IsCauchy.sub {a b : ℕ → ℚ} (ha : (a : Sequence).IsCauchy) (hb : (b : Sequence).IsCauchy) :
    ((a - b : ℕ → ℚ) : Sequence).IsCauchy := by
  rw [show a - b = a + (-b) by ring]
  exact IsCauchy.add ha (IsCauchy.neg hb)

theorem Real.LIM_sub {a b : ℕ → ℚ} (ha : (a : Sequence).IsCauchy) (hb : (b : Sequence).IsCauchy) :
    LIM a - LIM b = LIM (a - b) := by
  rw [show a - b = a + (-b) by ring]
  rw [← LIM_add ha (Sequence.IsCauchy.neg hb), ← neg_LIM hb]
  rfl

theorem Real.ratCast_sub (a b : ℚ) : (a : Real) - (b : Real) = (a - b : ℚ) := by
  simp [sub_eq_add_neg, ratCast_add, neg_ratCast]; ring

noncomputable instance Real.instAddCommGroup : AddCommGroup Real where
  add_comm a b := by
    obtain ⟨a, ha, rfl⟩ := eq_lim a
    obtain ⟨b, hb, rfl⟩ := eq_lim b
    rw [LIM_add ha hb, LIM_add hb ha, add_comm]

noncomputable instance Real.instCommMonoid : CommMonoid Real where
  mul_comm a b := by
    obtain ⟨a, ha, rfl⟩ := eq_lim a
    obtain ⟨b, hb, rfl⟩ := eq_lim b
    rw [LIM_mul ha hb, LIM_mul hb ha, mul_comm]
  mul_assoc a b c := by
    obtain ⟨a, ha, rfl⟩ := eq_lim a
    obtain ⟨b, hb, rfl⟩ := eq_lim b
    obtain ⟨c, hc, rfl⟩ := eq_lim c
    rwa [LIM_mul, LIM_mul, LIM_mul, LIM_mul, mul_assoc] <;>
    apply Sequence.IsCauchy.mul <;>
    assumption
  one_mul a := by
    obtain ⟨a, ha, rfl⟩ := eq_lim a
    rw [show 1 = LIM (fun _ ↦ (1 : ℚ)) by rw [← ratCast_def 1]; rfl, LIM_mul (Sequence.IsCauchy.const _) ha]
    congr; ext; simp
  mul_one a := by
    obtain ⟨a, ha, rfl⟩ := eq_lim a
    rw [show 1 = LIM (fun _ ↦ (1 : ℚ)) by rw [← ratCast_def 1]; rfl, LIM_mul ha (Sequence.IsCauchy.const _)]
    congr; ext; simp

noncomputable instance Real.instCommRing : CommRing Real where
  left_distrib a b c := by
    obtain ⟨a, ha, rfl⟩ := eq_lim a
    obtain ⟨b, hb, rfl⟩ := eq_lim b
    obtain ⟨c, hc, rfl⟩ := eq_lim c
    rwa [LIM_mul, LIM_mul, LIM_add, LIM_add, LIM_mul, mul_add]
    · exact Sequence.IsCauchy.add hb hc
    all_goals apply Sequence.IsCauchy.mul <;>
    assumption
  right_distrib a b c := by
    obtain ⟨a, ha, rfl⟩ := eq_lim a
    obtain ⟨b, hb, rfl⟩ := eq_lim b
    obtain ⟨c, hc, rfl⟩ := eq_lim c
    rwa [LIM_mul, LIM_mul, LIM_add, LIM_add, LIM_mul, add_mul]
    · exact Sequence.IsCauchy.add ha hb
    all_goals apply Sequence.IsCauchy.mul <;>
    assumption
  zero_mul a := by
    obtain ⟨a, ha, rfl⟩ := eq_lim a
    rw [← LIM.zero, LIM_mul (Sequence.IsCauchy.const _) ha]
    congr; ext; simp
  mul_zero a := by
    obtain ⟨a, ha, rfl⟩ := eq_lim a
    rw [← LIM.zero, LIM_mul ha (Sequence.IsCauchy.const _)]
    congr; ext; simp
  mul_assoc a b c := by
    obtain ⟨a, ha, rfl⟩ := eq_lim a
    obtain ⟨b, hb, rfl⟩ := eq_lim b
    obtain ⟨c, hc, rfl⟩ := eq_lim c
    rwa [LIM_mul, LIM_mul, LIM_mul, LIM_mul, mul_assoc] <;>
    apply Sequence.IsCauchy.mul <;>
    assumption
  natCast_succ n := by
    change (((n + 1 : ℕ) : ℚ) : Real) = ((n : ℚ) : Real) + 1
    rw [ratCast_def, ratCast_def, show 1 = LIM (fun _ ↦ (1 : ℚ)) by rw [← ratCast_def 1]; rfl,
        LIM_add (Sequence.IsCauchy.const _) (Sequence.IsCauchy.const _)]
    congr; ext; simp
  intCast_negSucc n := by
    change ((Int.negSucc n : ℚ) : Real) = ((-1 : ℚ) : Real) * (((n + 1 : ℕ) : ℚ) : Real)
    rw [ratCast_def, ratCast_def, ratCast_def,
        LIM_mul (Sequence.IsCauchy.const _) (Sequence.IsCauchy.const _)]
    congr; ext; simp

abbrev Real.ratCast_hom : ℚ →+* Real where
  toFun := RatCast.ratCast
  map_zero' := by change (0 : Real) = 0; rfl
  map_one' := by change (1 : Real) = 1; rfl
  map_add' x y := by simp [ratCast_add]
  map_mul' x y := by simp [ratCast_mul]

/--
定义 5.3.12 远离$`0`的序列

称有理数序列$`(a_n)_{n = 1}^\infty`是*远离$`0`*的，当且仅当存在一个有理数$`c > 0`使得$`|a_n| ≥ c`对一切$`n ≥ 1`均成立。
-/
abbrev BoundedAwayZero (a : ℕ → ℚ) : Prop :=
  ∃ (c : ℚ), c > 0 ∧ ∀ n, |a n| ≥ c

theorem bounded_away_zero_def (a : ℕ → ℚ) : BoundedAwayZero a ↔
  ∃ (c : ℚ), c > 0 ∧ ∀ n, |a n| ≥ c := by rfl

/-- 例 5.3.13 -/
example : BoundedAwayZero (fun n ↦ (-1) ^ n) := by use 1; simp

example : ¬BoundedAwayZero (fun n ↦ 10 ^ (-(n : ℤ) - 1)) := by
  by_contra ⟨c, hc, h⟩
  specialize h (1 / c).ceil.toNat
  simp [max, show ¬c⁻¹.ceil ≤ 0 by simp [Rat.lt_ceil_iff, hc]] at h
  rw [show (10 : ℚ) ^ (-c⁻¹.ceil - 1) = (10 ^ ((1 / c).ceil + 1))⁻¹ by field_simp; simp [← Rat.zpow_add],
      ← inv_le_inv₀ (by nlinarith) hc] at h
  have : ∀ k : ℤ, (10 : ℚ) ^ k ≥ k := by
    intro k
    cases k with
    | ofNat k =>
      simp; trans 2 ^ k
      · norm_cast; exact Section_4_3.two_pow_geq k
      · gcongr; decide
    | negSucc k => trans 0 <;> simp; linarith
  grind [Rat.le_ceil]

end Chapter5
