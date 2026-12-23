import Mathlib.Tactic
import Analysis.Section_5_4
import Analysis.Section_4_4

namespace Chapter5

open scoped Pointwise

/--
定义 5.5.1 上界

设$`E`是$`ℝ`的一个子集，并且设$`M`是一个实数。
称$`M`是$`E`的一个上界，当且仅当对于$`E`中任意一个元素$`x`都有$`x ≤ M`.
-/
theorem Real.upperBound_def (E : Set Real) (M : Real) : M ∈ upperBounds E ↔ ∀ x ∈ E, x ≤ M :=
  mem_upperBounds

theorem Real.lowerBound_def (E : Set Real) (M : Real) : M ∈ lowerBounds E ↔ ∀ x ∈ E, x ≥ M :=
  mem_lowerBounds

theorem Real.Icc_def (x y : Real) : .Icc x y = {z | x ≤ z ∧ z ≤ y} := rfl

theorem Real.mem_Icc (x y z : Real) : z ∈ Set.Icc x y ↔ x ≤ z ∧ z ≤ y := by simp [Real.Icc_def]

/-- 例 5.5.2 -/
example (M : Real) : M ∈ upperBounds (.Icc 0 1) ↔ M ≥ 1 := by
  grind [Real.upperBound_def, Real.Icc_def]

theorem Real.Ioi_def (x : Real) : .Ioi x = {z | z > x} := rfl

/-- 例 5.5.3 -/
example : ¬∃ M : Real, M ∈ upperBounds (.Ioi 0) := by
  simp [Real.upperBound_def, Real.Ioi_def]
  intro x; use |x| + 1; grind

/-- 例 5.5.4 -/
example : ∀ M, M ∈ upperBounds (∅ : Set Real) := by simp

theorem Real.upperBound_upper {M M' : Real} (h : M ≤ M') {E : Set Real} (hb : M ∈ upperBounds E) :
  M' ∈ upperBounds E := by grind [upperBound_def]

/--
定义 5.5.5 最小上界

设$`E`是$`ℝ`的一个子集，且$`M`是一个实数。
称$`M`是$`E`的一个*最小上界*，当且仅当
1. $`M`是$`E`的一个上界，同时
2. $`E`的任何其他上界$`M'`一定大于或等于$`M`
-/
theorem Real.isLUB_def (E : Set Real) (M : Real) :
  IsLUB E M ↔ M ∈ upperBounds E ∧ ∀ M' ∈ upperBounds E, M' ≥ M := by rfl

theorem Real.isGLB_def (E : Set Real) (M : Real) :
  IsGLB E M ↔ M ∈ lowerBounds E ∧ ∀ M' ∈ lowerBounds E, M' ≤ M := by rfl

/-- 例 5.5.6 -/
example : IsLUB (.Icc 0 1) (1 : Real) := by
  grind [Real.isLUB_def, Real.Icc_def, Real.upperBound_def]

/-- 例 5.5.7 -/
example : ¬∃ M, IsLUB (∅ : Set Real) M := by simp

/--
命题 5.5.8 最小上界的唯一性

设$`E`是$`ℝ`的一个子集，那么$`E`最多有一个最小上界。
-/
theorem Real.LUB_unique {E : Set Real} {M M' : Real} (h1 : IsLUB E M) (h2 : IsLUB E M') : M = M' := by
  grind [Real.isLUB_def]

theorem Real.bddAbove_def (E : Set Real) : BddAbove E ↔ ∃ M, M ∈ upperBounds E := Set.nonempty_def

theorem Real.bddBelow_def (E : Set Real) : BddBelow E ↔ ∃ M, M ∈ lowerBounds E := Set.nonempty_def

/--
习题 5.5.2
-/
theorem Real.upperBound_between {E : Set Real} {n : ℕ} {L K : ℤ} (hLK : L < K)
  (hK : K * ((1 / (n + 1) : ℚ) : Real) ∈ upperBounds E) (hL : L * ((1 / (n + 1) : ℚ) : Real) ∉ upperBounds E) :
    ∃ m, L < m ∧ m ≤ K ∧ m * ((1 / (n + 1) : ℚ) : Real) ∈ upperBounds E
    ∧ (m - 1) * ((1 / (n + 1) : ℚ) : Real) ∉ upperBounds E := by
  simp_all [upperBound_def]
  obtain ⟨x, hx, hLx⟩ := hL
  by_contra!
  have : ∀ k : ℤ, 0 ≤ k → ∀ x ∈ E, x ≤ (K - k) * (n + 1 : Real)⁻¹ := by
    intro k hpos
    lift k to ℕ using hpos
    induction k with
    | zero => simpa
    | succ k ih =>
      specialize this (K - k) (by
        have : L * (n + 1 : Real)⁻¹ < (K - k) * (n + 1 : Real)⁻¹ := calc
          _ < x := hLx
          _ ≤ _ := ih x hx
        field_simp at this
        exact_mod_cast this
      ) (by simp) (by simp; exact ih)
      simp_all; rwa [← sub_sub]
  specialize this (K - L) (by simp [le_of_lt hLK]) x hx
  simp at this; linarith

/--
习题 5.5.3
-/
theorem Real.upperBound_discrete_unique {E : Set Real} {n : ℕ} {m m' : ℤ}
  (hm1 : (((m : ℚ) / (n + 1) : ℚ) : Real) ∈ upperBounds E)
  (hm2 : (((m : ℚ) / (n + 1) - 1 / (n + 1) : ℚ) : Real) ∉ upperBounds E)
  (hm'1 : (((m' : ℚ) / (n + 1) : ℚ) : Real) ∈ upperBounds E)
  (hm'2 : (((m' : ℚ) / (n + 1) - 1 / (n + 1) : ℚ) : Real) ∉ upperBounds E) :
    m = m' := by
  simp_all [upperBound_def]
  by_contra
  wlog h : m < m'
  · exact this hm'1 hm'2 hm1 hm2 (by grind) (by grind)
  obtain ⟨x, hx, hxm'⟩ := hm'2
  have : (m' - 1 : Real) / (n + 1) < m / (n + 1) := calc
    _ = m' / (n + 1) - (n + 1 : Real)⁻¹ := by field_simp
    _ < x := hxm'
    _ ≤ _ := hm1 x hx
  field_simp at this
  linarith [show m' - 1 < m by exact_mod_cast this]

theorem Sequence.IsCauchy.abs {a : ℕ → ℚ} (ha : (a : Sequence).IsCauchy) :
    ((|a| : ℕ → ℚ) : Sequence).IsCauchy := by
  rw [coe] at *
  intro ε hε; obtain ⟨N, _⟩ := ha ε hε
  use N; simp; grind

theorem Real.LIM.abs_eq {a b : ℕ → ℚ} (ha : (a : Sequence).IsCauchy) (hb : (b : Sequence).IsCauchy)
    (h : LIM a = LIM b) : LIM |a| = LIM |b| := by
  rw [LIM_eq_LIM ha.abs hb.abs, Sequence.equiv_iff]
  rw [LIM_eq_LIM ha hb, Sequence.equiv_iff] at h
  intro ε hε; obtain ⟨N, _⟩ := h ε hε
  use N; simp; grind

theorem Real.LIM_abs_eq_pos {a : ℕ → ℚ} (h : LIM a > 0) (ha : (a : Sequence).IsCauchy) :
    LIM a = LIM |a| := by
  rw [← isPos_iff] at h
  obtain ⟨a', _, hc, h⟩ := h
  rw [h, LIM_eq_LIM hc ha.abs, Sequence.equiv_iff]
  rw [LIM_eq_LIM ha hc, Sequence.equiv_iff] at h
  intro ε hε; obtain ⟨N, h⟩ := h ε hε
  use N; simp
  -- a' n = |a' n|, so |a' n - |a n|| = ||a' n| - |a n|| ≤ |a' n - a n| ≤ ε
  grind

theorem Real.LIM_abs {a : ℕ → ℚ} (ha : (a : Sequence).IsCauchy) : |LIM a| = LIM |a| := by
  obtain (h | h | h) := (LIM a).trichotomous' 0
  · rw [← LIM_abs_eq_pos h ha, _root_.abs_of_nonneg (le_of_lt h)]
  · obtain ⟨_, _, hc, h'⟩ := (isNeg_iff _).mpr h
    rw [h', _root_.abs_of_neg (h' ▸ h), neg_LIM hc, LIM_eq_LIM hc.neg ha.abs, Sequence.equiv_iff]
    rw [LIM_eq_LIM ha hc, Sequence.equiv_iff] at h'
    intro ε hε; obtain ⟨N, h'⟩ := h' ε hε; use N; simp; grind
  · simp [h]
    rw [← LIM.zero, LIM_eq_LIM ha (Sequence.IsCauchy.const _), Sequence.equiv_iff] at h
    rw [← LIM.zero, LIM_eq_LIM (Sequence.IsCauchy.const _) ha.abs, Sequence.equiv_iff]
    intro ε hε; obtain ⟨N, h⟩ := h ε hε; use N; simp; grind

theorem Real.LIM_of_le' {x : Real} {a : ℕ → ℚ} (hcauchy : (a : Sequence).IsCauchy) (h : ∃ N, ∀ n ≥ N, a n ≤ x) :
    LIM a ≤ x := by
  choose N h using h
  let a' : ℕ → ℚ := fun n ↦ a (n + N)
  have hc : (a' : Sequence).IsCauchy := by
    rw [Sequence.IsCauchy.coe] at hcauchy ⊢
    intro ε hε; obtain ⟨N', _⟩ := hcauchy ε hε
    use N' - N; grind
  have : LIM a = LIM a' := by
    rw [LIM_eq_LIM hcauchy hc, Sequence.equiv_iff]
    rw [Sequence.IsCauchy.coe] at hcauchy
    intro ε hε; obtain ⟨N, _⟩ := hcauchy ε hε
    use N; grind
  simp [this, LIM_of_le (x := x) hc (by grind)]

/--
习题 5.5.4
-/
theorem Real.LIM_of_Cauchy {q : ℕ → ℚ} (hq : ∀ M, ∀ n ≥ M, ∀ n' ≥ M, |q n - q n'| ≤ 1 / (M + 1)) :
    (q : Sequence).IsCauchy ∧ ∀ M, |q M - LIM q| ≤ 1 / (M + 1) := by
  have hc : (q : Sequence).IsCauchy := by
    rw [Sequence.IsCauchy.coe]
    intro ε hε; use ε⁻¹.floor.toNat
    intro j hj k hk; specialize hq ε⁻¹.floor.toNat j hj k hk
    have : (ε⁻¹.floor.toNat : ℚ) = ε⁻¹.floor := by exact_mod_cast (
      have : 0 < ε⁻¹.floor + 1 := by exact_mod_cast (calc
        0 < ε⁻¹ := by simp [hε]
        _ < ε⁻¹.floor + 1 := by simpa using Rat.lt_floor_add_one _
      )
      by simpa using this
    )
    simp [this] at hq
    calc
      _ ≤ (ε⁻¹.floor + 1 : ℚ)⁻¹ := hq
      _ ≤ (ε⁻¹)⁻¹ := by gcongr; exact le_of_lt (by simpa using Rat.lt_floor_add_one _)
      _ = _ := by simp
  refine ⟨hc, ?_⟩; intro M
  rw [show q M = LIM fun _ ↦ q M by rw [ratCast_def _],
      LIM_sub (Sequence.IsCauchy.const _) hc,
      LIM_abs ((Sequence.IsCauchy.const _).sub hc)]
  apply LIM_of_le' ((Sequence.IsCauchy.const _).sub hc).abs
  use M; intro n hn; specialize hq M M (by simp) n hn
  simpa using ratCast_ordered_hom.monotone' hq

lemma Real.LUB_claim1 (n : ℕ) {E : Set Real} (hE : Set.Nonempty E) (hbound : BddAbove E) :
    ∃! m : ℤ, (((m : ℚ) / (n + 1) : ℚ) : Real) ∈ upperBounds E
              ∧ ¬(((m : ℚ) / (n + 1) - 1 / (n + 1) : ℚ) : Real) ∈ upperBounds E := by
  set x₀ := Set.Nonempty.some hE
  observe hx₀ : x₀ ∈ E
  set ε := ((1 / (n + 1) : ℚ) : Real)
  have hpos : ε.IsPos := by simp [isPos_iff, ε]; positivity
  apply existsUnique_of_exists_of_unique
  · rw [bddAbove_def] at hbound; obtain ⟨M, hbound⟩ := hbound
    choose K _ hK using le_mul hpos M
    choose L' _ hL using le_mul hpos (-x₀)
    set L := -(L' : ℤ)
    have claim1_1 : L * ε < x₀ := by simp [L]; linarith
    have claim1_2 : L * ε ∉ upperBounds E := by grind [upperBound_def]
    have claim1_3 : (K : Real) > (L : Real) := by
      contrapose! claim1_2
      replace claim1_2 := mul_le_mul_left claim1_2 hpos
      simp_rw [mul_comm] at claim1_2
      replace claim1_2 : M ≤ L * ε := by order
      grind [upperBound_def]
    have claim1_4 : ∃ m : ℤ, L < m ∧ m ≤ K ∧ m * ε ∈ upperBounds E ∧ (m - 1) * ε ∉ upperBounds E := by
      convert Real.upperBound_between (n := n) _ _ claim1_2
      · qify; rwa [← gt_iff_lt, gt_of_coe]
      simp [ε] at *; apply upperBound_upper _ hbound; order
    choose m _ _ hm hm' using claim1_4; use m
    have : (m / (n + 1) : ℚ) = m * ε := by simp [ε]; field_simp
    exact ⟨by convert hm, by convert hm'; simp [this, sub_mul, ε]⟩
  grind [upperBound_discrete_unique]

lemma Real.LUB_claim2 {E : Set Real} (N : ℕ) {a b : ℕ → ℚ}
    (hb : ∀ n, b n = 1 / (n + 1))
    (hm1 : ∀ (n : ℕ), ↑(a n) ∈ upperBounds E)
    (hm2 : ∀ (n : ℕ), ↑((a - b) n) ∉ upperBounds E) :
    ∀ n ≥ N, ∀ n' ≥ N, |a n - a n'| ≤ 1 / (N + 1) := by
  intro n hn n' hn'
  rw [abs_le]
  split_ands
  · specialize hm1 n; specialize hm2 n'
    have bound1 : ((a - b) n') < a n := by rw [lt_of_coe]; contrapose! hm2; grind [upperBound_upper]
    have bound3 : 1 / ((n' : ℚ) + 1) ≤ 1 / (N + 1) := by gcongr
    rw [← neg_le_neg_iff] at bound3; rw [Pi.sub_apply] at bound1; grind
  specialize hm1 n'; specialize hm2 n
  have bound1 : ((a - b) n) < a n' := by rw [lt_of_coe]; contrapose! hm2; grind [upperBound_upper]
  have bound2 : ((a - b) n) = a n - 1 / (n + 1) := by simp [hb n]
  have bound3 : 1 / ((n + 1) : ℚ) ≤ 1 / (N + 1) := by gcongr
  linarith

/--
定理 5.5.9 最小上界的存在性

设$`E`是$`ℝ`的一个非空子集，如果$`E`有上界（即$`E`有一个上界$`M`），那么它必定恰好有一个最小上界。
-/
theorem Real.LUB_exist {E : Set Real} (hE : Set.Nonempty E) (hbound : BddAbove E) : ∃ S, IsLUB E S := by
  set x₀ := hE.some
  have hx₀ : x₀ ∈ E := hE.some_mem
  set m : ℕ → ℤ := fun n ↦ (LUB_claim1 n hE hbound).exists.choose
  set a : ℕ → ℚ := fun n ↦ (m n : ℚ) / (n + 1)
  set b : ℕ → ℚ := fun n ↦ 1 / (n + 1)
  have claim1 (n : ℕ) := LUB_claim1 n hE hbound
  have hb : (b : Sequence).IsCauchy := .harmonic'
  have hm1 (n : ℕ) := (claim1 n).exists.choose_spec.1
  have hm2 (n : ℕ) : ¬((a - b) n : Real) ∈ upperBounds E := (claim1 n).exists.choose_spec.2
  have claim2 (N : ℕ) := LUB_claim2 N (by aesop) hm1 hm2
  have claim3 : (a : Sequence).IsCauchy := (LIM_of_Cauchy claim2).1
  set S := LIM a; use S
  have claim4 : S = LIM (a - b) := by
    have : LIM b = 0 := LIM.harmonic
    simp [← LIM_sub claim3 hb, S, this]
  rw [isLUB_def, upperBound_def]
  split_ands
  · intro x hx; apply LIM_of_ge claim3; intro n
    exact (upperBound_def E (a n)).mp (hm1 n) x hx
  intro y hy
  have claim5 (n : ℕ) : y ≥ (a - b) n := by contrapose! hm2; use n; apply upperBound_upper _ hy; order
  rw [claim4]; apply LIM_of_le _ claim5; solve_by_elim [Sequence.IsCauchy.sub]

inductive ExtendedReal where
| neg_infty : ExtendedReal
| real (x : Real) : ExtendedReal
| infty : ExtendedReal

instance ExtendedReal.inst_Top : Top ExtendedReal where
  top := infty

instance ExtendedReal.inst_Bot : Bot ExtendedReal where
  bot := neg_infty

instance ExtendedReal.coe_real : Coe Real ExtendedReal where
  coe x := ExtendedReal.real x

instance ExtendedReal.real_coe : Coe ExtendedReal Real where
  coe X := match X with
  | neg_infty => 0
  | real x => x
  | infty => 0

abbrev ExtendedReal.IsFinite (X : ExtendedReal) : Prop := match X with
  | neg_infty => False
  | real _ => True
  | infty => False

theorem ExtendedReal.finite_eq_coe {X : ExtendedReal} (hX : X.IsFinite) :
    X = ((X : Real) : ExtendedReal) := by
  cases X <;> try simp [IsFinite] at hX
  simp

open Classical in
/--
定义 5.5.10 上确界

设$`E`是实数集的一个子集，如果$`E`是非空的并且存在上界，那么我们定义$`\sup(E)`为$`E`的最小上界（根据定理 5.5.9 可知，该定义是明确的）。
我们引入两个额外的符号$`+\infty`和$`-\infty`. 如果$`E`是非空的并且没有上界，那么我们令$`\sup(E) := +\infty`；如果$`E`是空集，我们令$`\sup(E) := -\infty`.
称$`\sup(E)`是$`E`的*上确界*，也记作$`\sup E`.
-/
noncomputable abbrev ExtendedReal.sup (E : Set Real) : ExtendedReal :=
  if h1 : E.Nonempty then (if h2 : BddAbove E then ((Real.LUB_exist h1 h2).choose : Real) else ⊤) else ⊥

theorem ExtendedReal.sup_of_empty : sup ∅ = ⊥ := by simp [sup]

theorem ExtendedReal.sup_of_unbounded {E : Set Real} (hb : ¬BddAbove E) : sup E = ⊤ := by
  have hE : E.Nonempty := by contrapose! hb; simp [hb]
  simp [sup, hE, hb]

theorem ExtendedReal.sup_of_bounded {E : Set Real} (hnon : E.Nonempty) (hb : BddAbove E) :
    IsLUB E (sup E) := by
  simp [hnon, hb, sup]; exact (Real.LUB_exist hnon hb).choose_spec

theorem ExtendedReal.sup_of_bounded_finite {E : Set Real} (hnon : E.Nonempty) (hb : BddAbove E) :
  (sup E).IsFinite := by simp [sup, hnon, hb, IsFinite]

/--
命题 5.5.12

存在一个正实数$`x`使得$`x ^ 2 = 2`.
-/
theorem Real.exist_sqrt_two : ∃ x : Real, x ^ 2 = 2 := by
  set E := {y : Real | y ≥ 0 ∧ y ^ 2 < 2}
  have claim1 : 2 ∈ upperBounds E := by
    rw [upperBound_def]
    intro y hy; simp [E] at hy; contrapose! hy
    intro hpos
    calc
      _ ≤ 2 * 2 := by norm_num
      _ ≤ y * y := by gcongr
      _ = y ^ 2 := by ring
  have claim1' : BddAbove E := by rw [bddAbove_def]; use 2
  have claim2 : 1 ∈ E := by simp [E]
  observe claim2' : E.Nonempty
  set x := ((ExtendedReal.sup E) : Real)
  have claim3 : IsLUB E x := by grind [ExtendedReal.sup_of_bounded]
  have claim4 : x ≥ 1 := by grind [isLUB_def, upperBound_def]
  have claim5 : x ≤ 2 := by grind [isLUB_def]
  have claim6 : x.IsPos := by rw [isPos_iff]; linarith
  use x; obtain h | h | h := trichotomous' (x ^ 2) 2
  · have claim11 : ∃ ε, 0 < ε ∧ ε < 1 ∧ x ^ 2 - 4 * ε > 2 := by
      set ε := min (1 / 2) ((x ^ 2 - 2) / 8)
      have hx : x ^ 2 - 2 > 0 := by linarith
      have hε : 0 < ε := by positivity
      observe hε1 : ε ≤ 1 / 2
      observe hε2 : ε ≤ (x ^ 2 - 2) / 8
      refine' ⟨ε, hε, _, _⟩ <;> linarith
    choose ε hε1 hε2 hε3 using claim11
    have claim12 : (x - ε) ^ 2 > 2 := calc
      _ = x ^ 2 - 2 * ε * x + ε * ε := by ring
      _ ≥ x ^ 2 - 2 * ε * 2 + 0 * 0 := by gcongr
      _ = x ^ 2 - 4 * ε := by ring
      _ > 2 := hε3
    have why (y : Real) (hy : y ∈ E) : x - ε ≥ y :=
      le_of_lt ((pow_lt_pow_iff_left₀ hy.1 (by grind) (by decide)).mp (hy.2.trans claim12))
    have claim13 : x - ε ∈ upperBounds E := by rwa [upperBound_def]
    have claim14 : x ≤ x - ε := by grind [isLUB_def]
    linarith
  · have claim7 : ∃ ε, 0 < ε ∧ ε < 1 ∧ x ^ 2 + 5 * ε < 2 := by
      set ε := min (1 / 2) ((2 - x ^ 2) / 10)
      have hx : 2 - x ^ 2 > 0 := by linarith
      have hε : 0 < ε := by positivity
      have hε1 : ε ≤ 1 / 2 := min_le_left _ _
      have hε2 : ε ≤ (2 - x ^ 2) / 10 := min_le_right _ _
      refine ⟨ε, hε, ?_, ?_⟩ <;> linarith
    choose ε hε1 hε2 hε3 using claim7
    have claim8 : (x + ε) ^ 2 < 2 := calc
      _ = x ^ 2 + (2 * x) * ε + ε * ε := by ring
      _ ≤ x ^ 2 + (2 * 2) * ε + 1 * ε := by gcongr
      _ = x ^ 2 + 5 * ε := by ring
      _ < 2 := hε3
    have claim9 : x + ε ∈ E := by simp [E, claim8]; linarith
    have claim10 : x + ε ≤ x := by grind [isLUB_def, upperBound_def]
    linarith
  assumption

/--
注 5.5.13
-/
theorem Real.exist_irrational : ∃ x : Real, ¬∃ q : ℚ, x = (q : Real) := by
  obtain ⟨x, hx⟩ := exist_sqrt_two
  use x; by_contra ⟨q, rfl⟩
  norm_cast at hx
  have : ∃ x : ℚ, x ^ 2 = 2 := ⟨q, hx⟩
  have := Rat.not_exists_sqrt_two
  contradiction

theorem Real.mem_neg (E : Set Real) (x : Real) : x ∈ -E ↔ -x ∈ E := Set.mem_neg

/--
习题 5.5.1
-/
theorem Real.inf_neg {E : Set Real} {M : Real} (h : IsLUB E M) : IsGLB (-E) (-M) := by
  simp only [isLUB_def, upperBound_def] at h
  simp only [isGLB_def, lowerBound_def]
  constructor
  · intro _ hx
    rw [mem_neg] at hx
    exact neg_le.mp (h.1 _ hx)
  · intro _ hx
    exact le_neg.mp (h.2 _ (by intros; exact le_neg.mp (hx _ (by simpa))))

theorem Real.GLB_exist {E : Set Real} (hE : Set.Nonempty E) (hbound : BddBelow E) : ∃ S, IsGLB E S := by
  use -ExtendedReal.sup (-E)
  simp [ExtendedReal.sup, hE, hbound]
  generalize_proofs h
  simpa using (inf_neg h.choose_spec)

open Classical in
noncomputable abbrev ExtendedReal.inf (E : Set Real) : ExtendedReal :=
  if h1 : E.Nonempty then (if h2 : BddBelow E then ((Real.GLB_exist h1 h2).choose : Real) else ⊥) else ⊤

theorem ExtendedReal.inf_of_empty : inf ∅ = ⊤ := by simp [inf]

theorem ExtendedReal.inf_of_unbounded {E : Set Real} (hb : ¬BddBelow E) : inf E = ⊥ := by
  have hE : E.Nonempty := by contrapose! hb; simp [hb]
  simp [inf, hE, hb]

theorem ExtendedReal.inf_of_bounded {E : Set Real} (hnon : E.Nonempty) (hb : BddBelow E) :
  IsGLB E (inf E) := by simp [hnon, hb, inf]; exact (Real.GLB_exist hnon hb).choose_spec

theorem ExtendedReal.inf_of_bounded_finite {E : Set Real} (hnon : E.Nonempty) (hb : BddBelow E) :
  (inf E).IsFinite := by simp [inf, hnon, hb, IsFinite]

/--
习题 5.5.5
-/
theorem Real.irrat_between {x y : Real} (hxy : x < y) : ∃ z, x < z ∧ z < y ∧ ¬∃ q : ℚ, z = (q : Real) := by
  obtain ⟨q, hq1, hq2⟩ := rat_between hxy
  obtain ⟨z, hz⟩ := exist_sqrt_two
  have hnz : z ≠ 0 := by grind
  obtain ⟨N, hpos, hN⟩ := exist_inv_nat_le (x := (y - q) / |z|) (by simp [isPos_iff, hq2, hnz])
  -- 实际上存在更简单的构造方法，比如从(x - √2, y - √2)这个区间取一个有理数q，则q + √2满足上述条件
  use q + |z| / N
  split_ands
  · calc
      x < q := hq1
      _ < q + |z| / N := by simp [hpos, hnz]
  · field_simp at hN
    calc
      _ < q + (N * (y - q)) / N := by gcongr
      _ = q + (y - q) := by field_simp
      _ = y := by ring
  · by_contra ⟨q', hq'⟩
    have : ((N : Real) * q' - N * q) ^ 2 = 2 := by
      field_simp at hq'
      rw [mul_comm, add_comm] at hq'
      simp [← eq_sub_of_add_eq hq', hz]
    have : ∃ x : ℚ, x ^ 2 = 2 := ⟨_, by exact_mod_cast this⟩
    have := Rat.not_exists_sqrt_two
    contradiction

noncomputable instance Real.inst_SupSet : SupSet Real where
  sSup E := ((ExtendedReal.sup E) : Real)

noncomputable instance Real.inst_conditionallyCompleteLattice : ConditionallyCompleteLattice Real :=
  conditionallyCompleteLatticeOfLatticeOfsSup Real
  (by intros; solve_by_elim [ExtendedReal.sup_of_bounded])
  (by
    rintro ⟨a, ha⟩
    by_cases h : a < 0
    · have := ha (2 * a); linarith
    · have := ha (-1); linarith
  )

theorem ExtendedReal.sSup_of_bounded {E : Set Real} (hnon : E.Nonempty) (hb : BddAbove E) :
  IsLUB E (sSup E) := sup_of_bounded hnon hb

end Chapter5
