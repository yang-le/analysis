import Mathlib.Tactic

/--
命题 4.4.1 由有理数确定的整数散布

设$`x`是一个有理数，那么存在一个整数$`n`使得$`n ≤ x < n + 1`.
事实上，这个整数是唯一的（即对每一个$`x`，只有一个$`n`使得$`n ≤ x < n + 1`）。
特别地，存在一个自然数$`N`使得$`N > x`（也就是，不存在某个大于全体自然数的有理数）。
-/
theorem Rat.between_int (x : ℚ) : ∃! n : ℤ, n ≤ x ∧ x < n + 1 := by
  rw [← num_div_den x]
  cases x.num with
  | ofNat num =>
    let q := num / x.den
    have hex : (Int.ofNat q : ℚ) ≤ Int.ofNat num / x.den ∧ Int.ofNat num / x.den < Int.ofNat q + (1 : ℚ) := by
      simp
      rw [← Nat.div_add_mod num x.den]
      field_simp
      constructor
      · grind
      · simp [q, mul_add, Nat.mod_lt num (show 0 < x.den by grind only [x.den_nz])]
    apply ExistsUnique.intro (Int.ofNat q)
    · exact hex
    · intro y ⟨hy1, hy2⟩
      by_contra
      by_cases h : y < Int.ofNat q
      · have : Int.ofNat num / x.den < (Int.ofNat q : ℚ) := by
          calc
            _ < y + (1 : ℚ) := hy2
            _ ≤ _ := by exact_mod_cast (show y + 1 ≤ Int.ofNat q by omega)
        grind
      · have h : y > Int.ofNat q := by omega
        have : Int.ofNat num / x.den ≥ Int.ofNat q + (1 : ℚ) := by
          calc
            _ ≥ (y : ℚ) := hy1
            _ ≥ _ := by exact_mod_cast (show y ≥ Int.ofNat q + 1 by omega)
        grind
  | negSucc num =>
    let q := num / x.den
    have hex : (Int.negSucc q : ℚ) ≤ Int.negSucc num / x.den ∧ Int.negSucc num / x.den < Int.negSucc q + (1 : ℚ) := by
      simp
      rw [← Nat.div_add_mod num x.den]
      field_simp
      constructor
      · exact_mod_cast (by grind [Nat.mod_lt num (show 0 < x.den by grind only [x.den_nz])])
      · grind
    apply ExistsUnique.intro (Int.negSucc q)
    · exact hex
    · intro y ⟨hy1, hy2⟩
      by_contra
      by_cases h : y < Int.negSucc q
      · have : Int.negSucc num / x.den < (Int.negSucc q : ℚ) := by
          calc
            _ < y + (1 : ℚ) := hy2
            _ ≤ _ := by exact_mod_cast (show y + 1 ≤ Int.negSucc q by omega)
        grind
      · have : Int.negSucc num / x.den ≥ Int.negSucc q + (1 : ℚ) := by
          calc
            _ ≥ (y : ℚ) := hy1
            _ ≥ _ := by exact_mod_cast (show y ≥ Int.negSucc q + 1 by omega)
        grind

theorem Nat.exists_gt (x : ℚ) : ∃ n : ℕ, n > x := by
  obtain ⟨n, hn, _⟩ := x.between_int
  cases n with
  | ofNat n =>
    simp at hn
    use n + 1
    simp [hn]
  | negSucc n =>
    simp at hn
    use 0
    calc
      _ ≥ -(n : ℚ) := by simp
      _ > _ := by simp [hn]

/--
命题 4.4.3 由有理数确定的有理数散布

如果$`x, y`是两个有理数，并且满足$`x < y`，那么存在第三个有理数$`z`使得$`x < z < y`.
-/
theorem Rat.exists_between_rat {x y : ℚ} (h : x < y) : ∃ z : ℚ, x < z ∧ z < y := by
  use (x + y) / 2
  have h' : x / 2 < y / 2 := by
    rw [show x / 2 = x * (1 / 2) by ring, show y / 2 = y * (1 / 2) by ring]
    apply mul_lt_mul_of_pos_right h; positivity
  constructor
  · convert add_lt_add_right h' (x / 2) using 1 <;> ring
  convert add_lt_add_right h' (y / 2) using 1 <;> ring

/--
习题 4.4.2
-/
theorem Nat.no_infinite_descent : ¬∃ a : ℕ → ℕ, ∀ n, a (n + 1) < a n := by
  by_contra ⟨a, ha⟩
  have : ∀ (k n : ℕ), a n ≥ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro n
      calc
        _ > a (n + 1) := ha _
        _ ≥ k := ih _
  have := this (a 0) 1
  grind

def Int.infinite_descent : Decidable (∃ a : ℕ → ℤ, ∀ n, a (n + 1) < a n) := by
  apply isTrue
  use Int.negSucc
  grind

def Rat.pos_infinite_descent : Decidable (∃ a : ℕ → {x : ℚ // 0 < x}, ∀ n, a (n + 1) < a n) := by
  apply isTrue
  use fun n ↦ ⟨1 / (n + 1), by simp; linarith⟩
  intro n
  simp; field_simp; linarith

#check even_iff_exists_two_mul

#check odd_iff_exists_bit1

theorem Nat.even_or_odd'' (n : ℕ) : Even n ∨ Odd n := by
  have hn := Nat.div_add_mod n 2
  have hn' := Nat.mod_lt n (show 0 < 2 by simp)
  by_cases hn'' : n % 2 = 0
  · left
    use n / 2
    simp [hn''] at hn
    rw [← hn]; simp; ring
  · have hn'' : n % 2 = 1 := by omega
    right
    use n / 2
    simp [hn''] at hn
    exact hn.symm

theorem Nat.no_even_add_odd (n : ℕ) : ¬(Even n ∧ Odd n) := by
  by_contra ⟨⟨b1, _⟩, ⟨b2, _⟩⟩
  have : 2 * (b1 - b2) = 1 := by grind
  have : 2 * (b1 - b2) ≠ 1 := by simp
  contradiction

#check Nat.rec

/--
命题 4.4.4

不存在有理数$`x`使得$`x^2 = 2`.
-/
theorem Rat.not_exists_sqrt_two : ¬∃ x : ℚ, x ^ 2 = 2 := by
  by_contra h; choose x hx using h
  have hnon : x ≠ 0 := by aesop
  wlog hpos : x > 0
  · apply this _ _ _ (show -x > 0 by simp; order) <;> grind
  have hrep : ∃ p q : ℕ, p > 0 ∧ q > 0 ∧ p ^ 2 = 2 * q ^ 2 := by
    use x.num.toNat, x.den
    observe hnum_pos : x.num > 0
    observe hden_pos : x.den > 0
    refine ⟨by simp [hpos], hden_pos, ?_⟩
    rw [← num_div_den x] at hx; field_simp at hx
    have hnum_cast : x.num = x.num.toNat := Int.eq_natCast_toNat.mpr (by positivity)
    rw [hnum_cast] at hx; norm_cast at hx; grind
  set P : ℕ → Prop := fun p ↦ p > 0 ∧ ∃ q > 0, p ^ 2 = 2 * q ^ 2
  have hP : ∃ p, P p := by aesop
  have hiter (p : ℕ) (hPp : P p) : ∃ q, q < p ∧ P q := by
    obtain hp | hp := p.even_or_odd''
    · rw [even_iff_exists_two_mul] at hp
      obtain ⟨k, rfl⟩ := hp
      choose q hpos hq using hPp.2
      have : q ^ 2 = 2 * k ^ 2 := by linarith
      use q; constructor
      · nlinarith
      exact ⟨hpos, k, by linarith [hPp.1], this⟩
    have h1 : Odd (p ^ 2) := by
      rw [odd_iff_exists_bit1] at *
      obtain ⟨k, rfl⟩ := hp
      use 2 * k ^ 2 + 2 * k
      ring
    have h2 : Even (p ^ 2) := by
      choose q hpos hq using hPp.2
      rw [even_iff_exists_two_mul]
      use q ^ 2
    observe : ¬(Even (p ^ 2) ∧ Odd (p ^ 2))
    tauto
  classical
  set f : ℕ → ℕ := fun p ↦ if hPp : P p then (hiter p hPp).choose else 0
  have hf (p : ℕ) (hPp : P p) : (f p < p) ∧ P (f p) := by
    simp [f, hPp]; exact (hiter p hPp).choose_spec
  choose p hP using hP
  set a : ℕ → ℕ := Nat.rec p (fun n p ↦ f p)
  have ha (n :ℕ) : P (a n) := by
    induction n with
    | zero => exact hP
    | succ n ih => exact (hf _ ih).2
  have hlt (n : ℕ) : a (n + 1) < a n := by
    have : a (n + 1) = f (a n) := n.rec_add_one p (fun n p ↦ f p)
    rw [this]; exact (hf _ (ha n)).1
  exact Nat.no_infinite_descent ⟨a, hlt⟩

/--
命题 4.4.5

对于任意有理数$`ε > 0`，存在一个非负的有理数$`x`使得$`x^2 < 2 < (x + ε)^2`.
-/
theorem Rat.exists_approx_sqrt_two {ε : ℚ} (hε : ε > 0) : ∃ x ≥ (0 : ℚ), x ^ 2 < 2 ∧ 2 < (x + ε) ^ 2 := by
  by_contra! h
  have (n : ℕ) : (n * ε) ^ 2 < 2 := by
    induction' n with n hn; simp
    simp [add_mul]
    apply lt_of_le_of_ne (h (n * ε) (by positivity) hn)
    have := not_exists_sqrt_two
    aesop
  choose n hn using Nat.exists_gt (2 / ε)
  rw [gt_iff_lt, div_lt_iff₀', mul_comm, ← sq_lt_sq₀] at hn <;> try positivity
  grind

/-- 例 4.4.6 -/
example :
  let ε : ℚ := 1 / 1000
  let x : ℚ := 1414 / 1000
  x ^ 2 < 2 ∧ 2 < (x + ε) ^ 2 := by norm_num
