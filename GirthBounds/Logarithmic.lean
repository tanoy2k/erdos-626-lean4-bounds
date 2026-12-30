import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# From power inequalities in `ℕ` to logarithmic bounds in `ℝ`
-/

namespace GirthBounds

/-- `b ^ r ≤ n` gives `r ≤ log n / log b`. -/
theorem le_log_div_log {b n r : ℕ} (hb : 2 ≤ b) (h : b ^ r ≤ n) :
    (r : ℝ) ≤ Real.log n / Real.log b := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hpos : (0 : ℝ) < (b : ℝ) ^ r := by positivity
  rw [le_div_iff₀ (Real.log_pos hb1), ← Real.log_pow]
  exact Real.log_le_log hpos (by exact_mod_cast h)

/-- The form in which `g` is the girth itself: no cycle is shorter than `g`. -/
theorem girth_le_of_pow_le {b n g : ℕ} (hb : 2 ≤ b) (h : b ^ ((g - 1) / 2) ≤ n) :
    (g : ℝ) ≤ 2 * Real.log n / Real.log b + 2 := by
  have h1 := le_log_div_log hb h
  have h2 : (g : ℝ) ≤ 2 * (((g - 1) / 2 : ℕ) : ℝ) + 2 := by
    exact_mod_cast (by omega : g ≤ 2 * ((g - 1) / 2) + 2)
  rw [mul_div_assoc]
  linarith

/-- Normalized version of `girth_le_of_pow_le`. -/
theorem girth_div_log_le_of_pow_le {b n g : ℕ} (hb : 2 ≤ b) (hn : 2 ≤ n)
    (h : b ^ ((g - 1) / 2) ≤ n) :
    (g : ℝ) / Real.log n ≤ 2 / Real.log b + 2 / Real.log n := by
  have hn1 : (0 : ℝ) < Real.log n := Real.log_pos (by exact_mod_cast hn)
  rw [div_le_iff₀ hn1]
  refine (girth_le_of_pow_le hb h).trans (le_of_eq ?_)
  field_simp

/-- The form in which `m` is a length such that there is no cycle of length `≤ m`. -/
theorem le_of_pow_half_le {b n m : ℕ} (hb : 2 ≤ b) (h : b ^ (m / 2) ≤ n) :
    (m : ℝ) ≤ 2 * Real.log n / Real.log b + 1 := by
  have h1 := le_log_div_log hb h
  have h2 : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : m ≤ 2 * (m / 2) + 1)
  rw [mul_div_assoc]
  linarith

/-- Parity-sensitive form: an extra factor `2` for odd `m` lowers the additive constant `1` to
`max 0 (1 - 2 * log 2 / log b)`. -/
theorem le_of_pow_half_le_of_odd {b n m : ℕ} (hb : 2 ≤ b) (h : b ^ (m / 2) ≤ n)
    (hodd : m % 2 = 1 → 2 * b ^ (m / 2) ≤ n) :
    (m : ℝ) ≤ 2 * Real.log n / Real.log b + max 0 (1 - 2 * Real.log 2 / Real.log b) := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hlb := Real.log_pos hb1
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h0
  · have h1 := le_log_div_log hb h
    have h2 : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m = 2 * (m / 2))
    have h3 := le_max_left (0 : ℝ) (1 - 2 * Real.log 2 / Real.log b)
    rw [mul_div_assoc]
    linarith
  · have hpos : (0 : ℝ) < (b : ℝ) ^ (m / 2) := by positivity
    have h1 : Real.log 2 + ((m / 2 : ℕ) : ℝ) * Real.log b ≤ Real.log n := by
      rw [← Real.log_pow, ← Real.log_mul two_ne_zero hpos.ne']
      exact Real.log_le_log (by positivity) (by exact_mod_cast hodd h0)
    have h2 : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : m = 2 * (m / 2) + 1)
    have h3 := le_max_right (0 : ℝ) (1 - 2 * Real.log 2 / Real.log b)
    have h4 : ((m / 2 : ℕ) : ℝ) ≤ (Real.log n - Real.log 2) / Real.log b := by
      rw [le_div_iff₀ hlb]
      linarith
    have h5 : 2 * Real.log n / Real.log b + (1 - 2 * Real.log 2 / Real.log b) =
        2 * ((Real.log n - Real.log 2) / Real.log b) + 1 := by ring
    linarith

end GirthBounds
