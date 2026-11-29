import OMAStatements.S_oeis_a301483
import Mathlib

namespace OMA.P_oeis_a301483
open PowerSeries OMA.S_oeis_a301483

def b : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | n + 3 => 3 * b (n + 2) + 3 * b (n + 1) + b n - 1

theorem fin (c : ℝ) (hc : c ^ 3 = 2) (h1 : 1.2599 < c) (h2 : c < 1.26) (x y Qv e : ℝ)
    (hQm : Qv = (c - 1) * x ^ 2 + (c ^ 2 + c - 2) * x * y + y ^ 2)
    (hle : Qv ≤ 13 * c ^ 2 + 14 * c - 38)
    (hyv : y = (c ^ 2 + 2 * c - 2) * e - 1) : 0 < e ∧ e < 1 := by
  have hc2u : c ^ 2 < 1.5876 := by nlinarith
  have hc2l : 1.5873 < c ^ 2 := by nlinarith
  have hfin : 4 * (c - 1) * (13 * c ^ 2 + 14 * c - 38) < 3 * c ^ 2 + 6 * c - 12 := by
    have : 3 * c ^ 2 + 6 * c - 12 - 4 * (c - 1) * (13 * c ^ 2 + 14 * c - 38)
        = -c ^ 2 + 214 * c - 268 := by
      linear_combination (-52 : ℝ) * hc
    linarith
  have hDpos : 0 < 3 * c ^ 2 + 6 * c - 12 := by linarith
  have hs : (2 : ℝ) < c ^ 2 + 2 * c - 2 := by linarith
  have hD : 4 * (c - 1) - (c ^ 2 + c - 2) ^ 2 = 3 * c ^ 2 + 6 * c - 12 := by
    linear_combination (-c - 2) * hc
  have e1 : (3 * c ^ 2 + 6 * c - 12) * y ^ 2
      = 4 * (c - 1) * Qv - (2 * (c - 1) * x + (c ^ 2 + c - 2) * y) ^ 2 := by
    rw [hQm, ← hD]; ring
  have e2 : 4 * (c - 1) * Qv ≤ 4 * (c - 1) * (13 * c ^ 2 + 14 * c - 38) :=
    mul_le_mul_of_nonneg_left hle (by linarith)
  have hy2 : (3 * c ^ 2 + 6 * c - 12) * y ^ 2 < (3 * c ^ 2 + 6 * c - 12) * 1 := by
    have := sq_nonneg (2 * (c - 1) * x + (c ^ 2 + c - 2) * y)
    linarith
  have hy1 : y ^ 2 < 1 := lt_of_mul_lt_mul_left hy2 hDpos.le
  have hyl : -1 < y := by nlinarith
  have hyu : y < 1 := by nlinarith
  have hse : 0 < (c ^ 2 + 2 * c - 2) * e := by linarith
  have hse2 : (c ^ 2 + 2 * c - 2) * e < (c ^ 2 + 2 * c - 2) * 1 := by linarith
  exact ⟨(pos_iff_pos_of_mul_pos hse).mp (by linarith),
    lt_of_mul_lt_mul_left hse2 (by linarith)⟩

theorem key (c : ℝ) (hc : c ^ 3 = 2) (h1 : 1.2599 < c) (h2 : c < 1.26) (m : ℕ) :
    0 < (c ^ 2 + c + 1) * (b (m + 2) : ℝ) - b (m + 3) ∧
      (c ^ 2 + c + 1) * (b (m + 2) : ℝ) - b (m + 3) < 1 := by
  have hc2u : c ^ 2 < 1.5876 := by nlinarith
  have hc2l : 1.5873 < c ^ 2 := by nlinarith
  have hq1 : (0 : ℝ) ≤ 13 * c ^ 2 + 14 * c - 38 := by linarith
  set w : ℕ → ℝ := fun k =>
    (c ^ 2 + 2 * c - 2) * ((c ^ 2 + c + 1) * (b k : ℝ) - b (k + 1)) - 1 with hwdef
  set Q : ℕ → ℝ := fun k =>
    (c - 1) * (w k) ^ 2 + (c ^ 2 + c - 2) * (w k) * (w (k + 1)) + (w (k + 1)) ^ 2 with hQdef
  have hw : ∀ k, w (k + 2) = -(c ^ 2 + c - 2) * w (k + 1) - (c - 1) * w k := by
    intro k
    have hb : b (k + 3) = 3 * b (k + 2) + 3 * b (k + 1) + b k - 1 := rfl
    simp only [hwdef, hb]
    push_cast
    linear_combination
      (((b k : ℝ) + (b (k + 1) : ℝ) * c + 2 * (b (k + 1) : ℝ)) * (c ^ 2 + 2 * c - 2)) * hc
  have hQ : ∀ k, Q (k + 1) = (c - 1) * Q k := by
    intro k
    simp only [hQdef]
    rw [hw k]
    ring
  have hw1 : w 1 = -2 * c ^ 2 - 4 * c + 9 := by
    simp only [hwdef, b]
    push_cast
    linear_combination (c + 3) * hc
  have hw2 : w 2 = -8 * c ^ 2 - 16 * c + 33 := by
    simp only [hwdef, b]
    push_cast
    linear_combination (3 * c + 9) * hc
  have hQ1 : Q 1 = 13 * c ^ 2 + 14 * c - 38 := by
    simp only [hQdef]
    rw [hw1, hw2]
    linear_combination (16 * c ^ 3 + 84 * c ^ 2 + 34 * c - 226) * hc
  have hQ1pos : 0 ≤ Q 1 := by rw [hQ1]; exact hq1
  have hQle : ∀ k, 0 ≤ Q (k + 1) ∧ Q (k + 1) ≤ Q 1 := by
    intro k
    induction k with
    | zero => exact ⟨hQ1pos, le_refl _⟩
    | succ k ih =>
      rw [hQ (k + 1)]
      constructor
      · exact mul_nonneg (by linarith) ih.1
      · nlinarith [ih.1, ih.2]
  obtain ⟨_, hle⟩ := hQle m
  rw [hQ1] at hle
  exact fin c hc h1 h2 (w (m + 1)) (w (m + 2)) _ _ rfl hle rfl

theorem cbrt : ∃ c : ℝ, c = (2 : ℝ) ^ ((1 : ℝ) / 3) ∧ c ^ 3 = 2 ∧ 1.2599 < c ∧ c < 1.26 := by
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  · have h : ((1.2599 : ℝ)) = ((1.2599 : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    rw [h]
    exact Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
  · have h : ((1.26 : ℝ)) = ((1.26 : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    rw [h]
    exact Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)

theorem a_eq_b : ∀ n, a n = b n ∧ a (n + 1) = b (n + 1) := by
  obtain ⟨c, hcdef, hc, h1, h2⟩ := cbrt
  have hdiv : ∀ x : ℝ, x / (c - 1) = (c ^ 2 + c + 1) * x := by
    intro x
    rw [div_eq_iff (by linarith)]
    linear_combination (-x) * hc
  intro n
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have ha : a (n + 2) = ⌊(a (n + 1) : ℝ) / ((2 : ℝ) ^ ((1 : ℝ) / 3) - 1)⌋ := by
      rw [a]
    rw [ha, ← hcdef, hdiv, ih.2, Int.floor_eq_iff]
    rcases n with _ | m
    · simp only [b]
      push_cast
      constructor <;> nlinarith
    · have := key c hc h1 h2 m
      constructor <;> linarith [this.1, this.2]

theorem solution : type_of% @OMA.S_oeis_a301483.main := by
  have hab : a = b := funext fun n => (a_eq_b n).1
  constructor
  · rw [hab]
    have hpoly : ((1 - X) * (1 - 3 * X - 3 * X ^ 2 - X ^ 3) : PowerSeries ℤ)
        = 1 - 4 * X ^ 1 + 2 * X ^ 3 + X ^ 4 := by ring
    rw [hpoly]
    have hr : (X * (1 - X - X ^ 2) : PowerSeries ℤ) = X ^ 1 - X ^ 2 - X ^ 3 := by ring
    rw [hr]
    simp only [sub_mul, add_mul, one_mul, mul_assoc]
    ext n
    simp only [map_add, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_X_pow]
    have h4 : ∀ k (f : PowerSeries ℤ), coeff k ((4 : PowerSeries ℤ) * f) = 4 * coeff k f := by
      intro k f
      have : (4 : PowerSeries ℤ) = C (4 : ℤ) := by simp
      rw [this, PowerSeries.coeff_C_mul]
    have h2 : ∀ k (f : PowerSeries ℤ), coeff k ((2 : PowerSeries ℤ) * f) = 2 * coeff k f := by
      intro k f
      have : (2 : PowerSeries ℤ) = C (2 : ℤ) := by simp
      rw [this, PowerSeries.coeff_C_mul]
    rw [h4, h2]
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
    rcases n with _ | _ | _ | _ | _ | n
    · simp [b]
    · simp [b]
    · simp [b]
    · simp [b]
    · simp [b]
    · have hb5 : b (n + 5) = 3 * b (n + 4) + 3 * b (n + 3) + b (n + 2) - 1 := rfl
      have hb4 : b (n + 4) = 3 * b (n + 3) + 3 * b (n + 2) + b (n + 1) - 1 := rfl
      have e0 : n + 1 + 1 + 1 + 1 + 1 = n + 5 := rfl
      rw [e0]
      have e1 : n + 5 - 1 = n + 4 := by omega
      have e3 : n + 5 - 3 = n + 2 := by omega
      have e4 : n + 5 - 4 = n + 1 := by omega
      simp [e1, e3, e4]
      linarith [hb5, hb4]
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    rw [(a_eq_b _).1, (a_eq_b _).1, (a_eq_b _).1, (a_eq_b _).1]
    have hb5 : b (k + 5) = 3 * b (k + 4) + 3 * b (k + 3) + b (k + 2) - 1 := rfl
    have hb4 : b (k + 4) = 3 * b (k + 3) + 3 * b (k + 2) + b (k + 1) - 1 := rfl
    have e1 : k + 5 - 1 = k + 4 := by omega
    have e3 : k + 5 - 3 = k + 2 := by omega
    have e4 : k + 5 - 4 = k + 1 := by omega
    rw [e1, e3, e4]
    omega

end OMA.P_oeis_a301483

theorem OMA.solution : type_of% @OMA.S_oeis_a301483.main :=
  OMA.P_oeis_a301483.solution
