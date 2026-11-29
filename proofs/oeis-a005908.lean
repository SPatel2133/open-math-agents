import OMAStatements.S_oeis_a005908
import Mathlib

namespace OMA.P_oeis_a005908
open PowerSeries OMA.S_oeis_a005908


theorem phi_bounds : (8 / 5 : ℝ) < Real.goldenRatio ∧ Real.goldenRatio < 17 / 10 := by
  have h1 := Real.goldenRatio_sq
  have h2 := Real.one_lt_goldenRatio
  have h3 := Real.goldenRatio_lt_two
  constructor <;> nlinarith

theorem core (p : ℝ) (hsq : p ^ 2 = p + 1) (hl : (8 / 5 : ℝ) < p) (hu : p < 17 / 10) (x y : ℤ)
    (hS : 0 < (p * x - ⌊p * (x : ℝ)⌋) + (p * y - ⌊p * (y : ℝ)⌋))
    (hS' : (p * x - ⌊p * (x : ℝ)⌋) + (p * y - ⌊p * (y : ℝ)⌋) ≤ p) :
    ⌊p * ((⌊p * (x : ℝ)⌋ + ⌊p * (y : ℝ)⌋ : ℤ) : ℝ)⌋ = ⌊p * (x : ℝ)⌋ + ⌊p * (y : ℝ)⌋ + x + y - 1 ∧
    0 < (p * ((⌊p * (x : ℝ)⌋ + ⌊p * (y : ℝ)⌋ : ℤ) : ℝ)
        - ⌊p * ((⌊p * (x : ℝ)⌋ + ⌊p * (y : ℝ)⌋ : ℤ) : ℝ)⌋) + (p * x - ⌊p * (x : ℝ)⌋) ∧
    (p * ((⌊p * (x : ℝ)⌋ + ⌊p * (y : ℝ)⌋ : ℤ) : ℝ)
        - ⌊p * ((⌊p * (x : ℝ)⌋ + ⌊p * (y : ℝ)⌋ : ℤ) : ℝ)⌋) + (p * x - ⌊p * (x : ℝ)⌋) ≤ p := by
  set fx := ⌊p * (x : ℝ)⌋ with hfx
  set fy := ⌊p * (y : ℝ)⌋ with hfy
  have hx0 : 0 ≤ p * x - fx := sub_nonneg.mpr (Int.floor_le _)
  have hx1 : p * x - fx < 1 := by have := Int.lt_floor_add_one (p * (x : ℝ)); linarith
  have hy0 : 0 ≤ p * y - fy := sub_nonneg.mpr (Int.floor_le _)
  have hy1 : p * y - fy < 1 := by have := Int.lt_floor_add_one (p * (y : ℝ)); linarith
  set tx : ℝ := p * x - fx with htx
  set ty : ℝ := p * y - fy with hty
  have hz : p * ((fx + fy : ℤ) : ℝ) = (fx : ℝ) + fy + x + y - (p - 1) * (tx + ty) := by
    push_cast
    rw [htx, hty]
    linear_combination ((x : ℝ) + y) * hsq
  have hle : (p - 1) * (tx + ty) ≤ 1 := by nlinarith
  have hpos : 0 < (p - 1) * (tx + ty) := mul_pos (by linarith) hS
  have hfl : ⌊p * ((fx + fy : ℤ) : ℝ)⌋ = fx + fy + x + y - 1 := by
    have hz' : p * ((fx : ℝ) + fy) = (fx : ℝ) + fy + x + y - (p - 1) * (tx + ty) := by
      have := hz
      push_cast at this
      exact this
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  refine ⟨hfl, ?_, ?_⟩
  · rw [hfl, hz]
    push_cast
    rcases hx0.lt_or_eq with h | h
    · linarith
    · have : (p - 1) * (tx + ty) < 1 := by rw [← h]; nlinarith
      linarith
  · rw [hfl, hz]
    push_cast
    nlinarith

theorem inv (n : ℕ) :
    0 < (Real.goldenRatio * (a (n + 1) : ℝ) - ⌊Real.goldenRatio * (a (n + 1) : ℝ)⌋) + (Real.goldenRatio * (a n : ℝ) - ⌊Real.goldenRatio * (a n : ℝ)⌋) ∧
    (Real.goldenRatio * (a (n + 1) : ℝ) - ⌊Real.goldenRatio * (a (n + 1) : ℝ)⌋) + (Real.goldenRatio * (a n : ℝ) - ⌊Real.goldenRatio * (a n : ℝ)⌋) ≤ Real.goldenRatio := by
  obtain ⟨hl, hu⟩ := phi_bounds
  induction n with
  | zero =>
    have h1 : ⌊Real.goldenRatio * ((a 1 : ℤ) : ℝ)⌋ = 1 := by
      rw [Int.floor_eq_iff]; simp only [a]; push_cast; constructor <;> linarith
    rw [h1]
    simp only [a]; push_cast
    simp only [mul_zero, Int.floor_zero]; push_cast
    constructor <;> linarith
  | succ n ih =>
    have := core Real.goldenRatio Real.goldenRatio_sq phi_bounds.1 phi_bounds.2 (a (n + 1)) (a n) ih.1 ih.2
    have e : a (n + 1 + 1) = ⌊Real.goldenRatio * (a (n + 1) : ℝ)⌋ + ⌊Real.goldenRatio * (a n : ℝ)⌋ := by
      simp only [a]
    rw [e]
    exact ⟨this.2.1, this.2.2⟩

theorem frec (n : ℕ) : ⌊Real.goldenRatio * (a (n + 2) : ℝ)⌋ =
    ⌊Real.goldenRatio * (a (n + 1) : ℝ)⌋ + ⌊Real.goldenRatio * (a n : ℝ)⌋ + a (n + 1) + a n - 1 := by
  have := (core Real.goldenRatio Real.goldenRatio_sq phi_bounds.1 phi_bounds.2 (a (n + 1)) (a n) (inv n).1 (inv n).2).1
  have e : a (n + 2) = ⌊Real.goldenRatio * (a (n + 1) : ℝ)⌋ + ⌊Real.goldenRatio * (a n : ℝ)⌋ := by
    simp only [a]
  rw [e]
  exact this

theorem arec (n : ℕ) : a (n + 2) = ⌊Real.goldenRatio * (a (n + 1) : ℝ)⌋ + ⌊Real.goldenRatio * (a n : ℝ)⌋ := by
  simp only [a]

theorem rec (n : ℕ) : a (n + 5) = 2 * a (n + 4) + a (n + 3) - a (n + 1) - a n := by
  have f0 := frec n
  have f1 := frec (n + 1)
  have f2 := frec (n + 2)
  have a0 := arec n
  have a1 := arec (n + 1)
  have a2 := arec (n + 2)
  have a3 := arec (n + 3)
  linarith

theorem solution : type_of% @OMA.S_oeis_a005908.main := by
  obtain ⟨hl, hu⟩ := phi_bounds
  have hrec : ∀ n : ℕ, 4 < n → a n = 2 * a (n - 1) + a (n - 2) - a (n - 4) - a (n - 5) := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    simpa using rec k
  refine ⟨hrec, ?_⟩
  have v0 : a 0 = 0 := by simp only [a]
  have v1 : a 1 = 1 := by simp only [a]
  have fl1 : ⌊Real.goldenRatio * ((1 : ℤ) : ℝ)⌋ = 1 := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  have fl2 : ⌊Real.goldenRatio * ((2 : ℤ) : ℝ)⌋ = 3 := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  have v2 : a 2 = 1 := by rw [arec 0, v1, v0, fl1]; simp
  have v3 : a 3 = 2 := by rw [arec 1, v2, v1, fl1]; rfl
  have v4 : a 4 = 4 := by rw [arec 2, v3, v2, fl1, fl2]; rfl
  have hpoly : ((X ^ 5 + X ^ 4 - X ^ 2 - 2 * X + 1) : PowerSeries ℤ)
      = X ^ 5 + X ^ 4 - X ^ 2 - C 2 * X ^ 1 + 1 := by
    simp only [map_ofNat]; ring
  have hr : (X * (-X ^ 3 - X ^ 2 - X + 1) : PowerSeries ℤ) = X ^ 1 - X ^ 2 - X ^ 3 - X ^ 4 := by ring
  rw [hpoly, hr]
  simp only [sub_mul, add_mul, one_mul, mul_assoc]
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow]
  rcases n with _ | _ | _ | _ | _ | n
  · simp [v0]
  · simp [v0, v1]
  · simp [v0, v1, v2]
  · simp [v0, v1, v2, v3]
  · simp [v0, v1, v2, v3, v4]
  · have := rec n
    have e0 : n + 1 + 1 + 1 + 1 + 1 = n + 5 := rfl
    rw [e0]
    have e1 : n + 5 - 1 = n + 4 := by omega
    have e2 : n + 5 - 2 = n + 3 := by omega
    have e4 : n + 5 - 4 = n + 1 := by omega
    simp [e1, e2, e4]
    linarith

end OMA.P_oeis_a005908

theorem OMA.solution : type_of% @OMA.S_oeis_a005908.main :=
  OMA.P_oeis_a005908.solution
