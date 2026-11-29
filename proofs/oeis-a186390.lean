import OMAStatements.S_oeis_a186390
import Mathlib

namespace OMA.P_oeis_a186390
open PowerSeries OMA.S_oeis_a186390

theorem card_eq (T : ℕ) : ((Finset.Icc 1 T).filter fun i => 6 * i < T).card = (T - 1) / 6 := by
  have : ((Finset.Icc 1 T).filter fun i => 6 * i < T) = Finset.Icc 1 ((T - 1) / 6) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      omega
  rw [this]; simp

theorem a_eq (n : ℕ) : a (n + 1) = (n + 1 : ℤ) + (((n : ℤ) + 1) * ((n : ℤ) + 1) + ((n : ℤ) + 1) - 2) / 12 := by
  unfold a f g
  rw [card_eq]
  have h2 : (n + 1) * (n + 1 + 1) = 2 * ((n + 1) * (n + 1 + 1) / 2) := by
    have : 2 ∣ (n + 1) * (n + 1 + 1) := (Nat.even_mul_succ_self (n + 1)).two_dvd
    omega
  set T := (n + 1) * (n + 1 + 1) / 2 with hT
  have hTpos : 1 ≤ T := by nlinarith
  have e : (((n : ℤ) + 1) * ((n : ℤ) + 1) + ((n : ℤ) + 1) - 2) = 2 * ((T : ℤ) - 1) := by
    have : ((n : ℤ) + 1) * ((n : ℤ) + 1 + 1) = 2 * (T : ℤ) := by exact_mod_cast h2
    linarith
  rw [e]
  have : (2 * ((T : ℤ) - 1)) / 12 = (((T - 1) / 6 : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hTpos]
    omega
  rw [this]; push_cast; ring

theorem hb (q r : ℤ) : ((12 * q + r) * (12 * q + r) + (12 * q + r) - 2) / 12
    = 12 * q * q + 2 * q * r + q + (r * r + r - 2) / 12 := by
  rw [show (12 * q + r) * (12 * q + r) + (12 * q + r) - 2
      = (r * r + r - 2) + 12 * (12 * q * q + 2 * q * r + q) by ring,
    Int.add_mul_ediv_left _ _ (by norm_num)]
  ring

theorem rec (n : ℕ) : a (n + 8) = 2 * a (n + 7) - 2 * a (n + 6) + 3 * a (n + 5) - 3 * a (n + 4)
    + 2 * a (n + 3) - 2 * a (n + 2) + a (n + 1) := by
  rw [a_eq, a_eq, a_eq, a_eq, a_eq, a_eq, a_eq, a_eq]
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℕ, r < 12 ∧ n = 12 * q + r :=
    ⟨n / 12, n % 12, Nat.mod_lt _ (by norm_num), by omega⟩
  push_cast
  have key : ∀ k : ℤ, ((12 * (q : ℤ) + r + k) * (12 * (q : ℤ) + r + k) + (12 * (q : ℤ) + r + k) - 2) / 12
      = 12 * q * q + 2 * q * (r + k) + q + ((r + k) * (r + k) + (r + k) - 2) / 12 := by
    intro k
    rw [show 12 * (q : ℤ) + r + k = 12 * q + (r + k) by ring]
    exact hb _ _
  have e : ∀ k : ℤ, (12 * (q : ℤ) + r + k + 1) = 12 * (q : ℤ) + r + (k + 1) := by intro k; ring
  rw [e 7, e 6, e 5, e 4, e 3, e 2, e 1, show (12 * (q : ℤ) + r + 1) = 12 * (q : ℤ) + r + 1 from rfl]
  simp only [key]
  interval_cases r <;> norm_num <;> ring

theorem solution : type_of% @OMA.S_oeis_a186390.main := by
  have hrec : ∀ n : ℕ, 7 < n →
      a n = 2 * a (n - 1) - 2 * a (n - 2) + 3 * a (n - 3) - 3 * a (n - 4) + 2 * a (n - 5) -
        2 * a (n - 6) + a (n - 7) := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
    have := rec k
    simpa using this
  refine ⟨hrec, ?_⟩
  have hpoly : ((X - 1) ^ 3 * (X ^ 2 + 1) * (X ^ 2 + X + 1) : PowerSeries ℤ)
      = X ^ 7 - C 2 * X ^ 6 + C 2 * X ^ 5 - C 3 * X ^ 4 + C 3 * X ^ 3 - C 2 * X ^ 2
        + C 2 * X ^ 1 - 1 := by
    simp only [map_ofNat]; ring
  have hr : (X * (X ^ 6 - X ^ 2 - 1) : PowerSeries ℤ) = X ^ 7 - X ^ 3 - X ^ 1 := by ring
  rw [hpoly, hr]
  simp only [sub_mul, add_mul, one_mul, mul_assoc]
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow]
  have a0 : a 0 = 0 := by decide
  have a1 : a 1 = 1 := by decide
  have a2 : a 2 = 2 := by decide
  have a3 : a 3 = 3 := by decide
  have a4 : a 4 = 5 := by decide
  have a5 : a 5 = 7 := by decide
  have a6 : a 6 = 9 := by decide
  have a7 : a 7 = 11 := by decide
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n
  · simp [a0]
  · simp [a0, a1]
  · simp [a0, a1, a2]
  · simp [a0, a1, a2, a3]
  · simp [a0, a1, a2, a3, a4]
  · simp [a0, a1, a2, a3, a4, a5]
  · simp [a0, a1, a2, a3, a4, a5, a6]
  · simp [a0, a1, a2, a3, a4, a5, a6, a7]
  · have := rec n
    have e0 : n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = n + 8 := rfl
    rw [e0]
    have e1 : n + 8 - 1 = n + 7 := by omega
    have e2 : n + 8 - 2 = n + 6 := by omega
    have e3 : n + 8 - 3 = n + 5 := by omega
    have e4 : n + 8 - 4 = n + 4 := by omega
    have e5 : n + 8 - 5 = n + 3 := by omega
    have e6 : n + 8 - 6 = n + 2 := by omega
    have e7 : n + 8 - 7 = n + 1 := by omega
    simp [e1, e2, e3, e4, e5, e6, e7]
    linarith

end OMA.P_oeis_a186390

theorem OMA.solution : type_of% @OMA.S_oeis_a186390.main :=
  OMA.P_oeis_a186390.solution
