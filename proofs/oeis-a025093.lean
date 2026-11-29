import OMAStatements.S_oeis_a025093
import Mathlib

namespace OMA.P_oeis_a025093
open PowerSeries OMA.S_oeis_a025093

theorem Lrec (n : ℕ) : L (n + 2) = L (n + 1) + L n := by simp only [L]

theorem sum_eq (c : ℤ) (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, L i * (c - 2 * (i : ℤ)) =
      c * (L (m + 2) - 3) - 2 * ((m : ℤ) * L (m + 2) - L (m + 3) + 4) := by
  induction m with
  | zero => simp [L]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have h3 : L (m + 3) = L (m + 2) + L (m + 1) := Lrec (m + 1)
    have h4 : L (m + 1 + 3) = L (m + 3) + L (m + 2) := Lrec (m + 2)
    have h2 : L (m + 1 + 2) = L (m + 3) := rfl
    rw [h4, h2, h3]
    push_cast
    ring

theorem a_eq (n m : ℕ) (h : (n + 1) / 2 = m) :
    a n = (2 * (n : ℤ) + 3) * (L (m + 2) - 3) - 2 * ((m : ℤ) * L (m + 2) - L (m + 3) + 4) := by
  unfold a
  rw [h, ← sum_eq]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem rec (n : ℕ) :
    a (n + 11) = 2 * a (n + 10) + a (n + 9) - 4 * a (n + 8) + 3 * a (n + 7) - 2 * a (n + 6) -
        a (n + 5) + 4 * a (n + 4) - 3 * a (n + 3) + 2 * a (n + 2) - a (n + 1) := by
  have h2 (q : ℕ) : L (q + 2) = L (q + 1) + L q := Lrec q
  have h3 (q : ℕ) : L (q + 3) = L (q + 2) + L (q + 1) := Lrec (q + 1)
  have h4 (q : ℕ) : L (q + 4) = L (q + 3) + L (q + 2) := Lrec (q + 2)
  have h5 (q : ℕ) : L (q + 5) = L (q + 4) + L (q + 3) := Lrec (q + 3)
  have h6 (q : ℕ) : L (q + 6) = L (q + 5) + L (q + 4) := Lrec (q + 4)
  have h7 (q : ℕ) : L (q + 7) = L (q + 6) + L (q + 5) := Lrec (q + 5)
  have h8 (q : ℕ) : L (q + 8) = L (q + 7) + L (q + 6) := Lrec (q + 6)
  have h9 (q : ℕ) : L (q + 9) = L (q + 8) + L (q + 7) := Lrec (q + 7)
  obtain ⟨q, rfl | rfl⟩ : ∃ q, n = 2 * q ∨ n = 2 * q + 1 := ⟨n / 2, by omega⟩
  · rw [a_eq (2 * q + 11) (q + 6) (by omega), a_eq (2 * q + 10) (q + 5) (by omega),
      a_eq (2 * q + 9) (q + 5) (by omega), a_eq (2 * q + 8) (q + 4) (by omega),
      a_eq (2 * q + 7) (q + 4) (by omega), a_eq (2 * q + 6) (q + 3) (by omega),
      a_eq (2 * q + 5) (q + 3) (by omega), a_eq (2 * q + 4) (q + 2) (by omega),
      a_eq (2 * q + 3) (q + 2) (by omega), a_eq (2 * q + 2) (q + 1) (by omega),
      a_eq (2 * q + 1) (q + 1) (by omega)]
    simp only [Nat.add_assoc, Nat.reduceAdd]
    simp only [h9, h8, h7, h6, h5, h4, h3, h2]
    push_cast
    ring
  · rw [a_eq (2 * q + 1 + 11) (q + 6) (by omega), a_eq (2 * q + 1 + 10) (q + 6) (by omega),
      a_eq (2 * q + 1 + 9) (q + 5) (by omega), a_eq (2 * q + 1 + 8) (q + 5) (by omega),
      a_eq (2 * q + 1 + 7) (q + 4) (by omega), a_eq (2 * q + 1 + 6) (q + 4) (by omega),
      a_eq (2 * q + 1 + 5) (q + 3) (by omega), a_eq (2 * q + 1 + 4) (q + 3) (by omega),
      a_eq (2 * q + 1 + 3) (q + 2) (by omega), a_eq (2 * q + 1 + 2) (q + 2) (by omega),
      a_eq (2 * q + 1 + 1) (q + 1) (by omega)]
    simp only [Nat.add_assoc, Nat.reduceAdd]
    simp only [h9, h8, h7, h6, h5, h4, h3, h2]
    push_cast
    ring

set_option maxHeartbeats 4000000 in
theorem solution : type_of% @OMA.S_oeis_a025093.main := by
  have hrec : ∀ n : ℕ, 10 < n →
      a n = 2 * a (n - 1) + a (n - 2) - 4 * a (n - 3) + 3 * a (n - 4) - 2 * a (n - 5) -
        a (n - 6) + 4 * a (n - 7) - 3 * a (n - 8) + 2 * a (n - 9) - a (n - 10) := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
    simpa using rec k
  refine ⟨hrec, ?_⟩
  have v0 : a 0 = 0 := by decide
  have v1 : a 1 = 3 := by decide
  have v2 : a 2 = 5 := by decide
  have v3 : a 3 = 22 := by decide
  have v4 : a 4 = 30 := by decide
  have v5 : a 5 = 66 := by decide
  have v6 : a 6 = 82 := by decide
  have v7 : a 7 = 161 := by decide
  have v8 : a 8 = 191 := by decide
  have v9 : a 9 = 342 := by decide
  have v10 : a 10 = 394 := by decide
  have hpoly : ((1 - X) ^ 2 * (1 - X ^ 2 - X ^ 4) ^ 2 : PowerSeries ℤ)
      = 1 - C 2 * X ^ 1 - C 1 * X ^ 2 + C 4 * X ^ 3 - C 3 * X ^ 4 + C 2 * X ^ 5 + C 1 * X ^ 6 - C 4 * X ^ 7 + C 3 * X ^ 8 - C 2 * X ^ 9 + C 1 * X ^ 10 := by
    simp only [map_ofNat, map_one]; ring
  have hr : (X * (3 - X + 9 * X ^ 2 - 7 * X ^ 3 - 5 * X ^ 4 - X ^ 5 - 2 * X ^ 6 - 2 * X ^ 7) :
        PowerSeries ℤ)
      = C 3 * X ^ 1 - C 1 * X ^ 2 + C 9 * X ^ 3 - C 7 * X ^ 4 - C 5 * X ^ 5 - C 1 * X ^ 6 - C 2 * X ^ 7 - C 2 * X ^ 8 := by
    simp only [map_ofNat, map_one]; ring
  rw [hpoly, hr]
  simp only [sub_mul, add_mul, one_mul, mul_assoc]
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow]
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
  · simp [v0]
  · simp [v0, v1]
  · simp [v0, v1, v2]
  · simp [v0, v1, v2, v3]
  · simp [v0, v1, v2, v3, v4]
  · simp [v0, v1, v2, v3, v4, v5]
  · simp [v0, v1, v2, v3, v4, v5, v6]
  · simp [v0, v1, v2, v3, v4, v5, v6, v7]
  · simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]
  · simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]
  · simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10]
  · have := rec n
    have e0 : n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = n + 11 := rfl
    rw [e0]
    have e1 : n + 11 - 1 = n + 10 := by omega
    have e2 : n + 11 - 2 = n + 9 := by omega
    have e3 : n + 11 - 3 = n + 8 := by omega
    have e4 : n + 11 - 4 = n + 7 := by omega
    have e5 : n + 11 - 5 = n + 6 := by omega
    have e6 : n + 11 - 6 = n + 5 := by omega
    have e7 : n + 11 - 7 = n + 4 := by omega
    have e8 : n + 11 - 8 = n + 3 := by omega
    have e9 : n + 11 - 9 = n + 2 := by omega
    have e10 : n + 11 - 10 = n + 1 := by omega
    simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
    simp
    linarith

end OMA.P_oeis_a025093

theorem OMA.solution : type_of% @OMA.S_oeis_a025093.main :=
  OMA.P_oeis_a025093.solution
