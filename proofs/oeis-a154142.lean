import OMAStatements.S_oeis_a154142
import Mathlib

namespace OMA.P_oeis_a154142
open PowerSeries OMA.S_oeis_a154142

def P : ℕ → ℕ × ℕ
  | 0 => (0, 3)
  | 1 => (10, 8)
  | n + 2 => (3 * (P n).1 + 4 * (P n).2 + 1, 2 * (P n).1 + 3 * (P n).2 + 1)

def KK (n : ℕ) : ℕ := (P n).1

def MM (n : ℕ) : ℕ := (P n).2

theorem stepK (n : ℕ) : KK (n + 2) = 3 * KK n + 4 * MM n + 1 := by
  unfold KK MM; rw [P]

theorem stepM (n : ℕ) : MM (n + 2) = 2 * KK n + 3 * MM n + 1 := by
  unfold KK MM; rw [P]

theorem inv : ∀ n : ℕ, 2 * MM n ^ 2 = KK n ^ 2 + KK n + 18
  | 0 => by simp [KK, MM, P]
  | 1 => by simp [KK, MM, P]
  | n + 2 => by
    have := inv n
    rw [stepK, stepM]
    nlinarith

theorem mono : ∀ n : ℕ, KK n < KK (n + 1) ∧ MM n ≤ MM (n + 1)
  | 0 => by simp [KK, MM, P]
  | 1 => by simp [KK, MM, P]
  | n + 2 => by
    have := mono n
    have h1 := stepK n
    have h2 := stepM n
    have h3 : KK (n + 3) = 3 * KK (n + 1) + 4 * MM (n + 1) + 1 := stepK (n + 1)
    have h4 : MM (n + 3) = 2 * KK (n + 1) + 3 * MM (n + 1) + 1 := stepM (n + 1)
    constructor
    · show KK (n + 2) < KK (n + 3)
      omega
    · show MM (n + 2) ≤ MM (n + 3)
      omega

theorem KK_strictMono : StrictMono KK :=
  strictMono_nat_of_lt_succ fun n => (mono n).1

theorem small : ∀ k < 13, ∀ m < 10, 2 * m ^ 2 = k ^ 2 + k + 18 →
    ∃ n < 2, KK n = k ∧ MM n = m := by
  decide

/-- Descent: every solution of `2 m² = k² + k + 18` is some `(KK n, MM n)`. -/
theorem surj : ∀ k m : ℕ, 2 * m ^ 2 = k ^ 2 + k + 18 → ∃ n, KK n = k ∧ MM n = m := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro m h
    rcases Nat.lt_or_ge k 13 with hk | hk
    · have hm : m < 10 := by nlinarith
      obtain ⟨n, -, hn⟩ := small k hk m hm h
      exact ⟨n, hn⟩
    · have hA : 4 * m ≤ 3 * k + 1 := by
        by_contra hc
        rw [not_le] at hc
        nlinarith
      have hB : 2 * k + 1 ≤ 3 * m := by
        by_contra hc
        rw [not_le] at hc
        nlinarith
      have hC : 2 * k + 1 < 4 * m := by
        by_contra hc
        rw [not_lt] at hc
        nlinarith
      obtain ⟨k', hk'⟩ : ∃ k', 3 * k + 1 = 4 * m + k' := ⟨3 * k + 1 - 4 * m, by omega⟩
      obtain ⟨m', hm'⟩ : ∃ m', 3 * m = 2 * k + 1 + m' := ⟨3 * m - (2 * k + 1), by omega⟩
      have hk'z : (k' : ℤ) = 3 * k + 1 - 4 * m := by zify at hk'; linarith
      have hm'z : (m' : ℤ) = 3 * m - 2 * k - 1 := by zify at hm'; linarith
      have hz : 2 * (m : ℤ) ^ 2 = (k : ℤ) ^ 2 + k + 18 := by exact_mod_cast h
      have g : 2 * m' ^ 2 = k' ^ 2 + k' + 18 := by
        zify
        rw [hk'z, hm'z]
        linear_combination 9 * hz - 8 * hz
      have hlt : k' < k := by omega
      obtain ⟨n, hn1, hn2⟩ := ih k' hlt m' g
      refine ⟨n + 2, ?_, ?_⟩
      · rw [stepK, hn1, hn2]; zify; linarith
      · rw [stepM, hn1, hn2]; zify; linarith

theorem tri (k : ℕ) : 2 * (k * (k + 1) / 2) = k ^ 2 + k := by
  have h : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
  rw [Nat.mul_div_cancel' h]; ring

theorem pred_iff (k : ℕ) : IsSquare (9 + k * (k + 1) / 2) ↔ k ∈ Set.range KK := by
  have ht := tri k
  constructor
  · rintro ⟨m, hm⟩
    have e : 2 * m ^ 2 = k ^ 2 + k + 18 := by
      have : m ^ 2 = 9 + k * (k + 1) / 2 := by rw [hm]; ring
      omega
    obtain ⟨n, hn, -⟩ := surj k m e
    exact ⟨n, hn⟩
  · rintro ⟨n, rfl⟩
    refine ⟨MM n, ?_⟩
    have := inv n
    have e : MM n * MM n = MM n ^ 2 := by ring
    rw [e]
    omega

theorem set_eq : Set.ofPred (fun k : ℕ => IsSquare (9 + k * (k + 1) / 2)) = Set.range KK := by
  ext k
  exact pred_iff k

theorem nth_eq (j : ℕ) : Nat.nth (fun k => IsSquare (9 + k * (k + 1) / 2)) j = KK j := by
  have hinf : (Set.ofPred (fun k : ℕ => IsSquare (9 + k * (k + 1) / 2))).Infinite := by
    rw [set_eq]
    exact Set.infinite_range_of_injective KK_strictMono.injective
  have h := (StrictMono.range_inj (Nat.nth_strictMono hinf) KK_strictMono).1
    (by rw [Nat.range_nth_of_infinite hinf, set_eq])
  exact congrFun h j

theorem a_succ (n : ℕ) : a (n + 1) = KK n := by
  unfold a
  rw [if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel, nth_eq]

theorem a_zero : a 0 = 0 := by simp [a]

theorem KK_four (n : ℕ) : (KK (n + 4) : ℤ) = 6 * KK (n + 2) - KK n + 2 := by
  have h1 := stepK n
  have h2 := stepM n
  have h3 : KK (n + 4) = 3 * KK (n + 2) + 4 * MM (n + 2) + 1 := stepK (n + 2)
  zify at h1 h2 h3
  linarith

theorem KK_lin (n : ℕ) :
    (KK (n + 5) : ℤ) = KK (n + 4) + 6 * KK (n + 3) - 6 * KK (n + 2) - KK (n + 1) + KK n := by
  have h1 := KK_four n
  have h2 : (KK (n + 5) : ℤ) = 6 * KK (n + 3) - KK (n + 1) + 2 := KK_four (n + 1)
  linarith

theorem solution : type_of% @OMA.S_oeis_a154142.main := by
  constructor
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have e1 : m + 6 - 1 = (m + 4) + 1 := by omega
    have e2 : m + 6 - 2 = (m + 3) + 1 := by omega
    have e3 : m + 6 - 3 = (m + 2) + 1 := by omega
    have e4 : m + 6 - 4 = (m + 1) + 1 := by omega
    have e5 : m + 6 - 5 = m + 1 := by omega
    rw [e1, e2, e3, e4, e5, show m + 6 = (m + 5) + 1 from rfl]
    simp only [a_succ]
    exact KK_lin m
  · have hpoly : ((1 - X) * (X ^ 2 - 2 * X - 1) * (X ^ 2 + 2 * X - 1) : PowerSeries ℤ)
        = C 1 * X ^ 0 - C 1 * X ^ 1 - C 6 * X ^ 2 + C 6 * X ^ 3 + C 1 * X ^ 4 - C 1 * X ^ 5 := by
      simp only [map_ofNat, map_one]; ring
    have hr : ((X ^ 2 * (10 + 3 * X - 10 * X ^ 2 - X ^ 3)) : PowerSeries ℤ)
        = C 10 * X ^ 2 + C 3 * X ^ 3 - C 10 * X ^ 4 - C 1 * X ^ 5 := by
      simp only [map_ofNat, map_one]; ring
    rw [hpoly, hr]
    simp only [sub_mul, add_mul, mul_assoc]
    ext n
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow]
    rcases n with _ | _ | _ | _ | _ | _ | n
    · norm_num [a_zero]
    · norm_num [a_succ, KK, P, a_zero]
    · norm_num [a_succ, KK, P, a_zero]
    · norm_num [a_succ, KK, P, a_zero]
    · norm_num [a_succ, KK, P, a_zero]
    · norm_num [a_succ, KK, P, a_zero]
    · have := KK_lin n
      have e0 : n + 1 + 1 + 1 + 1 + 1 + 1 = (n + 5) + 1 := rfl
      rw [e0]
      have e1 : n + 5 + 1 - 1 = (n + 4) + 1 := by omega
      have e2 : n + 5 + 1 - 2 = (n + 3) + 1 := by omega
      have e3 : n + 5 + 1 - 3 = (n + 2) + 1 := by omega
      have e4 : n + 5 + 1 - 4 = (n + 1) + 1 := by omega
      have e5 : n + 5 + 1 - 5 = n + 1 := by omega
      have e6 : (a (n + 5 + 1) : ℤ) = KK (n + 5) := by rw [a_succ]
      simp only [e1, e2, e3, e4, e5, a_succ]
      simp
      linarith

end OMA.P_oeis_a154142

theorem OMA.solution : type_of% @OMA.S_oeis_a154142.main :=
  OMA.P_oeis_a154142.solution
