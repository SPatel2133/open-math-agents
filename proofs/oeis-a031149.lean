import OMAStatements.S_oeis_a031149
import Mathlib

namespace OMA.P_oeis_a031149
open PowerSeries OMA.S_oeis_a031149

def P : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (2, 0)
  | 3 => (3, 0)
  | 4 => (4, 1)
  | 5 => (7, 2)
  | 6 => (13, 4)
  | 7 => (16, 5)
  | n + 8 => (19 * (P (n + 1)).1 + 60 * (P (n + 1)).2, 6 * (P (n + 1)).1 + 19 * (P (n + 1)).2)

def XX (n : ℕ) : ℕ := (P n).1

def YY (n : ℕ) : ℕ := (P n).2

theorem stepX (n : ℕ) : XX (n + 8) = 19 * XX (n + 1) + 60 * YY (n + 1) := by
  unfold XX YY; rw [P]

theorem stepY (n : ℕ) : YY (n + 8) = 6 * XX (n + 1) + 19 * YY (n + 1) := by
  unfold XX YY; rw [P]

theorem norm_step (n : ℕ) :
    XX (n + 8) ^ 2 + 10 * YY (n + 1) ^ 2 = XX (n + 1) ^ 2 + 10 * YY (n + 8) ^ 2 := by
  rw [stepX, stepY]; ring

theorem inv : ∀ n : ℕ, 10 * YY n ^ 2 ≤ XX n ^ 2 ∧ XX n ^ 2 ≤ 10 * YY n ^ 2 + 9
  | 0 => by simp [XX, YY, P]
  | 1 => by simp [XX, YY, P]
  | 2 => by simp [XX, YY, P]
  | 3 => by simp [XX, YY, P]
  | 4 => by simp [XX, YY, P]
  | 5 => by simp [XX, YY, P]
  | 6 => by simp [XX, YY, P]
  | 7 => by simp [XX, YY, P]
  | n + 8 => by
    have := inv (n + 1)
    have := norm_step n
    omega

theorem div10 (n : ℕ) : XX n ^ 2 / 10 = YY n ^ 2 := by
  have := inv n
  omega

theorem mono : ∀ n : ℕ, XX (n + 1) < XX (n + 2) ∧ YY (n + 1) ≤ YY (n + 2)
  | 0 => by simp [XX, YY, P]
  | 1 => by simp [XX, YY, P]
  | 2 => by simp [XX, YY, P]
  | 3 => by simp [XX, YY, P]
  | 4 => by simp [XX, YY, P]
  | 5 => by simp [XX, YY, P]
  | 6 => by simp [XX, YY, P]
  | n + 7 => by
    have := mono n
    have h1 := stepX n
    have h2 := stepY n
    have h3 : XX (n + 9) = 19 * XX (n + 2) + 60 * YY (n + 2) := stepX (n + 1)
    have h4 : YY (n + 9) = 6 * XX (n + 2) + 19 * YY (n + 2) := stepY (n + 1)
    constructor
    · show XX (n + 8) < XX (n + 9)
      omega
    · show YY (n + 8) ≤ YY (n + 9)
      omega

theorem XX_strictMono : StrictMono XX := by
  apply strictMono_nat_of_lt_succ
  intro n
  rcases n with _ | n
  · simp [XX, P]
  · exact (mono n).1

theorem small : ∀ y < 18, ∀ x < 60, 10 * y ^ 2 ≤ x ^ 2 → x ^ 2 ≤ 10 * y ^ 2 + 9 →
    ∃ k < 16, XX k = x ∧ YY k = y := by
  decide

/-- Descent: every solution of `10 y² ≤ x² ≤ 10 y² + 9` is some `(XX k, YY k)`. -/
theorem surj : ∀ y x : ℕ, 10 * y ^ 2 ≤ x ^ 2 → x ^ 2 ≤ 10 * y ^ 2 + 9 →
    ∃ k, XX k = x ∧ YY k = y := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro x h1 h2
    rcases Nat.lt_or_ge y 18 with hy | hy
    · have hx : x < 60 := by nlinarith
      obtain ⟨k, -, hk⟩ := small y hy x hx h1 h2
      exact ⟨k, hk⟩
    · have hA : 60 * y ≤ 19 * x := by nlinarith
      have hB : 6 * x ≤ 19 * y := by
        by_contra hc
        rw [not_le] at hc
        nlinarith
      have hC : 3 * y < x := by nlinarith
      obtain ⟨x', hx'⟩ : ∃ x', 19 * x = 60 * y + x' := ⟨19 * x - 60 * y, by omega⟩
      obtain ⟨y', hy'⟩ : ∃ y', 19 * y = 6 * x + y' := ⟨19 * y - 6 * x, by omega⟩
      have hx'z : (x' : ℤ) = 19 * x - 60 * y := by zify at hx'; linarith
      have hy'z : (y' : ℤ) = 19 * y - 6 * x := by zify at hy'; linarith
      have hN : (x' : ℤ) ^ 2 - 10 * (y' : ℤ) ^ 2 = (x : ℤ) ^ 2 - 10 * (y : ℤ) ^ 2 := by
        rw [hx'z, hy'z]; ring
      have g1 : 10 * y' ^ 2 ≤ x' ^ 2 := by zify at h1 ⊢; linarith
      have g2 : x' ^ 2 ≤ 10 * y' ^ 2 + 9 := by zify at h2 ⊢; linarith
      have hlt : y' < y := by omega
      obtain ⟨k, hk1, hk2⟩ := ih y' hlt x' g1 g2
      rcases k with _ | k
      · simp [XX, YY, P] at hk1 hk2
        omega
      · refine ⟨k + 8, ?_, ?_⟩
        · rw [stepX, hk1, hk2]; zify; linarith
        · rw [stepY, hk1, hk2]; zify; linarith

theorem pred_iff (x : ℕ) : IsSquare (x ^ 2 / 10) ↔ x ∈ Set.range XX := by
  constructor
  · rintro ⟨y, hy⟩
    have e2 : x ^ 2 / 10 = y ^ 2 := by rw [hy]; ring
    obtain ⟨k, hk, -⟩ := surj y x (by omega) (by omega)
    exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩
    refine ⟨YY k, ?_⟩
    rw [div10]; ring

theorem set_eq : Set.ofPred (fun x : ℕ => IsSquare (x ^ 2 / 10)) = Set.range XX := by
  ext x
  exact pred_iff x

theorem nth_eq (k : ℕ) : Nat.nth (fun x => IsSquare (x ^ 2 / 10)) k = XX k := by
  have hinf : (Set.ofPred (fun x : ℕ => IsSquare (x ^ 2 / 10))).Infinite := by
    rw [set_eq]
    exact Set.infinite_range_of_injective XX_strictMono.injective
  have h := (StrictMono.range_inj (Nat.nth_strictMono hinf) XX_strictMono).1
    (by rw [Nat.range_nth_of_infinite hinf, set_eq])
  exact congrFun h k

theorem a_succ (n : ℕ) : a (n + 1) = XX n := by
  unfold a
  rw [if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel, nth_eq]

theorem a_zero : a 0 = 0 := by simp [a]

theorem XX_lin (n : ℕ) : (XX (n + 15) : ℤ) = 38 * XX (n + 8) - XX (n + 1) := by
  have h1 := stepX n
  have h2 := stepY n
  have h3 : XX (n + 15) = 19 * XX (n + 8) + 60 * YY (n + 8) := stepX (n + 7)
  zify at h1 h2 h3
  linarith

theorem solution : type_of% @OMA.S_oeis_a031149.main := by
  constructor
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 16 := ⟨n - 16, by omega⟩
    have e1 : m + 16 - 7 = (m + 8) + 1 := by omega
    have e2 : m + 16 - 14 = (m + 1) + 1 := by omega
    rw [e1, e2, show m + 16 = (m + 15) + 1 from rfl, a_succ, a_succ, a_succ]
    exact XX_lin m
  · have hpoly : ((1 - 38 * X ^ 7 + X ^ 14) : PowerSeries ℤ)
        = C 1 * X ^ 0 - C 38 * X ^ 7 + C 1 * X ^ 14 := by
      simp only [map_ofNat, map_one]; ring
    have hr : ((X ^ 2 * (1 + 2 * X + 3 * X ^ 2 + 4 * X ^ 3 + 7 * X ^ 4 + 13 * X ^ 5 + 16 * X ^ 6
        - 19 * X ^ 7 - 38 * X ^ 8 - 57 * X ^ 9 - 16 * X ^ 10 - 13 * X ^ 11 - 7 * X ^ 12
        - 4 * X ^ 13)) : PowerSeries ℤ)
        = C 1 * X ^ 2 + C 2 * X ^ 3 + C 3 * X ^ 4 + C 4 * X ^ 5 + C 7 * X ^ 6 + C 13 * X ^ 7
          + C 16 * X ^ 8 - C 19 * X ^ 9 - C 38 * X ^ 10 - C 57 * X ^ 11 - C 16 * X ^ 12
          - C 13 * X ^ 13 - C 7 * X ^ 14 - C 4 * X ^ 15 := by
      simp only [map_ofNat, map_one]; ring
    rw [hpoly, hr]
    simp only [sub_mul, add_mul, mul_assoc]
    ext n
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow]
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
    · norm_num [a_zero]
    · norm_num [a_succ, XX, P]
    · norm_num [a_succ, XX, P]
    · norm_num [a_succ, XX, P]
    · norm_num [a_succ, XX, P]
    · norm_num [a_succ, XX, P]
    · norm_num [a_succ, XX, P]
    · norm_num [a_succ, XX, P, a_zero]
    · norm_num [a_succ, XX, P]
    · norm_num [a_succ, XX, P]
    · norm_num [a_succ, XX, P]
    · norm_num [a_succ, XX, P]
    · norm_num [a_succ, XX, P]
    · norm_num [a_succ, XX, P]
    · norm_num [a_succ, XX, P, a_zero]
    · norm_num [a_succ, XX, P]
    · have := XX_lin n
      have e0 : n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
          = (n + 15) + 1 := rfl
      rw [e0]
      have e1 : n + 15 + 1 - 7 = (n + 8) + 1 := by omega
      have e2 : n + 15 + 1 - 14 = (n + 1) + 1 := by omega
      have e3 : (a (n + 15 + 1) : ℤ) = XX (n + 15) := by rw [a_succ]
      simp only [e1, e2, a_succ]
      simp
      linarith

end OMA.P_oeis_a031149

theorem OMA.solution : type_of% @OMA.S_oeis_a031149.main :=
  OMA.P_oeis_a031149.solution
