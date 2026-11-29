import OMAStatements.S_oeis_a106521
import Mathlib

namespace OMA.P_oeis_a106521
open PowerSeries OMA.S_oeis_a106521

def P : ℕ → ℕ × ℕ
  | 0 => (18, 7)
  | 1 => (38, 13)
  | n + 2 => (10 * (P n).1 + 33 * (P n).2 + 45, 3 * (P n).1 + 10 * (P n).2 + 15)

def KK (n : ℕ) : ℕ := (P n).1

def TT (n : ℕ) : ℕ := (P n).2

theorem stepK (n : ℕ) : KK (n + 2) = 10 * KK n + 33 * TT n + 45 := by
  unfold KK TT; rw [P]

theorem stepT (n : ℕ) : TT (n + 2) = 3 * KK n + 10 * TT n + 15 := by
  unfold KK TT; rw [P]

theorem inv : ∀ n : ℕ, 11 * TT n ^ 2 = (KK n + 5) ^ 2 + 10
  | 0 => by simp [KK, TT, P]
  | 1 => by simp [KK, TT, P]
  | n + 2 => by
    have := inv n
    rw [stepK, stepT]
    nlinarith

theorem mono : ∀ n : ℕ, KK n < KK (n + 1) ∧ TT n ≤ TT (n + 1)
  | 0 => by simp [KK, TT, P]
  | 1 => by simp [KK, TT, P]
  | n + 2 => by
    have := mono n
    have h1 := stepK n
    have h2 := stepT n
    have h3 : KK (n + 3) = 10 * KK (n + 1) + 33 * TT (n + 1) + 45 := stepK (n + 1)
    have h4 : TT (n + 3) = 3 * KK (n + 1) + 10 * TT (n + 1) + 15 := stepT (n + 1)
    constructor
    · show KK (n + 2) < KK (n + 3)
      omega
    · show TT (n + 2) ≤ TT (n + 3)
      omega

theorem KK_strictMono : StrictMono KK :=
  strictMono_nat_of_lt_succ fun n => (mono n).1

theorem small : ∀ m < 104, ∀ t < 34, 11 * t ^ 2 = (m + 5) ^ 2 + 10 →
    ∃ n < 2, KK n = m ∧ TT n = t := by
  decide

/-- Descent: every solution of `11 t² = (m + 5)² + 10` is some `(KK n, TT n)`. -/
theorem surj : ∀ m t : ℕ, 11 * t ^ 2 = (m + 5) ^ 2 + 10 → ∃ n, KK n = m ∧ TT n = t := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t h
    rcases Nat.lt_or_ge m 104 with hm | hm
    · have ht : t < 34 := by nlinarith
      obtain ⟨n, -, hn⟩ := small m hm t ht h
      exact ⟨n, hn⟩
    · have hA : 33 * t ≤ 10 * m + 45 := by
        by_contra hc
        rw [not_le] at hc
        nlinarith
      have hB : 3 * m + 15 ≤ 10 * t := by
        by_contra hc
        rw [not_le] at hc
        nlinarith
      have hC : 9 * m + 45 < 33 * t := by
        by_contra hc
        rw [not_lt] at hc
        nlinarith
      obtain ⟨m', hm'⟩ : ∃ m', 10 * m + 45 = 33 * t + m' := ⟨10 * m + 45 - 33 * t, by omega⟩
      obtain ⟨t', ht'⟩ : ∃ t', 10 * t = 3 * m + 15 + t' := ⟨10 * t - (3 * m + 15), by omega⟩
      have hm'z : (m' : ℤ) = 10 * m + 45 - 33 * t := by zify at hm'; linarith
      have ht'z : (t' : ℤ) = 10 * t - 3 * m - 15 := by zify at ht'; linarith
      have hz : 11 * (t : ℤ) ^ 2 = ((m : ℤ) + 5) ^ 2 + 10 := by exact_mod_cast h
      have g : 11 * t' ^ 2 = (m' + 5) ^ 2 + 10 := by
        zify
        rw [hm'z, ht'z]
        linear_combination hz
      have hlt : m' < m := by omega
      obtain ⟨n, hn1, hn2⟩ := ih m' hlt t' g
      refine ⟨n + 2, ?_, ?_⟩
      · rw [stepK, hn1, hn2]; zify; linarith
      · rw [stepT, hn1, hn2]; zify; linarith

theorem sum_eq (m : ℕ) : ∑ k ∈ Finset.range 11, (m + k) ^ 2 = 11 * ((m + 5) ^ 2 + 10) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

theorem pred_iff (m : ℕ) :
    IsSquare (∑ k ∈ Finset.range 11, (m + k) ^ 2) ↔ m ∈ Set.range KK := by
  rw [sum_eq]
  constructor
  · rintro ⟨s, hs⟩
    have hd : 11 ∣ s * s := ⟨_, hs.symm⟩
    have hd' : 11 ∣ s := by
      rcases (Nat.Prime.dvd_mul (by norm_num)).1 hd with h | h <;> exact h
    obtain ⟨t, rfl⟩ := hd'
    have e : 11 * t ^ 2 = (m + 5) ^ 2 + 10 := by nlinarith
    obtain ⟨n, hn, -⟩ := surj m t e
    exact ⟨n, hn⟩
  · rintro ⟨n, rfl⟩
    refine ⟨11 * TT n, ?_⟩
    have := inv n
    nlinarith

theorem set_eq :
    Set.ofPred (fun m : ℕ => IsSquare (∑ k ∈ Finset.range 11, (m + k) ^ 2)) = Set.range KK := by
  ext m
  exact pred_iff m

theorem nth_eq (j : ℕ) :
    Nat.nth (fun m => IsSquare (∑ k ∈ Finset.range 11, (m + k) ^ 2)) j = KK j := by
  have hinf :
      (Set.ofPred (fun m : ℕ => IsSquare (∑ k ∈ Finset.range 11, (m + k) ^ 2))).Infinite := by
    rw [set_eq]
    exact Set.infinite_range_of_injective KK_strictMono.injective
  have h := (StrictMono.range_inj (Nat.nth_strictMono hinf) KK_strictMono).1
    (by rw [Nat.range_nth_of_infinite hinf, set_eq])
  exact congrFun h j

theorem a_succ (n : ℕ) : a (n + 1) = KK n := by
  unfold a
  rw [if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel, nth_eq]

theorem a_zero : a 0 = 0 := by simp [a]

theorem KK_four (n : ℕ) : (KK (n + 4) : ℤ) = 20 * KK (n + 2) - KK n + 90 := by
  have h1 := stepK n
  have h2 := stepT n
  have h3 : KK (n + 4) = 10 * KK (n + 2) + 33 * TT (n + 2) + 45 := stepK (n + 2)
  zify at h1 h2 h3
  linarith

theorem KK_lin (n : ℕ) :
    (KK (n + 5) : ℤ) = KK (n + 4) + 20 * KK (n + 3) - 20 * KK (n + 2) - KK (n + 1) + KK n := by
  have h1 := KK_four n
  have h2 : (KK (n + 5) : ℤ) = 20 * KK (n + 3) - KK (n + 1) + 90 := KK_four (n + 1)
  linarith

theorem solution : type_of% @OMA.S_oeis_a106521.main := by
  have hpoly : ((1 - X) * (1 - 20 * X ^ 2 + X ^ 4) : PowerSeries ℤ)
      = C 1 * X ^ 0 - C 1 * X ^ 1 - C 20 * X ^ 2 + C 20 * X ^ 3 + C 1 * X ^ 4 - C 1 * X ^ 5 := by
    simp only [map_ofNat, map_one]; ring
  have hr : ((2 * X * (9 + 10 * X + 29 * X ^ 2 - X ^ 3 - 2 * X ^ 4)) : PowerSeries ℤ)
      = C 18 * X ^ 1 + C 20 * X ^ 2 + C 58 * X ^ 3 - C 2 * X ^ 4 - C 4 * X ^ 5 := by
    simp only [map_ofNat]; ring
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

end OMA.P_oeis_a106521

theorem OMA.solution : type_of% @OMA.S_oeis_a106521.main :=
  OMA.P_oeis_a106521.solution
