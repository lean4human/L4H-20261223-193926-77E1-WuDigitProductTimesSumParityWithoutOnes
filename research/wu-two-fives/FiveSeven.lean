import Target
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic

namespace WuFiveSeven

private theorem five_pow_count_dvd_prod (digits : List ℕ) :
    5 ^ digits.count 5 ∣ digits.prod := by
  induction digits with
  | nil => simp
  | cons digit tail ih =>
    by_cases h : digit = 5
    · subst digit
      simp only [List.count_cons_self, List.prod_cons, pow_succ']
      exact Nat.mul_dvd_mul_left _ ih
    · simp only [List.count_cons_of_ne h, List.prod_cons]
      exact ih.trans (dvd_mul_left _ _)

private theorem last_three_options (a b c : ℕ)
    (ha : a = 5 ∨ a = 7) (hb : b = 5 ∨ b = 7) (hc : c = 5 ∨ c = 7) :
    ¬ 125 ∣ a + 10 * b + 100 * c := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> decide

private theorem no_125_of_only_five_seven (digits : List ℕ)
    (hl : 3 ≤ digits.length)
    (hd : ∀ d ∈ digits, d = 5 ∨ d = 7) :
    ¬ 125 ∣ Nat.ofDigits 10 digits := by
  rcases digits with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩
  all_goals try simp at hl
  have ha := hd a (by simp)
  have hb := hd b (by simp)
  have hc := hd c (by simp)
  have hdiv : 125 ∣ 1000 * Nat.ofDigits 10 tail := by
    exact dvd_mul_of_dvd_left (by decide : 125 ∣ 1000) _
  simp only [Nat.ofDigits_cons]
  have eq : a + 10 * (b + 10 * (c + 10 * Nat.ofDigits 10 tail)) =
      (a + 10 * b + 100 * c) + 1000 * Nat.ofDigits 10 tail := by ring
  rw [eq]
  exact fun h => last_three_options a b c ha hb hc ((Nat.dvd_add_iff_left hdiv).mpr h)

theorem count_five_le_two (n : ℕ)
    (hd : ∀ d ∈ Nat.digits 10 n, d = 5 ∨ d = 7)
    (hdiv : (Nat.digits 10 n).prod * (Nat.digits 10 n).sum ∣ n) :
    (Nat.digits 10 n).count 5 ≤ 2 := by
  by_contra! h
  let digits := Nat.digits 10 n
  have hl : 3 ≤ digits.length := le_trans h (List.count_le_length ..)
  have hp : 5 ^ 3 ∣ n := calc
    5 ^ 3 ∣ 5 ^ digits.count 5 := pow_dvd_pow 5 h
    _ ∣ digits.prod := five_pow_count_dvd_prod digits
    _ ∣ digits.prod * digits.sum := dvd_mul_right ..
    _ ∣ n := hdiv
  rw [← Nat.ofDigits_digits 10 n] at hp
  exact no_125_of_only_five_seven digits hl hd hp

private theorem replicate_sevens_eq (k : ℕ) :
    9 * Nat.ofDigits 10 (List.replicate k 7) + 7 = 7 * 10 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    omega

theorem excludes_a_single_five (n k : ℕ)
    (hd : Nat.digits 10 n = 5 :: List.replicate k 7)
    (hdiv : (Nat.digits 10 n).prod * (Nat.digits 10 n).sum ∣ n) :
    False := by
  cases k with
  | zero =>
    have hn : n = 5 := by simpa [hd, Nat.ofDigits_cons] using (Nat.ofDigits_digits 10 n).symm
    subst n
    rw [hd] at hdiv
    revert hdiv
    decide
  | succ k =>
    have h7 : 7 ∣ n := by
      have hmem : 7 ∈ Nat.digits 10 n := by simp [hd]
      exact ((List.dvd_prod hmem).trans (dvd_mul_right _ _)).trans hdiv
    have hn : n = 5 + 10 * Nat.ofDigits 10 (List.replicate (k+1) 7) := by
      simpa only [hd, Nat.ofDigits_cons] using (Nat.ofDigits_digits 10 n).symm
    have hrep := replicate_sevens_eq (k+1)
    have hlin : 9 * n + 25 = 70 * 10 ^ (k+1) := by omega
    have hright : 7 ∣ 70 * 10 ^ (k+1) := dvd_mul_of_dvd_left (by decide) _
    rw [← hlin] at hright
    have left : 7 ∣ 9 * n := dvd_mul_of_dvd_right h7 _
    have bad : 7 ∣ 25 := (Nat.dvd_add_iff_right left).mpr hright
    exact (by decide : ¬ 7 ∣ 25) bad

theorem no_exactly_one_five (n : ℕ)
    (hd : ∀ d ∈ Nat.digits 10 n, d = 5 ∨ d = 7)
    (hdiv : (Nat.digits 10 n).prod * (Nat.digits 10 n).sum ∣ n) :
    (Nat.digits 10 n).count 5 ≠ 1 := by
  intro hone
  have h5 : 5 ^ 1 ∣ n := by
    rw [← hone]
    exact ((five_pow_count_dvd_prod _).trans (dvd_mul_right _ _)).trans hdiv
  have hn : 0 < n := by
    by_contra! hn
    have eq : n = 0 := by omega
    simp [eq] at hone
  have hsplit := Nat.digits_def' (by decide : 1 < 10) hn
  have hhead := hd (n % 10) (by rw [hsplit]; simp)
  have hfive : n % 10 = 5 := by
    have hmod : n % 5 = 0 := Nat.dvd_iff_mod_eq_zero.mp (by simpa using h5)
    omega
  have htail : (Nat.digits 10 (n / 10)).count 5 = 0 := by
    simpa [hsplit, hfive] using hone
  have only_seven : ∀ d ∈ Nat.digits 10 (n / 10), d = 7 := by
    intro d hm
    rcases hd d (by rw [hsplit]; exact List.mem_cons_of_mem _ hm) with he | he
    · subst d
      exact (List.count_eq_zero.mp htail hm).elim
    · exact he
  have whole : Nat.digits 10 (n / 10) =
      List.replicate (Nat.digits 10 (n / 10)).length 7 :=
    List.eq_replicate_iff.mpr ⟨rfl, only_seven⟩
  exact excludes_a_single_five n _ (by rw [hsplit, hfive, ← whole]) hdiv

theorem excludes_all_sevens (n : ℕ) (hn : 0 < n) (odd_n : n % 2 = 1)
    (hd : ∀ d ∈ Nat.digits 10 n, d = 7)
    (hdiv : (Nat.digits 10 n).prod * (Nat.digits 10 n).sum ∣ n) :
    False := by
  let k := (Nat.digits 10 n).length
  have whole : Nat.digits 10 n = List.replicate k 7 :=
    List.eq_replicate_iff.mpr ⟨rfl, hd⟩
  have num : Nat.ofDigits 10 (List.replicate k 7) = n := by
    rw [← whole, Nat.ofDigits_digits]
  have hpower := replicate_sevens_eq k
  rw [num] at hpower
  have hk : 2 ≤ k := by
    by_contra! h
    have small : k = 0 ∨ k = 1 := by omega
    rcases small with hz | hu
    · rw [hz] at num
      change 0 = n at num
      exact (Nat.ne_of_gt hn) num.symm
    · rw [hu] at num
      change 7 = n at num
      rw [← num] at hdiv
      exact (by decide : ¬ 49 ∣ 7) hdiv
  have hprod : (Nat.digits 10 n).prod = 7 ^ k := by
    rw [whole, List.prod_replicate]
  have hsum : (Nat.digits 10 n).sum = k * 7 := by
    rw [whole]
    simp
  have h49 : 7 ^ 2 ∣ n := calc
    7^2 ∣ 7^k := pow_dvd_pow 7 hk
    _ = (Nat.digits 10 n).prod := hprod.symm
    _ ∣ (Nat.digits 10 n).prod * (Nat.digits 10 n).sum := dvd_mul_right ..
    _ ∣ n := hdiv
  obtain ⟨q, hq⟩ := h49
  have hp : 10 ^ k = 1 + 7 * (9 * q) := by omega
  have hm : 10 ^ k ≡ 1 [MOD 7] := by
    unfold Nat.ModEq
    rw [hp]
    omega
  have k_odd : k % 2 = 1 := by
    by_contra! he
    have h2 : 2 ∣ k := by omega
    have hs : 2 ∣ (Nat.digits 10 n).sum := hsum ▸ dvd_mul_of_dvd_left h2 7
    have hn_even := (hs.trans (dvd_mul_left _ _)).trans hdiv
    omega
  have k_eq : k = 2 * (k / 2) + 1 := by omega
  have hcube : (10 ^ 3) ^ k ≡ 1 [MOD 7] := by
    have h := hm.pow 3
    rw [← pow_mul, Nat.mul_comm 3 k]
    simpa [pow_mul] using h
  have hone : (10 ^ 3) ^ 2 ≡ 1 [MOD 7] := by decide
  have hsix : (10 ^ 3) ^ k ≡ 6 [MOD 7] := by
    rw [k_eq, pow_add, pow_mul]
    have h := (hone.pow (k / 2)).mul (by decide : (10 ^ 3) ^ 1 ≡ 6 [MOD 7])
    simpa using h
  exact (by decide : ¬ 1 ≡ 6 [MOD 7]) (hcube.symm.trans hsix)

theorem exactly_two_fives (n : ℕ) (hn : 0 < n) (odd_n : n % 2 = 1)
    (hd : ∀ d ∈ Nat.digits 10 n, d = 5 ∨ d = 7)
    (hdiv : (Nat.digits 10 n).prod * (Nat.digits 10 n).sum ∣ n) :
    (Nat.digits 10 n).count 5 = 2 := by
  have htwo := count_five_le_two n hd hdiv
  have hone := no_exactly_one_five n hd hdiv
  by_contra! h
  have hz : (Nat.digits 10 n).count 5 = 0 := by omega
  apply excludes_all_sevens n hn odd_n _ hdiv
  intro d hm
  rcases hd d hm with he | he
  · subst d
    exact False.elim (List.count_eq_zero.mp hz hm)
  · exact he

theorem ends_in_seventy_five (n : ℕ) (hn : 0 < n) (odd_n : n % 2 = 1)
    (hd : ∀ d ∈ Nat.digits 10 n, d = 5 ∨ d = 7)
    (hdiv : (Nat.digits 10 n).prod * (Nat.digits 10 n).sum ∣ n) :
    n % 100 = 75 := by
  have count := exactly_two_fives n hn odd_n hd hdiv
  have h25 : 25 ∣ n := by
    have hp := five_pow_count_dvd_prod (Nat.digits 10 n)
    rw [count] at hp
    exact (hp.trans (dvd_mul_right _ _)).trans hdiv
  have tens : 0 < n / 10 := by
    obtain ⟨q, hq⟩ := h25
    omega
  have split := Nat.digits_def' (by decide : 1 < 10) hn
  have last := hd (n % 10) (by rw [split]; simp)
  have penultimate := hd (n / 10 % 10) (by
    rw [split, Nat.digits_def' (by decide : 1 < 10) tens]
    simp)
  have mod25 := Nat.dvd_iff_mod_eq_zero.mp h25
  have digits : n % 100 = n % 10 + 10 * (n / 10 % 10) := by omega
  rcases last with a | a <;> rcases penultimate with b | b <;> omega

#print axioms ends_in_seventy_five
#print axioms exactly_two_fives
#print axioms count_five_le_two
#print axioms no_exactly_one_five
end WuFiveSeven
