import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity


namespace R32AgentNineCandidate

/-- At most two distinct divisors of a lie strictly above M. -/
def TwoLarge (M a : ℕ) : Prop :=
  ∀ x y z : ℕ, x ∣ a → y ∣ a → z ∣ a →
    M < x → M < y → M < z → x = y ∨ x = z ∨ y = z

/-- The actual primitive-prime theorem and identification of its
witnesses with R or Q are separate inputs. -/
def CoveredByTwoOrders (M a R Q : ℕ) : Prop :=
  ∀ d : ℕ, d ∣ a → M < d → ∃ p : ℕ,
    (p = R ∨ p = Q) ∧ orderOf (2 : ZMod p) = 2*d

theorem twoLarge_of_covered {M a R Q : ℕ} (h : CoveredByTwoOrders M a R Q) :
    TwoLarge M a := by
  intro x y z hx hy hz hmx hmy hmz
  obtain ⟨u, hu, hou⟩ := h x hx hmx
  obtain ⟨v, hv, hov⟩ := h y hy hmy
  obtain ⟨w, hw, how⟩ := h z hz hmz
  have huv (he : u = v) : x = y := by
    subst v
    omega
  have huw (he : u = w) : x = z := by
    subst w
    omega
  have hvw (he : v = w) : y = z := by
    subst w
    omega
  rcases hu with hu | hu <;> rcases hv with hv | hv <;> rcases hw with hw | hw
  all_goals first
    | exact Or.inl (huv (hu.trans hv.symm))
    | exact Or.inr (Or.inl (huw (hu.trans hw.symm)))
    | exact Or.inr (Or.inr (hvw (hv.trans hw.symm)))

private theorem prime_factor_large_complement {M a : ℕ}
    (hM : 3 ≤ M) (ha : M*M < a) (hc : ¬a.Prime) :
    ∃ p L : ℕ, p.Prime ∧ 1 < L ∧ M < L ∧ a = p*L := by
  have hM1 : 1 ≤ M := by omega
  have h1 : 1 ≤ M*M := Nat.mul_le_mul hM1 hM1
  obtain ⟨p, hp, n, hn⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
  have hn1 : 1 < n := by
    by_contra hh
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · simp only [mul_zero] at hn
      omega
    · exact hc (by simpa only [hn, mul_one] using hp)
  by_cases hnM : M < n
  · exact ⟨p,n,hp,hn1,hnM,hn⟩
  have hpM : M < p := by
    by_contra hh
    have hle : p*n ≤ M*M :=
      Nat.mul_le_mul (by omega : p ≤ M) (by omega : n ≤ M)
    exact (not_le_of_gt ha) (by simpa only [hn] using hle)
  obtain ⟨q, hq, k, hk⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hk1 : 1 ≤ k := by
    by_contra hh
    have hk0 : k = 0 := by omega
    rw [hk0, mul_zero] at hk
    omega
  have hpk : p ≤ p*k := by
    simpa only [mul_one] using Nat.mul_le_mul_left p hk1
  exact ⟨q,p*k,hq,hp.one_lt.trans_le hpk,hpM.trans_le hpk,by rw [hn,hk]; ac_rfl⟩

/-- Candidate formalization of the elementary divisor classification.
It does not invoke Bang–Zsigmondy or assume a bound on a. -/
theorem large_composite_shape {M a : ℕ}
    (hM : 3 ≤ M) (ha : M^3 < a) (hc : ¬a.Prime) (hTwo : TwoLarge M a) :
    (∃ p L : ℕ, p.Prime ∧ L.Prime ∧ p ≤ M ∧ M < L ∧ a = p*L) ∨
      ∃ L : ℕ, L.Prime ∧ M < L ∧ a = L^2 := by
  have hMM : M*M ≤ M^3 := by
    calc
      M*M = (M*M)*1 := (mul_one _).symm
      _ ≤ (M*M)*M := Nat.mul_le_mul_left _ (by omega)
      _ = M^3 := by ring
  obtain ⟨p,L,hp,hL1,hLM,hAL⟩ := prime_factor_large_complement hM (hMM.trans_lt ha) hc
  have hLa : L < a := by
    rw [hAL]
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt (by omega : 0 < L)
  have hLdvd : L ∣ a := ⟨p, by rw [hAL]; ac_rfl⟩
  have hpDvd : p ∣ a := ⟨L,hAL⟩
  have only (z : ℕ) (hD : z ∣ a) (hz : M < z) : z = a ∨ z = L := by
    rcases hTwo a L z (dvd_refl a) hLdvd hD (hLM.trans hLa) hLM hz with h | h | h
    · omega
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have hBound (z : ℕ) (hD : z ∣ a) (hzL : z < L) : z ≤ M := by
    by_contra h
    rcases only z hD (by omega) with hz | hz <;> omega
  have hPrimeL : L.Prime := by
    by_contra h
    obtain ⟨q,hq,k,hLQ⟩ := Nat.exists_prime_and_dvd (by omega : L ≠ 1)
    have hk1 : 1 < k := by
      by_contra hh
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · simp only [mul_zero] at hLQ
        omega
      · exact h (by simpa only [hLQ,mul_one] using hq)
    have hkL : k < L := by
      rw [hLQ]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hq.one_lt (by omega : 0 < k)
    have hqL : q < L := by
      rw [hLQ]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hk1 hq.pos
    have hkD : k ∣ a := dvd_trans (show k ∣ L from ⟨q, by rw [hLQ]; ac_rfl⟩) hLdvd
    have hqD : q ∣ a := dvd_trans (show q ∣ L from ⟨k,hLQ⟩) hLdvd
    have hkM := hBound k hkD hkL
    have hqM := hBound q hqD hqL
    have hPQd : p*q ∣ a := ⟨k, by rw [hAL,hLQ,mul_assoc]⟩
    have hPQA : p*q < a := by
      rw [hAL,hLQ,←mul_assoc]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hk1 (Nat.mul_pos hp.pos hq.pos)
    by_cases hPQM : M < p*q
    · have hEq : p*q = L := by
        rcases only (p*q) hPQd hPQM with he | he
        · omega
        · exact he
      have hK : k = p := by
        apply Nat.eq_of_mul_eq_mul_left hq.pos
        calc
          q*k = L := hLQ.symm
          _ = q*p := by rw [←hEq,mul_comm]
      have hpM : p ≤ M := hK ▸ hkM
      have hle : a ≤ M^3 := by
        rw [hAL,hLQ]
        calc
          p*(q*k) ≤ M*(M*M) := Nat.mul_le_mul hpM (Nat.mul_le_mul hqM hkM)
          _ = M^3 := by ring
      exact (not_le_of_gt ha) hle
    · have hPQM' : p*q ≤ M := by omega
      have hle : a ≤ M*M := by
        rw [hAL,hLQ,←mul_assoc]
        exact Nat.mul_le_mul hPQM' hkM
      exact (not_le_of_gt ha) (hle.trans hMM)
  by_cases hEq : p = L
  · exact Or.inr ⟨L,hPrimeL,hLM,by rw [hAL,hEq,pow_two]⟩
  · have hpM : p ≤ M := by
      by_contra hh
      have hpA : p < a := by
        rw [hAL]
        simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hL1 hp.pos
      rcases only p hpDvd (by omega) with he | he
      · omega
      · exact hEq he
    exact Or.inl ⟨p,L,hp,hPrimeL,hpM,hLM,hAL⟩

end R32AgentNineCandidate

#print axioms R32AgentNineCandidate.twoLarge_of_covered
#print axioms R32AgentNineCandidate.large_composite_shape
