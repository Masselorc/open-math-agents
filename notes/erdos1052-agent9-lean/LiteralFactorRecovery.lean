import LiteralSeedGlue
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

open scoped BigOperators

namespace R32AgentNineCandidate

theorem semiperiod_of_prime_divisor {s a : ℕ} [Fact s.Prime]
    (hs : 5≤s) (ha : a%2=1) (hd : s∣2^a+1) :
    ∃ e u : ℕ, a=e*u ∧ 3≤e ∧ e<s ∧ (2:ZMod s)^e = -1 := by
  have hC := (ZMod.natCast_eq_zero_iff (2^a+1) s).mpr hd
  simp only [Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at hC
  have hNeg : (2:ZMod s)^a = -1 := by linear_combination hC
  obtain ⟨e,u,hOrd,hAU,_,_,he,hS⟩ := half_order_of_odd_neg_one hs ha hNeg
  have hTwo : (2:ZMod s)≠0 := cast_small_ne_zero (x:=2) (by decide) (by omega)
  have hF : (2:ZMod s)^(s-1)=1 := ZMod.pow_card_sub_one_eq_one hTwo
  have hFD : 2*e ∣ s-1 := by rw [←hOrd]; exact orderOf_dvd_of_pow_eq_one hF
  have hLe := Nat.le_of_dvd (by omega : 0<s-1) hFD
  exact ⟨e,u,hAU,he,by omega,hS⟩

theorem prime_divisor_recovered_at_semiperiod {s e : ℕ}
    (h : (2:ZMod s)^e = -1) : s∣2^e+1 := by
  apply (ZMod.natCast_eq_zero_iff (2^e+1) s).mp
  simp [Nat.cast_pow,h]

/-- No small protected prime can divide the quadratic-exponent
source: its half-order would have to be a proper small divisor of L². -/
theorem square_no_small_prime {L s : ℕ} (hL : L.Prime) (hLs : s<L)
    (hs : s.Prime) (hs5 : 5≤s) (hOdd : (L^2)%2=1) :
    ¬s∣2^(L^2)+1 := by
  intro hf
  let _ : Fact s.Prime := ⟨hs⟩
  obtain ⟨d,u,hdu,hd3,hds,_⟩ := semiperiod_of_prime_divisor hs5 hOdd hf
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hL).mp (show d∣L^2 from ⟨u,hdu⟩)
  have hi0 : i=0 := by
    by_contra hh
    have hPw : L^1≤L^i := pow_le_pow_right₀ hL.one_lt.le (by omega)
    rw [pow_one,←hi] at hPw
    omega
  rw [hi0,pow_zero] at hi
  omega

theorem square_fixed_cofactor_one {L M D v R Q : ℕ}
    (hL : L.Prime) (hLM : M<L) (hOdd : (L^2)%2=1)
    (hSupp : SmallPrimeSupport D M) (hSeed : 2^(L^2)+1=(3^v*D)*R*Q) : D=1 := by
  by_contra hD
  obtain ⟨s,hs,hsD⟩ := Nat.exists_prime_and_dvd hD
  have hv := hSupp s hs hsD
  apply square_no_small_prime hL (hv.2.trans_lt hLM) hs hv.1 hOdd
  obtain ⟨u,hu⟩ := hsD
  refine ⟨(3^v*u)*R*Q, ?_⟩
  rw [hSeed,hu]
  ac_rfl

/-- A divider of the small fixed support of the mixed exponent
already divides the small binary factor. -/
theorem mixed_small_prime_in_first_factor {p L s : ℕ}
    (hL : L.Prime) (hs : s.Prime) (hs5 : 5≤s) (hsL : s<L)
    (hOdd : (p*L)%2=1) (hSrc : s∣2^(p*L)+1) :
    s∣2^p+1 := by
  let _ : Fact s.Prime := ⟨hs⟩
  obtain ⟨e,u,heu,he,hes,hPow⟩ := semiperiod_of_prime_divisor hs5 hOdd hSrc
  have hEL : e<L := hes.trans hsL
  have hc : e.Coprime L := by
    apply (hL.coprime_iff_not_dvd.mpr ?_).symm
    intro hD
    exact (not_le_of_gt hEL) (Nat.le_of_dvd (by omega) hD)
  have hBig : e∣p*L := ⟨u,heu⟩
  have hSmall : e∣p := hc.dvd_of_dvd_mul_right hBig
  have ho := (factor_odd_mod_two hOdd).1
  exact dvd_trans (prime_divisor_recovered_at_semiperiod hPow)
    (binary_plus_dvd_of_odd_total ho hSmall)

theorem product_of_distinct_primes_divides {S : Finset ℕ} {n : ℕ}
    (hPr : ∀ p∈S, p.Prime) (hD : ∀ p∈S, p∣n) :
    (∏ p∈S,p)∣n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp := hPr p (Finset.mem_insert_self _ _)
    have hs : ∀ q∈S, q.Prime := fun q hq => hPr q (Finset.mem_insert_of_mem hq)
    have hd : (∏ q∈S,q)∣n := ih hs fun q hq => hD q (Finset.mem_insert_of_mem hq)
    have hC : p.Coprime (∏ q∈S,q) :=
      Nat.coprime_prod_right_iff.mpr fun q hq => (Nat.coprime_primes hp (hs q hq)).mpr
        (fun he => hpS (he.symm ▸ hq))
    rw [Finset.prod_insert hpS]
    exact hC.mul_dvd_of_dvd_of_dvd (hD p (Finset.mem_insert_self _ _)) hd

/-- An explicit squarefree support list and the elementary value of
v on two distinct prime factors suffice for the mixed-factor guard. -/
theorem mixed_factor_guard_from_support {p L M D R Q v : ℕ}
    {S : Finset ℕ}
    (hL : L.Prime) (hLM : M<L) (hOdd : (p*L)%2=1)
    (hS : ∀ s∈S, s.Prime ∧ 5≤s ∧ s≤M) (hD : D=∏ s∈S,s)
    (hSeed : 2^(p*L)+1=(3^v*D)*R*Q)
    (hv : v=1 ∨ p=3 ∧ v=2)
    (hR : R.Prime) (hQ : Q.Prime) (hBR : 2^p+1<R) (hBQ : 2^p+1<Q) :
    (3^v*D∣2^p+1) ∧ (2^p+1).Coprime (R*Q) := by
  have hA : D∣2^p+1 := by
    rw [hD]
    apply product_of_distinct_primes_divides (fun s hs => (hS s hs).1)
    intro s hs
    have hsD : s∣D := by
      rw [hD]
      exact Finset.dvd_prod_of_mem (fun j : ℕ => j) hs
    have hT : s∣2^(p*L)+1 := by
      obtain ⟨k,hk⟩ := hsD
      refine ⟨(3^v*k)*R*Q,?_⟩
      rw [hSeed,hk]
      ac_rfl
    exact mixed_small_prime_in_first_factor hL (hS s hs).1 (hS s hs).2.1
      ((hS s hs).2.2.trans_lt hLM) hOdd hT
  have hV : 3^v∣2^p+1 := by
    rcases hv with rfl | ⟨rfl,rfl⟩
    · simpa only [pow_one] using
        (binary_plus_dvd_of_odd_total (d:=1) (factor_odd_mod_two hOdd).1 (one_dvd p))
    · decide +kernel
  have hThreeD : (3^v).Coprime D := by
    rw [hD]
    apply Nat.coprime_prod_right_iff.mpr
    intro s hs
    have hs5 := (hS s hs).2.1
    exact ((Nat.coprime_primes Nat.prime_three (hS s hs).1).mpr (by omega)).pow_left v
  have hC R' (hRp : Nat.Prime R') (hBR' : 2^p+1<R') : (2^p+1).Coprime R' := by
    refine (hRp.coprime_iff_not_dvd.mpr ?_).symm
    intro hDiv
    exact (not_le_of_gt hBR') (Nat.le_of_dvd (by positivity) hDiv)
  refine ⟨hThreeD.mul_dvd_of_dvd_of_dvd hV hA, ?_⟩
  exact (hC R hR hBR).mul_right (hC Q hQ hBQ)

end R32AgentNineCandidate

#print axioms R32AgentNineCandidate.semiperiod_of_prime_divisor
#print axioms R32AgentNineCandidate.prime_divisor_recovered_at_semiperiod
#print axioms R32AgentNineCandidate.square_no_small_prime
#print axioms R32AgentNineCandidate.square_fixed_cofactor_one
#print axioms R32AgentNineCandidate.mixed_small_prime_in_first_factor
#print axioms R32AgentNineCandidate.product_of_distinct_primes_divides
#print axioms R32AgentNineCandidate.mixed_factor_guard_from_support
