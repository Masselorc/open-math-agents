import LiteralFactorRecovery

namespace R32AgentNineCandidate

private theorem half_power_eq_neg_one_of_order_two_times
    {p L : ℕ} [Fact p.Prime]
    (hL : 0<L) (hOrd : orderOf (2:ZMod p)=2*L) :
    (2:ZMod p)^L = -1 := by
  have hs := pow_orderOf_eq_one (2:ZMod p)
  rw [hOrd,mul_comm 2 L,pow_mul] at hs
  have hn : (2:ZMod p)^L≠1 := by
    apply pow_ne_one_of_lt_orderOf hL.ne'
    rw [hOrd]
    omega
  have hProd : ((2:ZMod p)^L-1)*((2:ZMod p)^L+1)=0 := by
    linear_combination hs
  have hp := (mul_eq_zero.mp hProd).resolve_left (sub_ne_zero.mpr hn)
  linear_combination hp

private theorem quotient_does_not_supply_lower_prime
    {p L : ℕ} [Fact p.Prime]
    (hL : 1<L) (hOrd : orderOf (2:ZMod p)=2*L^2) :
    ¬p∣2^L+1 := by
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (2^L+1) p).mpr hd
  simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at hz
  have hNeg : (2:ZMod p)^L = -1 := by linear_combination hz
  have hp : (2:ZMod p)^(L*2)=1 := by rw [pow_mul,hNeg]; norm_num
  have hn := orderOf_dvd_of_pow_eq_one hp
  rw [hOrd] at hn
  have hLe := Nat.le_of_dvd (by omega : 0<L*2) hn
  have hL2 : L<L^2 := by
    rw [pow_two]
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hL (by omega : 0<L)
  omega

/-- The literal quadratic factor positions follow from the two
primitive orders, the fixed-support exclusion, and v=1. -/
theorem square_literal_factors_from_orders
    {L M D R Q : ℕ}
    (hL : L.Prime) (hLM : M<L) (_hM : 3≤M) (hOdd : (L^2)%2=1)
    (hR : R.Prime) (hQ : Q.Prime) (hR3 : 3<R) (hQ3 : 3<Q)
    (hQ4 : Q%4=1) (hSupp : SmallPrimeSupport D M)
    (hSeed : 2^(L^2)+1=(3^1*D)*R*Q)
    (hCover : CoveredByTwoOrders M (L^2) R Q) :
    3*R=2^L+1 ∧ (2^L+1)*Q=2^(L^2)+1 := by
  have hD := square_fixed_cofactor_one hL hLM hOdd hSupp hSeed
  have hS : 3*R*Q=2^(L^2)+1 := by
    simpa only [hD,pow_one,mul_one] using hSeed.symm
  have hLW : L∣L^2 := ⟨L,by ring⟩
  have hLS : L<L^2 := by
    rw [pow_two]
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hL.one_lt hL.pos
  obtain ⟨U,hU,hOU⟩ := hCover L hLW hLM
  obtain ⟨V,hV,hOV⟩ := hCover (L^2) (dvd_refl _) (hLM.trans hLS)
  have hUPrime : U.Prime := by rcases hU with h|h <;> simp [h,hR,hQ]
  have hVPrime : V.Prime := by rcases hV with h|h <;> simp [h,hR,hQ]
  have hU3 : 3<U := by rcases hU with h|h <;> simp [h,hR3,hQ3]
  let _ : Fact U.Prime := ⟨hUPrime⟩
  let _ : Fact V.Prime := ⟨hVPrime⟩
  have hUV : U≠V := by
    intro he
    subst V
    omega
  have hUVprod : U*V=R*Q := by
    rcases hU with hU|hU <;> rcases hV with hV|hV
    · exact (hUV (hU.trans hV.symm)).elim
    · rw [hU,hV]
    · rw [hU,hV,mul_comm]
    · exact (hUV (hU.trans hV.symm)).elim
  let A := (2:ℕ)^L+1
  have hUdiv : U∣A :=
    prime_divisor_recovered_at_semiperiod (half_power_eq_neg_one_of_order_two_times hL.pos hOU)
  have hVnot : ¬V∣A := quotient_does_not_supply_lower_prime hL.one_lt hOV
  have hOddL : L%2=1 := by
    have h : (L*L)%2=1 := by simpa only [pow_two] using hOdd
    exact (factor_odd_mod_two h).1
  have hA3 : 3∣A := by
    simpa only [A,pow_one] using (binary_plus_dvd_of_odd_total (d:=1) hOddL (one_dvd L))
  have hThreeU : 3*U∣A :=
    ((Nat.coprime_primes Nat.prime_three hUPrime).2 (by omega)).mul_dvd_of_dvd_of_dvd hA3 hUdiv
  have hAseed : A∣2^(L^2)+1 := binary_plus_dvd_of_odd_total hOdd hLW
  have hSeedUV : 2^(L^2)+1=3*U*V := by
    calc
      _ = 3*R*Q := hS.symm
      _ = 3*(R*Q) := by ring
      _ = 3*(U*V) := by rw [hUVprod]
      _ = _ := by ring
  have hVseed : V∣2^(L^2)+1 := ⟨3*U,by rw [hSeedUV,mul_comm]⟩
  have hAV := ((hVPrime.coprime_iff_not_dvd.mpr hVnot).symm).mul_dvd_of_dvd_of_dvd hAseed hVseed
  have hAle := Nat.le_of_dvd (by positivity : 0<2^(L^2)+1) hAV
  rw [hSeedUV] at hAle
  have hAeq : A=3*U :=
    Nat.le_antisymm (Nat.le_of_mul_le_mul_right hAle hVPrime.pos) (Nat.le_of_dvd (by
      dsimp [A]; positivity) hThreeU)
  have hU4 : U%4=3 := by
    have hA4 : A%4=1 := binary_plus_mod_four hL.two_le
    rw [hAeq,Nat.mul_mod 3 U] at hA4
    omega
  have hUR : U=R := by
    rcases hU with hu|hu
    · exact hu
    · rw [hu,hQ4] at hU4
      omega
  have hReq : 3*R=2^L+1 := by simpa only [hUR,A] using hAeq.symm
  exact ⟨hReq,by rw [←hReq]; exact hS⟩

end R32AgentNineCandidate

#print axioms R32AgentNineCandidate.square_literal_factors_from_orders
