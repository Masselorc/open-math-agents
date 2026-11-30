import LargeDivisors
import LiteralSquareCut

namespace R32AgentNineCandidate

theorem factor_odd_mod_two {a b : ℕ} (h : (a*b)%2=1) :
    a%2=1 ∧ b%2=1 := by
  rw [Nat.mul_mod a b] at h
  constructor
  · by_contra hh
    have hz : a%2=0 := by omega
    rw [hz] at h
    simp at h
  · by_contra hh
    have hz : b%2=0 := by omega
    rw [hz] at h
    simp at h

theorem binary_plus_dvd_of_odd_total {a d : ℕ} (ha : a%2=1) (hd : d∣a) :
    (2^d+1) ∣ (2^a+1) := by
  obtain ⟨u,hu⟩ := hd
  have h : (d*u)%2=1 := by rw [←hu]; exact ha
  have ho : Odd u := ⟨u/2, by have := (factor_odd_mod_two h).2; omega⟩
  simpa only [hu,pow_mul,one_pow] using ho.nat_add_dvd_pow_add_pow ((2:ℕ)^d) 1

/-- Scoped primitive-prime input. The usual assertion of order 2d
also supplies d<p via Fermat; this implication is kept as an
explicit part of the input instead of calling an unavailable proof. -/
def PrimitiveWitness (d : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p∣2^d+1 ∧ d<p ∧ orderOf (2:ZMod p)=2*d

def SmallPrimeSupport (D M : ℕ) : Prop :=
  ∀ p, p.Prime → p∣D → 5≤p ∧ p≤M

/-- The two available slots for large primitive orders really are
the literal factors R and Q. No factorization search is trusted. -/
theorem coveredByTwo_of_literal {a R Q D M v : ℕ}
    (hM : 3≤M) (ha : a%2=1) (hR : R.Prime) (hQ : Q.Prime)
    (hSupp : SmallPrimeSupport D M)
    (hSeed : 2^a+1=(3^v*D)*R*Q)
    (hPrim : ∀ d, d∣a → M<d → PrimitiveWitness d) :
    CoveredByTwoOrders M a R Q := by
  intro d hd hdM
  obtain ⟨p,hp,hpd,hpdBig,hOrd⟩ := hPrim d hd hdM
  have hTotal : p∣(3^v*D)*R*Q := by
    rw [←hSeed]
    exact dvd_trans hpd (binary_plus_dvd_of_odd_total ha hd)
  have hSlot : p=R ∨ p=Q := by
    rcases hp.dvd_mul.mp hTotal with hh | hq
    · rcases hp.dvd_mul.mp hh with hs | hr
      · rcases hp.dvd_mul.mp hs with h3 | hD
        · have hp3 := Nat.le_of_dvd (by decide : 0<(3:ℕ)) (hp.dvd_of_dvd_pow h3)
          omega
        · have hSmall := (hSupp p hp hD).2
          omega
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hR).mp hr)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp hQ).mp hq)
  exact ⟨p,hSlot,hOrd⟩

theorem binary_plus_mod_four {a : ℕ} (ha : 2≤a) : (2^a+1)%4=1 := by
  have hPow : (2:ℕ)^2∣2^a := pow_dvd_pow _ ha
  obtain ⟨u,hu⟩ := hPow
  change (2:ℕ)^a=4*u at hu
  rw [hu]
  omega

/-- Elementary mixed-veto once the small factor has absorbed the
prescribed cofactor and is coprime to the two large labels. -/
theorem mixed_small_factor_impossible {a p D R Q v : ℕ}
    (ha : a%2=1) (hp : 2≤p) (hpa : p∣a)
    (hR : 0<R) (hQ : 0<Q) (hR4 : R%4=3) (hQ4 : Q%4=1)
    (hSeed : 2^a+1=(3^v*D)*R*Q)
    (hAbsorb : 3^v*D∣2^p+1) (hCoprime : (2^p+1).Coprime (R*Q)) :
    False := by
  have hA := binary_plus_dvd_of_odd_total ha hpa
  have hP : 0<R*Q := Nat.mul_pos hR hQ
  have hRight : R*Q∣2^a+1 := ⟨3^v*D,by rw [hSeed]; ac_rfl⟩
  have hBoth := hCoprime.mul_dvd_of_dvd_of_dvd hA hRight
  have hLE := Nat.le_of_dvd (by positivity : 0<2^a+1) hBoth
  rw [hSeed,mul_assoc] at hLE
  have hALe : 2^p+1≤3^v*D := Nat.le_of_mul_le_mul_right hLE hP
  have hAbsLe : 3^v*D≤2^p+1 := Nat.le_of_dvd (by positivity) hAbsorb
  have hExact := Nat.le_antisymm hALe hAbsLe
  have ha2 : 2≤a := by
    have ha0 : 0<a := by omega
    exact hp.trans (Nat.le_of_dvd ha0 hpa)
  have hAmod := binary_plus_mod_four ha2
  have hPmod := binary_plus_mod_four hp
  rw [hSeed,←hExact,Nat.mul_mod ((2^p+1)*R) Q,
    Nat.mul_mod (2^p+1) R,hPmod,hR4,hQ4] at hAmod
  norm_num at hAmod

/-- At a prime exponent, a fixed prime ≥5 cannot remain in the source
once the exponent exceeds its fixed semiperiod. -/
theorem fixed_prime_not_in_large_prime_seed {s a : ℕ} [Fact s.Prime]
    (hs : 5≤s) (ha : a.Prime) (haOdd : a%2=1)
    (hSize : orderOf (2:ZMod s)/2<a) (hD : s∣2^a+1) :
    False := by
  have hC := (ZMod.natCast_eq_zero_iff (2^a+1) s).mpr hD
  simp only [Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at hC
  have hNeg : (2:ZMod s)^a = -1 := by linear_combination hC
  obtain ⟨d,u,hOrd,haDU,_,_,hd,_⟩ := half_order_of_odd_neg_one hs haOdd hNeg
  have hHalf : orderOf (2:ZMod s)/2=d := by rw [hOrd]; omega
  rw [hHalf] at hSize
  rcases (Nat.dvd_prime ha).mp (show d∣a from ⟨u,haDU⟩) with h | h <;> omega

end R32AgentNineCandidate

#print axioms R32AgentNineCandidate.factor_odd_mod_two
#print axioms R32AgentNineCandidate.binary_plus_dvd_of_odd_total
#print axioms R32AgentNineCandidate.coveredByTwo_of_literal
#print axioms R32AgentNineCandidate.binary_plus_mod_four
#print axioms R32AgentNineCandidate.mixed_small_factor_impossible
#print axioms R32AgentNineCandidate.fixed_prime_not_in_large_prime_seed
