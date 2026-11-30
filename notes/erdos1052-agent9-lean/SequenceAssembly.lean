import LiteralSeedGlue
import Mathlib.Order.Filter.AtTopBot.Basic

open Filter

namespace R32AgentNineCandidate

/-- These are literal factor guards, not assumptions that mixed
exponents are impossible. Their origin in the source factorization
is separate in this reconstruction. -/
def MixedFactorGuard (M a R Q D v : ℕ) : Prop :=
  ∀ p L : ℕ, p.Prime → L.Prime → p≤M → M<L → a=p*L →
    (3^v*D∣2^p+1) ∧ (2^p+1).Coprime (R*Q)

def SquareFactorGuard (M a R Q : ℕ) : Prop :=
  ∀ L : ℕ, L.Prime → M<L → a=L^2 →
    (3*R=2^L+1) ∧ (2^L+1)*Q=2^(L^2)+1

/-- Pointwise part of the eventual classification at an explicit
large index. Only the primitive and literal-factor bridges are
inputs, not the exclusion of the two composite shapes. -/
theorem prime_of_sufficiently_large_literal_cut
    {r M a R Q k D v : ℕ} [Fact r.Prime]
    (hr : 5≤r) (hM : 3≤M) (ha : a%2=1) (hA : M^3<a)
    (hR : R.Prime) (hQ : Q.Prime) (hR4 : R%4=3) (hQ4 : Q%4=1) (hPay : r∣R+1)
    (hSupp : SmallPrimeSupport D M) (hSeed : 2^a+1=(3^v*D)*R*Q)
    (hPrim : ∀ d, d∣a → M<d → PrimitiveWitness d)
    (hMixed : MixedFactorGuard M a R Q D v) (hSquare : SquareFactorGuard M a R Q)
    (C : PrimeChain Q k)
    (hFar : let j:=orderOf (2:ZMod r)/2+2; j^2<a ∧ j≤k ∧ 2^j*r<Q) :
    a.Prime := by
  by_contra hComp
  have hCover := coveredByTwo_of_literal hM ha hR hQ hSupp hSeed hPrim
  rcases large_composite_shape hM hA hComp (twoLarge_of_covered hCover) with
      ⟨p,L,hp,hL,hpM,hLM,hAL⟩ | ⟨L,hL,hLM,hAL⟩
  · obtain ⟨hD,hC⟩ := hMixed p L hp hL hpM hLM hAL
    exact mixed_small_factor_impossible ha hp.two_le (show p∣a from ⟨L,hAL⟩)
      hR.pos hQ.pos hR4 hQ4 hSeed hD hC
  · obtain ⟨hLitR,hLitQ⟩ := hSquare L hL hLM hAL
    have hOddL : L%2=1 := by
      have ht : (L*L)%2=1 := by simpa only [hAL,pow_two] using ha
      exact (factor_odd_mod_two ht).1
    refine literal_square_cut_impossible hr (by omega) hOddL hLitR hLitQ hPay C hQ.pos ?_
    let j := orderOf (2:ZMod r)/2+2
    change j^2<a ∧ j≤k ∧ 2^j*r<Q at hFar
    have hjL : j<L := by
      by_contra hh
      have hle : L^2≤j^2 := by
        rw [pow_two,pow_two]
        exact Nat.mul_le_mul (by omega) (by omega)
      exact (not_le_of_gt hFar.1) (by simpa only [hAL] using hle)
    exact ⟨hjL,hFar.2⟩

/-- Uniform eventual conclusion for any family meeting the explicit
local bridge conditions. The positive cut thresholds come from
the growth assumptions, not from a new choice of period per sample. -/
theorem eventually_prime_of_literal_family
    {r M D : ℕ} [Fact r.Prime] {a R Q k v : ℕ→ℕ}
    (hr : 5≤r) (hM : 3≤M) (hSupp : SmallPrimeSupport D M)
    (hGrowA : ∀ B : ℕ, ∀ᶠ i in atTop, B<a i)
    (hGrowQ : ∀ B : ℕ, ∀ᶠ i in atTop, B<Q i)
    (hGrowK : ∀ B : ℕ, ∀ᶠ i in atTop, B≤k i)
    (hOrd : ∀ᶠ i in atTop, (a i)%2=1 ∧ (R i).Prime ∧ (Q i).Prime ∧
      (R i)%4=3 ∧ (Q i)%4=1 ∧ r∣R i+1)
    (hSeed : ∀ᶠ i in atTop, 2^(a i)+1=(3^(v i)*D)*(R i)*(Q i))
    (hPrim : ∀ᶠ i in atTop, ∀ d, d∣a i → M<d → PrimitiveWitness d)
    (hMixed : ∀ᶠ i in atTop, MixedFactorGuard M (a i) (R i) (Q i) D (v i))
    (hSquare : ∀ᶠ i in atTop, SquareFactorGuard M (a i) (R i) (Q i))
    (C : ∀ i, PrimeChain (Q i) (k i)) :
    ∀ᶠ i in atTop, (a i).Prime := by
  let j := orderOf (2:ZMod r)/2+2
  filter_upwards [hGrowA (M^3),hGrowA (j^2), hGrowQ (2^j*r), hGrowK j,
      hOrd,hSeed,hPrim,hMixed,hSquare] with i hiA hiJ hiQ hiK ho hs hp hm hsq
  exact prime_of_sufficiently_large_literal_cut hr hM ho.1 hiA ho.2.1 ho.2.2.1
    ho.2.2.2.1 ho.2.2.2.2.1 ho.2.2.2.2.2 hSupp hs hp hm hsq (C i) ⟨hiJ,hiK,hiQ⟩

/-- The fixed cofactor is one as soon as eventual primality of a
and the literal source are known. -/
theorem fixed_cofactor_one_of_eventually_prime
    {M D : ℕ} {a R Q v : ℕ→ℕ}
    (hSupp : SmallPrimeSupport D M)
    (hGrowA : ∀ B : ℕ, ∀ᶠ i in atTop, B<a i)
    (hOdd : ∀ᶠ i in atTop, (a i)%2=1)
    (hPrime : ∀ᶠ i in atTop, (a i).Prime)
    (hSeed : ∀ᶠ i in atTop, 2^(a i)+1=(3^(v i)*D)*(R i)*(Q i)) :
    D=1 := by
  by_contra hD
  obtain ⟨s,hs,hsD⟩ := Nat.exists_prime_and_dvd hD
  let _ : Fact s.Prime := ⟨hs⟩
  have hFailure : ∀ᶠ i : ℕ in atTop, False := by
    filter_upwards [hGrowA (orderOf (2:ZMod s)/2), hOdd, hPrime, hSeed]
      with i hi hio hip his
    have hDiv : s∣2^(a i)+1 := by
      rcases hsD with ⟨m,hm⟩
      refine ⟨(3^(v i)*m)*(R i)*(Q i), ?_⟩
      rw [his,hm]
      ac_rfl
    exact fixed_prime_not_in_large_prime_seed (hSupp s hs hsD).1 hip hio hi hDiv
  obtain ⟨i,hi⟩ := hFailure.exists
  exact hi

end R32AgentNineCandidate

#print axioms R32AgentNineCandidate.prime_of_sufficiently_large_literal_cut
#print axioms R32AgentNineCandidate.eventually_prime_of_literal_family
#print axioms R32AgentNineCandidate.fixed_cofactor_one_of_eventually_prime
