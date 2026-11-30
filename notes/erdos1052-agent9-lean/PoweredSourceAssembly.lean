import SequenceAssembly
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import SquareFactorRecovery

open Filter
open scoped BigOperators

namespace R32AgentNineCandidate

theorem mixed_three_exponent {p L : ℕ} (hp : p.Prime) (hL : L.Prime) (hL3 : 3<L) :
    1+(p*L).factorization 3=1 ∨ p=3 ∧ 1+(p*L).factorization 3=2 := by
  have hLnd : ¬3∣L := fun h => (ne_of_lt hL3)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hL).mp h)
  have hLz : L.factorization 3=0 := Nat.factorization_eq_zero_of_not_dvd hLnd
  rw [Nat.factorization_mul hp.ne_zero hL.ne_zero, Finsupp.add_apply, hLz,add_zero]
  by_cases h : p=3
  · right
    refine ⟨h,?_⟩
    rw [h,Nat.prime_three.factorization_self]
  · left
    have hPnd : ¬3∣p := fun hd => h
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
    rw [Nat.factorization_eq_zero_of_not_dvd hPnd]

theorem square_three_exponent {L : ℕ} (hL : L.Prime) (hL3 : 3<L) :
    1+(L^2).factorization 3=1 := by
  have hz : ¬3∣L^2 := fun h => (ne_of_lt hL3)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hL).mp (Nat.prime_three.dvd_of_dvd_pow h))
  rw [Nat.factorization_eq_zero_of_not_dvd hz]

/-- Agent 9's pointwise assembly with a squarefree support roster.
Only the primitive-prime existence interface remains an arithmetic
input, rather than the mixed or square literal-factor guards. -/
theorem prime_of_powered_source_with_primitive_input
    {r M a R Q k D : ℕ} [Fact r.Prime] {S : Finset ℕ}
    (hr : 5≤r) (hM : 3≤M) (ha : a%2=1) (hA : M^3<a)
    (hR : R.Prime) (hQ : Q.Prime) (hR4 : R%4=3) (hQ4 : Q%4=1) (hPay : r∣R+1)
    (hRB : 2^M+1<R) (hQB : 2^M+1<Q)
    (hS : ∀ s∈S, s.Prime ∧ 5≤s ∧ s≤M) (hD : D=∏ s∈S,s)
    (hSupp : SmallPrimeSupport D M)
    (hSeed : 2^a+1=(3^(1+a.factorization 3)*D)*R*Q)
    (hPrim : ∀ d, d∣a → M<d → PrimitiveWitness d)
    (C : PrimeChain Q k)
    (hFar : let j:=orderOf (2:ZMod r)/2+2; j^2<a ∧ j≤k ∧ 2^j*r<Q) :
    a.Prime := by
  refine prime_of_sufficiently_large_literal_cut hr hM ha hA hR hQ hR4 hQ4 hPay
    hSupp hSeed hPrim ?_ ?_ C hFar
  · intro p L hp hL hpM hLM hAL
    subst a
    have hP : (2:ℕ)^p+1≤2^M+1 :=
      Nat.add_le_add_right (pow_le_pow_right₀ (by decide) hpM) 1
    exact mixed_factor_guard_from_support hL hLM ha hS hD hSeed
      (mixed_three_exponent hp hL (hM.trans_lt hLM)) hR hQ
      (hP.trans_lt hRB) (hP.trans_lt hQB)
  · intro L hL hLM hAL
    subst a
    have hVal := square_three_exponent hL (hM.trans_lt hLM)
    have hLit : 2^(L^2)+1=(3^1*D)*R*Q := by simpa only [hVal] using hSeed
    have hCover := coveredByTwo_of_literal hM ha hR hQ hSupp hLit hPrim
    have hMin : 3≤2^M+1 := by
      have h : (2:ℕ)^1≤2^M := pow_le_pow_right₀ (by decide) (by omega)
      norm_num only [pow_one] at h
      omega
    exact square_literal_factors_from_orders hL hLM hM ha hR hQ
      (hMin.trans_lt hRB) (hMin.trans_lt hQB) hQ4 hSupp hLit hCover

/-- Small-prime membership follows from a roster of distinct
explicit prime factors; do not assume both a roster and its support. -/
theorem small_support_of_roster {M D : ℕ} {S : Finset ℕ}
    (hS : ∀ s∈S, s.Prime ∧ 5≤s ∧ s≤M) (hD : D=∏ s∈S,s) :
    SmallPrimeSupport D M := by
  intro p hp hd
  have hMem : ∀ T : Finset ℕ, T⊆S → p∣(∏ q∈T,q) → p∈T := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ hn
      exact (hp.not_dvd_one (by simpa using hn)).elim
    | insert q T hqT ih =>
      intro hSub hDiv
      rw [Finset.prod_insert hqT] at hDiv
      rcases hp.dvd_mul.mp hDiv with h|h
      · have hqS := hSub (Finset.mem_insert_self _ _)
        have he := (Nat.prime_dvd_prime_iff_eq hp (hS q hqS).1).mp h
        simpa only [he] using Finset.mem_insert_self q T
      · exact Finset.mem_insert_of_mem (ih
          (fun k hk => hSub (Finset.mem_insert_of_mem hk)) h)
  exact (hS p (hMem S (fun _ h=>h) (by simpa only [hD] using hd))).2

/-- Unbounded first root already forces unbounded source exponent
when all literal factors are positive. -/
theorem source_exponents_grow {D : ℕ} {a R Q : ℕ→ℕ} (hD : 0<D)
    (hQ : ∀ᶠ i in atTop, 0<Q i)
    (hGrowR : ∀ B : ℕ, ∀ᶠ i in atTop, B<R i)
    (hSeed : ∀ᶠ i in atTop, 2^(a i)+1=(3^(1+(a i).factorization 3)*D)*(R i)*(Q i)) :
    ∀ B : ℕ, ∀ᶠ i in atTop, B<a i := by
  intro B
  filter_upwards [hQ,hGrowR (2^B+1),hSeed] with i hiQ hiR hiS
  by_contra h
  have hab : a i≤B := by omega
  have hPow : (2:ℕ)^(a i)≤2^B := pow_le_pow_right₀ (by decide) hab
  have hPos : 0<3^(1+(a i).factorization 3)*D := by positivity
  have hS1 : 1≤3^(1+(a i).factorization 3)*D := by omega
  have hS2 : R i≤(3^(1+(a i).factorization 3)*D)*(R i) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (R i) hS1
  have hS3 : (3^(1+(a i).factorization 3)*D)*(R i)≤2^(a i)+1 := by
    rw [hiS]
    simpa only [mul_one] using
      Nat.mul_le_mul_left ((3^(1+(a i).factorization 3)*D)*(R i)) (show 1≤Q i by omega)
  omega

/-- Conditional on the explicit primitive-prime input and genuine
source family, both conclusions hold; no cofinal change of r. -/
theorem powered_source_family_conclusion
    {r M D : ℕ} [Fact r.Prime] {S : Finset ℕ} {a R Q k : ℕ→ℕ}
    (hr : 5≤r) (hM : 3≤M)
    (hS : ∀ s∈S, s.Prime ∧ 5≤s ∧ s≤M) (hD : D=∏ s∈S,s)
    (hGrowR : ∀ B : ℕ, ∀ᶠ i in atTop, B<R i)
    (hGrowQ : ∀ B : ℕ, ∀ᶠ i in atTop, B<Q i)
    (hGrowK : ∀ B : ℕ, ∀ᶠ i in atTop, B≤k i)
    (hOrd : ∀ᶠ i in atTop, (a i)%2=1 ∧ (R i).Prime ∧ (Q i).Prime ∧
      (R i)%4=3 ∧ (Q i)%4=1 ∧ r∣R i+1)
    (hSeed : ∀ᶠ i in atTop, 2^(a i)+1=(3^(1+(a i).factorization 3)*D)*(R i)*(Q i))
    (hPrim : ∀ᶠ i in atTop, ∀ d, d∣a i → M<d → PrimitiveWitness d)
    (C : ∀ i, PrimeChain (Q i) (k i)) :
    D=1 ∧ (∀ᶠ i in atTop, (a i).Prime) := by
  have hSupp := small_support_of_roster hS hD
  have hDpos : 0<D := by
    rw [hD]
    exact Finset.prod_pos fun s hs => (hS s hs).1.pos
  have hGrowA := source_exponents_grow hDpos (hOrd.mono fun _ ho => ho.2.2.1.pos) hGrowR hSeed
  let j := orderOf (2:ZMod r)/2+2
  have hPrime : ∀ᶠ i in atTop, (a i).Prime := by
    filter_upwards [hGrowA (M^3),hGrowA (j^2),hGrowR (2^M+1),hGrowQ (2^M+1),
        hGrowQ (2^j*r),hGrowK j,hOrd,hSeed,hPrim] with i haA hiJ hRi hQi hMag hk ho hs hp
    exact prime_of_powered_source_with_primitive_input hr hM ho.1 haA ho.2.1 ho.2.2.1
      ho.2.2.2.1 ho.2.2.2.2.1 ho.2.2.2.2.2 hRi hQi hS hD hSupp hs hp (C i)
        ⟨hiJ,hk,hMag⟩
  exact ⟨fixed_cofactor_one_of_eventually_prime hSupp hGrowA (hOrd.mono fun _ hi => hi.1)
    hPrime hSeed,hPrime⟩

end R32AgentNineCandidate

#print axioms R32AgentNineCandidate.mixed_three_exponent
#print axioms R32AgentNineCandidate.square_three_exponent
#print axioms R32AgentNineCandidate.prime_of_powered_source_with_primitive_input
#print axioms R32AgentNineCandidate.small_support_of_roster
#print axioms R32AgentNineCandidate.source_exponents_grow
#print axioms R32AgentNineCandidate.powered_source_family_conclusion
