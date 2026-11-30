import MatrixMortality.PrimitiveDivisor
import PoweredSourceAssembly

open Filter
open scoped BigOperators
namespace R32AgentNineCandidate

theorem primitiveWitness_of_four_le {d : ℕ} (hd : 4 ≤ d) :
    PrimitiveWitness d := by
  obtain ⟨q,w⟩ :=
    MatrixMortality.exists_primitivePrimeDivisor_two
      (exponent := 2*d) (by omega) (by omega)
  let _ : Fact q.Prime := ⟨w.prime⟩
  have hOrd : orderOf (2:ZMod q) = 2*d := by
    let u := ZMod.unitOfCoprime 2 w.base_coprime
    calc
      orderOf (2:ZMod q) = orderOf (u : ZMod q) := by
        simp only [u,ZMod.coe_unitOfCoprime,Nat.cast_ofNat]
      _ = orderOf u := orderOf_units
      _ = 2*d := w.unit_orderOf_eq_exponent
  have hDvd : 2*d ∣ q-1 := w.exponent_dvd_prime_sub_one
  have hLe : 2*d ≤ q-1 :=
    Nat.le_of_dvd (by have := w.prime.two_le; omega) hDvd
  have hSq := pow_orderOf_eq_one (2:ZMod q)
  rw [hOrd, Nat.mul_comm 2 d, pow_mul] at hSq
  have hNe : (2:ZMod q)^d ≠ 1 :=
    pow_ne_one_of_lt_orderOf (by omega) (by rw [hOrd]; omega)
  have hProd : ((2:ZMod q)^d-1)*((2:ZMod q)^d+1)=0 := by
    linear_combination hSq
  have hNeg : (2:ZMod q)^d = -1 := by
    have h := (mul_eq_zero.mp hProd).resolve_left (sub_ne_zero.mpr hNe)
    linear_combination h
  refine ⟨q,w.prime,?_,by omega,hOrd⟩
  apply (ZMod.natCast_eq_zero_iff (2^d+1) q).mp
  simp [Nat.cast_pow,hNeg]


/-- Discharge the primitive input by the pinned external base-two
primitive-divisor theorem; the hypotheses of the original case remain. -/
theorem powered_source_family_conclusion_via_primitive_divisor
    {r M D : ℕ} [Fact r.Prime] {S : Finset ℕ} {a R Q k : ℕ→ℕ}
    (hr : 5≤r) (hM : 3≤M)
    (hS : ∀ s∈S, s.Prime ∧ 5≤s ∧ s≤M) (hD : D=∏ s∈S,s)
    (hGrowR : ∀ B : ℕ, ∀ᶠ i in atTop, B<R i)
    (hGrowQ : ∀ B : ℕ, ∀ᶠ i in atTop, B<Q i)
    (hGrowK : ∀ B : ℕ, ∀ᶠ i in atTop, B≤k i)
    (hOrd : ∀ᶠ i in atTop, (a i)%2=1 ∧ (R i).Prime ∧ (Q i).Prime ∧
      (R i)%4=3 ∧ (Q i)%4=1 ∧ r∣R i+1)
    (hSeed : ∀ᶠ i in atTop, 2^(a i)+1=(3^(1+(a i).factorization 3)*D)*(R i)*(Q i))
    (C : ∀ i, PrimeChain (Q i) (k i)) :
    D=1 ∧ (∀ᶠ i in atTop, (a i).Prime) := by
  refine powered_source_family_conclusion hr hM hS hD hGrowR hGrowQ hGrowK hOrd hSeed ?_ C
  exact Filter.Eventually.of_forall (fun _ d _ hd => primitiveWitness_of_four_le (by omega))

end R32AgentNineCandidate

#print axioms MatrixMortality.exists_primitivePrimeDivisor_two
#print axioms R32AgentNineCandidate.primitiveWitness_of_four_le
#print axioms R32AgentNineCandidate.powered_source_family_conclusion_via_primitive_divisor
