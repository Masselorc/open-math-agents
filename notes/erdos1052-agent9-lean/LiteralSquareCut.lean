import HalfOrder

namespace R32AgentNineCandidate

/-- Actual labels and gaps, with one extra height slot not required
after the terminal index k. -/
structure PrimeChain (Q k : ℕ) where
  label : ℕ → ℕ
  gap : ℕ → ℕ
  first : label 0 = Q
  label_prime : ∀ i, i ≤ k → (label i).Prime
  gap_pos : ∀ i, i < k → 0 < gap i
  edge : ∀ i, i < k → label i + 1 = 2^(gap i) * label (i+1)

/-- The literal quadratic quotient has dyadic residue one. -/
theorem square_quotient_one_mod {L Q : ℕ} (hL : 0 < L) (hQ₀ : 0 < Q)
    (hQ : (2^L+1)*Q=2^(L^2)+1) :
    ∃ K : ℕ, Q = 1+2^L*K := by
  let x := (2:ℕ)^L
  have hSquare : (2:ℕ)^(L^2)=x^L := by
    dsimp [x]
    rw [pow_two, pow_mul]
  have hxF : x ∣ x^L := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 1≤L by omega)
    refine ⟨x^j, ?_⟩
    conv_lhs => rw [hj,pow_add,pow_one]
  have hOne : 1 ≡ x+1 [MOD x] := (Nat.modEq_iff_dvd' (Nat.le_add_left 1 x)).2 (by simp)
  have hPow : 1 ≡ x^L+1 [MOD x] := by
    apply (Nat.modEq_iff_dvd' (by omega)).2
    simpa only [Nat.add_sub_cancel] using hxF
  have hQm : (x+1)*Q=x^L+1 := by simpa only [x,hSquare] using hQ
  have hd : x ∣ Q-1 := Nat.ModEq.dvd' <| by
    calc
      1 ≡ x^L+1 [MOD x] := hPow
      _ ≡ (x+1)*Q [MOD x] := by rw [hQm]
      _ ≡ Q [MOD x] := by simpa only [one_mul] using (hOne.mul_right Q).symm
  obtain ⟨K,hK⟩ := hd
  exact ⟨K,by change Q=1+x*K; omega⟩

/-- Whenever the dyadic lower term remains even, the real next
child can't use a gap of two or more. -/
theorem chain_unit_prefix {Q k L K : ℕ} (C : PrimeChain Q k)
    (hQ : Q=1+2^L*K) :
    ∀ i, i≤k → i<L → C.label i=1+2^(L-i)*K := by
  intro i
  induction i with
  | zero =>
      intro _ _
      simpa only [Nat.sub_zero,C.first] using hQ
  | succ i ih =>
      intro hik hiL
      have hip : i<k := by omega
      have hPrev := ih (by omega) (by omega)
      have hExp : L-i=(L-(i+1))+1 := by omega
      have hPow : (2:ℕ)^(L-i)=2*2^(L-(i+1)) := by
        rw [hExp,pow_succ']
      let B : ℕ := 2^(L-(i+1))*K
      have hSame : C.label i+1=2*(1+B) := by rw [hPrev,hPow]; dsimp [B]; ring
      have hB : 2∣B := by
        have hTwo : (2:ℕ)^1 ∣ 2^(L-(i+1)) := pow_dvd_pow _ (by omega)
        simpa only [pow_one,B] using dvd_mul_of_dvd_left hTwo K
      have hGap1 : C.gap i=1 := by
        have hPos := C.gap_pos _ hip
        by_contra hh
        have hPow4 : (2:ℕ)^2∣2^(C.gap i) := pow_dvd_pow _ (by omega)
        have hFour : 4∣C.label i+1 := by
          rw [C.edge _ hip]
          exact dvd_mul_of_dvd_left hPow4 _
        obtain ⟨q,hq⟩ := hFour
        obtain ⟨u,hu⟩ := hB
        omega
      have hx := C.edge _ hip
      rw [hGap1,pow_one] at hx
      change C.label (i+1)=1+B
      omega

theorem chain_unit_scale {Q k L K i : ℕ} (C : PrimeChain Q k)
    (hQ : Q=1+2^L*K) (hik : i≤k) (hiL : i<L) :
    2^i*C.label i+1=Q+2^i := by
  have hPow : (2:ℕ)^i * 2^(L-i) = 2^L := by
    rw [←pow_add,Nat.add_sub_of_le hiL.le]
  rw [chain_unit_prefix C hQ _ hik hiL,hQ, mul_add, mul_one, ←mul_assoc, hPow]
  ac_rfl

/-- Classical fixed-payer congruence, from the literal lower root
and the exact square quotient. -/
theorem quotient_mod_fixed_supplier {r L R Q : ℕ} [Fact r.Prime]
    (hr : 5≤r) (hL : 3≤L) (hOdd : L%2=1)
    (hR : 3*R=2^L+1) (hQ : (2^L+1)*Q=2^(L^2)+1) (hPay : r∣R+1) :
    ∃ d : ℕ, orderOf (2:ZMod r)=2*d ∧ 3≤d ∧
      (2:ZMod r)^d = -1 ∧ (Q:ZMod r)=5 := by
  have hTwo : (2:ZMod r)≠0 := cast_small_ne_zero (x := 2) (by decide) (by omega)
  have hThree : (3:ZMod r)≠0 := cast_small_ne_zero (x := 3) (by decide) (by omega)
  have hRZ : 3*(R:ZMod r) = (2:ZMod r)^L+1 := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using
      congrArg (fun n : ℕ => (n:ZMod r)) hR
  have hPayZ := (ZMod.natCast_eq_zero_iff (R+1) r).mpr hPay
  simp only [Nat.cast_add,Nat.cast_one] at hPayZ
  have hExp : (L-2)+2=L := by omega
  have hPow : (2:ZMod r)^(L-2)*4=(2:ZMod r)^L := by
    conv_rhs => rw [← hExp, pow_add]
    norm_num
  have hNeg : (2:ZMod r)^(L-2)=-1 := by
    apply (mul_left_cancel₀ (pow_ne_zero 2 hTwo))
    have hFour : (2:ZMod r)^2=4 := by norm_num
    rw [hFour]
    linear_combination hPow - hRZ + 3*hPayZ
  obtain ⟨d,u,hOrd,hDU,hdOdd,huOdd,hd,hDNeg⟩ :=
    half_order_of_odd_neg_one hr (by omega : (L-2)%2=1) hNeg
  have hLexp : L=2+d*u := by omega
  have hLsq : L^2=4+d*(4*u+d*u*u) := by rw [hLexp]; ring
  have hTermOdd : (4*u+d*u*u)%2=1 := by
    rw [Nat.add_mod, Nat.mul_mod (d*u) u, Nat.mul_mod d u, hdOdd, huOdd]
    have huEven : (4*u)%2=0 := by omega
    rw [huEven]
  have hA : (2:ZMod r)^L = -4 := by
    rw [hLexp,pow_add,pow_mul,hDNeg,neg_one_pow_of_odd_mod huOdd]
    norm_num
  have hB : (2:ZMod r)^(L^2) = -16 := by
    rw [hLsq,pow_add,pow_mul,hDNeg,neg_one_pow_of_odd_mod hTermOdd]
    norm_num
  have hQZ : ((2:ZMod r)^L+1)*(Q:ZMod r)=(2:ZMod r)^(L^2)+1 := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using
      congrArg (fun n : ℕ => (n:ZMod r)) hQ
  rw [hA,hB] at hQZ
  refine ⟨d,hOrd,hd,hDNeg,?_⟩
  apply mul_left_cancel₀ hThree
  linear_combination -hQZ

/-- The explicit large-index square exclusion. The threshold is
fixed in r through the half-order, not chosen separately per label. -/
theorem literal_square_cut_impossible {r L R Q k : ℕ} [Fact r.Prime]
    (hr : 5≤r) (hL : 3≤L) (hOdd : L%2=1)
    (hR : 3*R=2^L+1) (hQ : (2^L+1)*Q=2^(L^2)+1) (hPay : r∣R+1)
    (C : PrimeChain Q k) (hQ₀ : 0<Q)
    (hEnough : let j := orderOf (2:ZMod r)/2+2; j<L ∧ j≤k ∧ 2^j*r<Q) :
    False := by
  obtain ⟨d,hOrd,_,hD,hQmod⟩ := quotient_mod_fixed_supplier hr hL hOdd hR hQ hPay
  have hHalf : orderOf (2:ZMod r)/2=d := by rw [hOrd]; omega
  simp only [hHalf] at hEnough
  obtain ⟨hiL,hik,hBig⟩ := hEnough
  obtain ⟨K,hK⟩ := square_quotient_one_mod (by omega) hQ₀ hQ
  have hScale := chain_unit_scale C hK hik hiL
  have hPower : (2:ZMod r)^(d+2) = -4 := by rw [pow_add,hD]; norm_num
  have hScaleZ : (2:ZMod r)^(d+2)*(C.label (d+2):ZMod r)+1=
      (Q:ZMod r)+(2:ZMod r)^(d+2) := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using
      congrArg (fun n : ℕ => (n:ZMod r)) hScale
  have hLabelZero : (C.label (d+2):ZMod r)=0 := by
    have hNZ : (2:ZMod r)^(d+2)≠0 := pow_ne_zero _ (cast_small_ne_zero (x := 2) (by decide) (by omega))
    have hMul := hScaleZ
    have hProd0 : (2:ZMod r)^(d+2)*(C.label (d+2):ZMod r)=0 := by
      linear_combination hMul + hQmod + hPower
    exact (mul_eq_zero.mp hProd0).resolve_left hNZ
  have hRD := (ZMod.natCast_eq_zero_iff (C.label (d+2)) r).mp hLabelZero
  have hRPrime : r.Prime := Fact.out
  have hEq := (Nat.prime_dvd_prime_iff_eq hRPrime (C.label_prime _ hik)).mp hRD
  rw [←hEq] at hScale
  have hPos : 0 < (2 : ℕ)^(d+2) := by positivity
  omega

end R32AgentNineCandidate

#print axioms R32AgentNineCandidate.square_quotient_one_mod
#print axioms R32AgentNineCandidate.chain_unit_prefix
#print axioms R32AgentNineCandidate.chain_unit_scale
#print axioms R32AgentNineCandidate.quotient_mod_fixed_supplier
#print axioms R32AgentNineCandidate.literal_square_cut_impossible
