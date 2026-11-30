import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity


namespace R32AgentNineCandidate

/-- A positive natural label below the modulus is nonzero in ZMod. -/
theorem cast_small_ne_zero {p x : ℕ} (hx : 0 < x) (hxp : x < p) :
    (x : ZMod p) ≠ 0 := by
  intro h
  exact (not_le_of_gt hxp) (Nat.le_of_dvd hx ((ZMod.natCast_eq_zero_iff x p).mp h))

theorem neg_one_pow_of_odd_mod {A : Type*} [Ring A] {n : ℕ} (hn : n%2 = 1) :
    (-1 : A)^n = -1 := by
  have he : n = 2*(n/2)+1 := by omega
  conv_lhs => rw [he, pow_succ, pow_mul]
  simp

/-- At an odd exponent yielding −1, the half-order is odd, divides
that exponent, and itself yields −1. This candidate does not
presume the half-order equation as an input. -/
theorem half_order_of_odd_neg_one {r n : ℕ} [Fact r.Prime] (hr : 5 ≤ r)
    (hn : n%2 = 1) (h : (2 : ZMod r)^n = -1) :
    ∃ d u : ℕ, orderOf (2 : ZMod r) = 2*d ∧ n = d*u ∧
      d%2 = 1 ∧ u%2 = 1 ∧ 3 ≤ d ∧ (2 : ZMod r)^d = -1 := by
  let o := orderOf (2 : ZMod r)
  have h₂ : (2 : ZMod r) ≠ 0 := cast_small_ne_zero (x := 2) (by decide) (by omega)
  have h₃ : (3 : ZMod r) ≠ 0 := cast_small_ne_zero (x := 3) (by decide) (by omega)
  have hDiff : (-1 : ZMod r) ≠ 1 := by
    intro hE
    apply h₂
    linear_combination -hE
  have hNot : ¬o ∣ n := by
    intro hd
    have hOne : (2 : ZMod r)^n = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    exact hDiff (h.symm.trans hOne)
  have hMult : o ∣ n*2 := orderOf_dvd_of_pow_eq_one (by rw [pow_mul,h]; norm_num)
  obtain ⟨u,hu⟩ := hMult
  have hoEven : o%2 = 0 := by
    by_contra hO
    have hoOdd : o%2 = 1 := by omega
    have hUE : u%2 = 0 := by
      have hm := congrArg (fun a : ℕ => a%2) hu
      change (n*2)%2 = (o*u)%2 at hm
      rw [Nat.mul_mod o u, hoOdd, one_mul, Nat.mod_mod] at hm
      omega
    apply hNot
    refine ⟨u/2, ?_⟩
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < (2 : ℕ))
    calc
      n*2 = o*u := hu
      _ = o*(2*(u/2)) := congrArg (o*·) (by omega)
      _ = (o*(u/2))*2 := by ring
  let d := o/2
  have ho : o = 2*d := by dsimp [d]; omega
  have hnu : n = d*u := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < (2 : ℕ))
    calc
      n*2 = o*u := hu
      _ = (d*u)*2 := by rw [ho]; ring
  have hPar : 1 = (d%2 * (u%2))%2 := by
    have hMod := (congrArg (fun z : ℕ => z%2) hnu).trans (Nat.mul_mod d u 2)
    simpa only [hn] using hMod
  have hd : d%2 = 1 := by
    by_contra hh
    have hz : d%2 = 0 := by omega
    rw [hz] at hPar
    simp at hPar
  have huOdd : u%2 = 1 := by
    by_contra hh
    have hz : u%2 = 0 := by omega
    rw [hz] at hPar
    simp at hPar
  have hSq : ((2 : ZMod r)^d)^2 = 1 := by
    have hP := pow_orderOf_eq_one (2 : ZMod r)
    change (2 : ZMod r)^o = 1 at hP
    rw [ho, mul_comm 2 d, pow_mul] at hP
    exact hP
  have hDnot : (2 : ZMod r)^d ≠ 1 := by
    apply pow_ne_one_of_lt_orderOf (by omega)
    change d < o
    omega
  have hDneg : (2 : ZMod r)^d = -1 := by
    have hp : ((2 : ZMod r)^d-1)*((2 : ZMod r)^d+1)=0 := by
      linear_combination hSq
    have hs := (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hDnot)
    linear_combination hs
  have hDlarge : 3 ≤ d := by
    by_contra hh
    have hd1 : d=1 := by omega
    rw [hd1,pow_one] at hDneg
    apply h₃
    linear_combination hDneg
  exact ⟨d,u,ho,hnu,hd,huOdd,hDlarge,hDneg⟩

end R32AgentNineCandidate

#print axioms R32AgentNineCandidate.cast_small_ne_zero
#print axioms R32AgentNineCandidate.neg_one_pow_of_odd_mod
#print axioms R32AgentNineCandidate.half_order_of_odd_neg_one
