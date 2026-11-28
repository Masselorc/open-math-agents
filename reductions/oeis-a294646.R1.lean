import OMAStatements.S_oeis_a294646

namespace OMA.R_oeis_a294646_R1

lemma exclude_two (n : ℕ) (hn : 0 < n) : ¬ (2 * 4 ^ n ≡ 1 [MOD 2 * n + 1]) := by
  intro h
  let m := 2*n+1
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by dsimp [m]; omega)
  have hpm : p ∣ m := Nat.minFac_dvd m
  let _ : Fact p.Prime := ⟨hp⟩
  have he : (2 : ZMod p) ^ m = 1 := by
    have hz := (ZMod.natCast_eq_natCast_iff (2 * 4 ^ n) 1 p).2 (h.of_dvd hpm)
    calc
      (2 : ZMod p) ^ m = 2 * 4 ^ n := by
        dsimp [m]
        rw [pow_succ, pow_mul]
        norm_num
        ac_rfl
      _ = 1 := by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hz
  have ha : (2 : ZMod p) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by dsimp [m]; omega)] at he
    exact zero_ne_one he
  have hb : (2 : ZMod p) ≠ 1 := by
    intro hz
    have htwo : (2 : ZMod p) = 1 + 1 := by norm_num
    rw [htwo] at hz
    exact one_ne_zero (add_left_cancel (show 1 + (1 : ZMod p) = 1 + 0 by simpa only [add_zero] using hz))
  have ho : 2 ≤ orderOf (2 : ZMod p) := by
    have hpos := Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one he) (show 0 < m by dsimp [m]; omega)
    have hne : orderOf (2 : ZMod p) ≠ 1 := by
      intro h
      apply hb
      simpa [h] using pow_orderOf_eq_one (2 : ZMod p)
    omega
  have h1 : p ≤ orderOf (2 : ZMod p) :=
    Nat.minFac_le_of_dvd ho (orderOf_dvd_of_pow_eq_one he)
  have h2 : orderOf (2 : ZMod p) ≤ p - 1 :=
    Nat.le_of_dvd (by have := hp.two_le; omega)
      (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha))
  omega

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ (2 * n * 4 ^ n ≡ 1 [MOD 2 * n + 1])

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ ((2 * n - 2) * 4 ^ n ≡ 1 [MOD 2 * n + 1])

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a294646.main := by
  intro excludeMiddle excludeLast n hn
  exact ⟨exclude_two n hn, excludeMiddle n hn, excludeLast n hn⟩

end OMA.R_oeis_a294646_R1
