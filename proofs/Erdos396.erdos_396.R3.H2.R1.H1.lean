import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1

-- Step Erdos396.erdos_396.R3.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R1
-- Credit: @masselorc
-- H1 := ∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 → L ≤ ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1.H1 := by
  intro p n L hp hn hdiv
  have hsub : Finset.Ico 1 (L + 1) ⊆
      (Finset.Ico 1 (2 * n + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    obtain ⟨hj1, hjL⟩ := hj
    have hjle : j ≤ L := by omega
    have hp2 : 2 ≤ p := hp.two_le
    have hpow_le_pL : p ^ j ≤ p ^ L := Nat.pow_le_pow_right hp.pos hjle
    have hpL_le : p ^ L ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hdiv
    have h2j_le_pj : 2 ^ j ≤ p ^ j := Nat.pow_le_pow_left hp2 j
    have hj_lt_2j : j < 2 ^ j := Nat.lt_two_pow_self
    have hj_lt : j < 2 * n + 1 := by omega
    have hdiv_j : p ^ j ∣ n + 1 := (Nat.pow_dvd_pow p hjle).trans hdiv
    have hpj_ge2 : 2 ≤ p ^ j := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
        _ ≤ p ^ j := h2j_le_pj
    obtain ⟨q, hq⟩ := hdiv_j
    have hq_pos : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | hpos
      · simp at hq
      · exact hpos
    have hn_eq : n = p ^ j * (q - 1) + (p ^ j - 1) := by
      have h1 : p ^ j * q = p ^ j * (q - 1) + p ^ j := by
        calc p ^ j * q = p ^ j * (q - 1 + 1) := by rw [Nat.sub_add_cancel hq_pos]
          _ = p ^ j * (q - 1) + p ^ j := by rw [Nat.mul_add, mul_one]
      omega
    have hmod : n % p ^ j = p ^ j - 1 := by
      rw [hn_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hj1, hj_lt⟩, by omega⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hcard
  omega
