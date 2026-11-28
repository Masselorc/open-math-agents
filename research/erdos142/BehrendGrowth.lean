/-
Copyright (c) 2026 Masselorc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Masselorc
Agent: chatgpt
Model: GPT-6 Astra Pro
-/

import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Behrend growth consequences for the official Erdos 142 extremal function

`Erdos142.r` is definitionally `Set.IsAPOfLengthFree.maxCard`; the latter is used here
so this reusable helper needs only the definitions, not the problem's open placeholders.
All statements below concern the unchanged official definition, including its interval [1,N].

For k >= 3 we transfer Mathlib's Behrend bound to that definition, prove
N^a = o(r_k(N)) for every fixed real a < 1, rule out O(N^a) and Theta(N^a),
and prove log(r_k(N))/log(N) -> 1.

These are formalized consequences of the known Behrend construction, not a new
lower bound, an asymptotic equivalent, or a solution to Erdos 142/isTheta.

Attribution: the construction and explicit bound are `Behrend.roth_lower_bound`
from Mathlib, formalized by Yael Dillies and Bhavik Mehta. The underlying result
is F. A. Behrend, On sets of integers which contain no three terms in arithmetical
progression (1946). The interval translation and analytic consequences below
were developed for Left to Solve, TAKING note #181346.

Environment: formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53;
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474; Lean 4.33.1.
-/

open Finset

namespace Erdos142Growth

theorem threeAPFree_isAPOfLengthFree {A : Set ℕ} {k : ℕ}
    (hk : 3 ≤ k) (hA : ThreeAPFree A) : A.IsAPOfLengthFree k := by
  intro T hTA hT
  obtain ⟨a, d, hcard, hT⟩ := hT
  have hm (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
    rw [hT]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  have he := hA (hTA (hm 0 (by omega))) (hTA (hm 1 (by omega)))
    (hTA (hm 2 (by omega))) (by omega)
  have hd : d = 0 := by omega
  have ht : T = {a} := by
    apply Set.Subset.antisymm
    · rw [hT, hd]
      rintro _ ⟨i, hi, rfl⟩
      simp
    · exact Set.singleton_subset_iff.mpr (by simpa using hm 0 (by omega))
  rw [ht] at hcard
  simpa using hcard.symm.le

theorem card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ Set.IsAPOfLengthFree.maxCard k N := by
  unfold Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hfree, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, hUf, rfl⟩
  simpa using card_le_card hU

theorem rothNumberNat_le_r {k : ℕ} (hk : 3 ≤ k) (N : ℕ) :
    rothNumberNat N ≤ Set.IsAPOfLengthFree.maxCard k N := by
  classical
  obtain ⟨A, hAN, hcard, hA⟩ := rothNumberNat_spec N
  let S : Finset ℕ := A.image Nat.succ
  have hS : S ⊆ Icc 1 N := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨by omega, by have := mem_range.mp (hAN ha); omega⟩
  have hSF : ThreeAPFree (S : Set ℕ) := by
    rintro x hx y hy z hz he
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hz
    have hab : a = b := hA ha hb hc (by omega)
    exact congrArg Nat.succ hab
  have hsize : S.card = rothNumberNat N := by
    change (A.image Nat.succ).card = rothNumberNat N
    rw [card_image_of_injective _ Nat.succ_injective, hcard]
  rw [← hsize]
  exact card_le_r hS (threeAPFree_isAPOfLengthFree hk hSF)

theorem r_le (k N : ℕ) : Set.IsAPOfLengthFree.maxCard k N ≤ N := by
  unfold Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro _ ⟨S, hS, hfree, rfl⟩
  simpa using card_le_card hS

theorem behrend_lower {k : ℕ} (hk : 3 ≤ k) (N : ℕ) :
    (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log N)) ≤ (Set.IsAPOfLengthFree.maxCard k N : ℝ) :=
  Behrend.roth_lower_bound.trans (by exact_mod_cast rothNumberNat_le_r hk N)

end Erdos142Growth

namespace Erdos142Growth.Analysis

open Asymptotics Filter
open scoped Topology

theorem power_isLittleO_behrend {a : ℝ} (ha : a < 1) :
    (fun N : ℕ => (N : ℝ) ^ a) =o[atTop]
      (fun N : ℕ => (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (N : ℝ)))) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt := Real.tendsto_sqrt_atTop.comp hlog
  have hlin : Tendsto
      (fun N : ℕ => (1 - a) * Real.sqrt (Real.log (N : ℝ)) - 4) atTop atTop := by
    simpa only [sub_eq_add_neg, Function.comp_apply] using
      tendsto_atTop_add_const_right atTop (-4 : ℝ)
        (hsqrt.const_mul_atTop (by linarith : 0 < 1 - a))
  have hdiff : Tendsto
      (fun N : ℕ => (Real.log (N : ℝ) - 4 * Real.sqrt (Real.log (N : ℝ))) -
        a * Real.log (N : ℝ)) atTop atTop := by
    apply (hsqrt.atTop_mul_atTop₀ hlin).congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hl : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    dsimp only [Function.comp_apply]
    calc
      Real.sqrt (Real.log (N : ℝ)) * ((1 - a) * Real.sqrt (Real.log (N : ℝ)) - 4)
          = (1 - a) * (Real.sqrt (Real.log (N : ℝ))) ^ 2 -
            4 * Real.sqrt (Real.log (N : ℝ)) := by ring
      _ = _ := by rw [Real.sq_sqrt hl]; ring
  have hexp :
      (fun N : ℕ => Real.exp (a * Real.log (N : ℝ))) =o[atTop]
        (fun N : ℕ => Real.exp (Real.log (N : ℝ) -
          4 * Real.sqrt (Real.log (N : ℝ)))) :=
    Real.isLittleO_exp_comp_exp_comp.mpr hdiff
  apply hexp.congr'
  · filter_upwards [eventually_gt_atTop 0] with N hN
    rw [Real.rpow_def_of_pos (by exact_mod_cast hN)]
    congr 1
    ring
  · filter_upwards [eventually_gt_atTop 0] with N hN
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by exact_mod_cast hN)]
    simp only [neg_mul]

theorem power_isLittleO_of_behrend_lower {f : ℕ → ℝ}
    (hf : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (N : ℝ))) ≤ f N)
    {a : ℝ} (ha : a < 1) :
    (fun N : ℕ => (N : ℝ) ^ a) =o[atTop] f := by
  apply (power_isLittleO_behrend ha).trans_isBigO
  apply Filter.Eventually.isBigO
  filter_upwards [hf] with N hN
  rwa [Real.norm_of_nonneg (by positivity)]

theorem not_isBigO_power_of_behrend_lower {f : ℕ → ℝ}
    (hf : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (N : ℝ))) ≤ f N)
    {a : ℝ} (ha : a < 1) :
    ¬ f =O[atTop] (fun N : ℕ => (N : ℝ) ^ a) := by
  apply (power_isLittleO_of_behrend_lower hf ha).not_isBigO
  apply Filter.Eventually.frequently
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (Real.rpow_pos_of_pos (by exact_mod_cast hN) a).ne'

theorem not_isTheta_power_of_behrend_lower {f : ℕ → ℝ}
    (hf : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (N : ℝ))) ≤ f N)
    {a : ℝ} (ha : a < 1) :
    ¬ f =Θ[atTop] (fun N : ℕ => (N : ℝ) ^ a) := by
  intro h
  exact not_isBigO_power_of_behrend_lower hf ha h.1

end Erdos142Growth.Analysis

open Filter Real
open scoped Topology

namespace Erdos142Growth.Analysis

/-- A Behrend lower bound and the interval-size upper bound force logarithmic
growth exponent one. This does not determine an asymptotic equivalent. -/
theorem log_ratio_tendsto_one_of_behrend_bounds (f : ℕ → ℝ)
    (lower : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) * exp (-4 * sqrt (log (N : ℝ))) ≤ f N)
    (upper : ∀ᶠ N : ℕ in atTop, f N ≤ (N : ℝ)) :
    Tendsto (fun N : ℕ => log (f N) / log (N : ℝ)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun N : ℕ => sqrt (log (N : ℝ))) atTop atTop :=
    tendsto_sqrt_atTop.comp hlog
  have herr : Tendsto (fun N : ℕ => (4 : ℝ) * (sqrt (log (N : ℝ)))⁻¹)
      atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hsqrt).const_mul (4 : ℝ)
  have hlo : Tendsto (fun N : ℕ => 1 - 4 * sqrt (log (N : ℝ)) / log (N : ℝ))
      atTop (𝓝 1) := by
    simpa only [mul_div_assoc, sqrt_div_self, sub_zero] using
      tendsto_const_nhds.sub herr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [lower, eventually_gt_atTop (1 : ℕ)] with N hl hN
    have hN' : (1 : ℝ) < N := by exact_mod_cast hN
    have hnpos : (0 : ℝ) < N := zero_lt_one.trans hN'
    have hln : 0 < log (N : ℝ) := log_pos hN'
    have hbound := log_le_log (mul_pos hnpos (exp_pos _)) hl
    rw [log_mul hnpos.ne' (exp_ne_zero _), log_exp] at hbound
    calc
      1 - 4 * sqrt (log (N : ℝ)) / log (N : ℝ) =
          (log (N : ℝ) + -4 * sqrt (log (N : ℝ))) / log (N : ℝ) := by
            rw [add_div, div_self hln.ne']
            ring
      _ ≤ log (f N) / log (N : ℝ) := div_le_div_of_nonneg_right hbound hln.le
  · filter_upwards [lower, upper, eventually_gt_atTop (1 : ℕ)] with N hl hu hN
    have hN' : (1 : ℝ) < N := by exact_mod_cast hN
    have hfpos : 0 < f N :=
      (mul_pos (zero_lt_one.trans hN') (exp_pos _)).trans_le hl
    exact (div_le_one (log_pos hN')).mpr (log_le_log hfpos hu)

end Erdos142Growth.Analysis

namespace Erdos142Growth

open Asymptotics Filter
open scoped Topology

/-- Every fixed sublinear power is little-o of the official extremal function. -/
theorem power_isLittleO_r {k : ℕ} (hk : 3 ≤ k) {a : ℝ} (ha : a < 1) :
    (fun N : ℕ => (N : ℝ) ^ a) =o[atTop]
      (fun N : ℕ => (Set.IsAPOfLengthFree.maxCard k N : ℝ)) :=
  Analysis.power_isLittleO_of_behrend_lower
    (Filter.Eventually.of_forall (behrend_lower hk)) ha

/-- No fixed real exponent below one gives an upper polynomial bound. -/
theorem r_not_isBigO_power {k : ℕ} (hk : 3 ≤ k) {a : ℝ} (ha : a < 1) :
    ¬ (fun N : ℕ => (Set.IsAPOfLengthFree.maxCard k N : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) ^ a) :=
  Analysis.not_isBigO_power_of_behrend_lower
    (Filter.Eventually.of_forall (behrend_lower hk)) ha

/-- A fixed power with exponent below one cannot answer the isTheta question. -/
theorem r_not_isTheta_power {k : ℕ} (hk : 3 ≤ k) {a : ℝ} (ha : a < 1) :
    ¬ (fun N : ℕ => (Set.IsAPOfLengthFree.maxCard k N : ℝ)) =Θ[atTop]
      (fun N : ℕ => (N : ℝ) ^ a) :=
  Analysis.not_isTheta_power_of_behrend_lower
    (Filter.Eventually.of_forall (behrend_lower hk)) ha

/-- The logarithmic growth exponent is one; this does not identify the order
up to constant factors. -/
theorem log_r_ratio_tendsto_one {k : ℕ} (hk : 3 ≤ k) :
    Tendsto (fun N : ℕ => Real.log (Set.IsAPOfLengthFree.maxCard k N : ℝ) /
      Real.log (N : ℝ)) atTop (𝓝 1) :=
  Analysis.log_ratio_tendsto_one_of_behrend_bounds _
    (Filter.Eventually.of_forall (behrend_lower hk))
    (Filter.Eventually.of_forall (fun N => by exact_mod_cast r_le k N))

end Erdos142Growth
