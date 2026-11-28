import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-
Finite four-term progression counting via the real Gowers cube.
Formalization: Masselorc, with ChatGPT (GPT-6 Astra Pro), 28 November 2026.

This proves a known generalized von Neumann inequality and an explicit
sufficient uniformity criterion for more than p ordered four-term progressions.
It does not establish the all-length quantitative density estimate of the
assigned Erdős 142 step.
-/



open Finset

namespace OMA142Box

lemma bounded_mul {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul hx hy (abs_nonneg _) (by positivity)).trans_eq (one_mul _)

lemma bounded_weight_cs {I : Type*} [Fintype I] (w f : I → ℝ)
    (hw : ∀ i, |w i| ≤ 1) :
    (∑ i, w i * f i) ^ 2 ≤ (Fintype.card I : ℝ) * ∑ i, (f i) ^ 2 := by
  have hsum : (∑ i, (w i) ^ 2) ≤ (Fintype.card I : ℝ) := by
    calc
      (∑ i, (w i) ^ 2) ≤ ∑ _i : I, (1 : ℝ) :=
        sum_le_sum (fun i _ => (sq_le_one_iff_abs_le_one _).mpr (hw i))
      _ = _ := by simp
  exact (sum_mul_sq_le_sq_mul_sq univ w f).trans
    (mul_le_mul_of_nonneg_right hsum (sum_nonneg fun i _ => sq_nonneg (f i)))

lemma sum_square {I : Type*} [Fintype I] (f : I → ℝ) :
    (∑ i, f i) ^ 2 = ∑ i, ∑ j, f i * f j := by
  simp only [pow_two, sum_mul, mul_sum]
  exact sum_comm

lemma sum_three_rotate {G : Type*} [Fintype G] (f : G → G → G → ℝ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
  calc
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ a, ∑ c, ∑ b, f a b c := by
      apply sum_congr rfl
      intro a _
      exact sum_comm
    _ = _ := sum_comm

lemma sum_four_permute {G : Type*} [Fintype G] (f : G → G → G → G → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ b, ∑ a, f a b c d := by
  rw [sum_three_rotate]
  apply sum_congr rfl
  intro c _
  rw [sum_three_rotate]
  apply sum_congr rfl
  intro d _
  exact sum_comm

lemma bounded_weight_cs_two {G : Type*} [Fintype G] (w f : G → G → ℝ)
    (hw : ∀ a b, |w a b| ≤ 1) :
    (∑ a, ∑ b, w a b * f a b) ^ 2 ≤
      (Fintype.card G : ℝ) ^ 2 * ∑ a, ∑ b, (f a b) ^ 2 := by
  have h := bounded_weight_cs (I := G × G)
    (fun p => w p.1 p.2) (fun p => f p.1 p.2) (fun p => hw p.1 p.2)
  simpa only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, pow_two] using h

lemma bounded_weight_cs_three {G : Type*} [Fintype G] (w f : G → G → G → ℝ)
    (hw : ∀ a b c, |w a b c| ≤ 1) :
    (∑ a, ∑ b, ∑ c, w a b c * f a b c) ^ 2 ≤
      (Fintype.card G : ℝ) ^ 3 * ∑ a, ∑ b, ∑ c, (f a b c) ^ 2 := by
  have h := bounded_weight_cs (I := G × G × G)
    (fun p => w p.1 p.2.1 p.2.2) (fun p => f p.1 p.2.1 p.2.2)
    (fun p => hw p.1 p.2.1 p.2.2)
  simpa only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, pow_succ,
    pow_zero, mul_one, one_mul, mul_assoc] using h

lemma bounded_weight_cs_four {G : Type*} [Fintype G]
    (w f : G → G → G → G → ℝ) (hw : ∀ a b c d, |w a b c d| ≤ 1) :
    (∑ a, ∑ b, ∑ c, ∑ d, w a b c d * f a b c d) ^ 2 ≤
      (Fintype.card G : ℝ) ^ 4 * ∑ a, ∑ b, ∑ c, ∑ d, (f a b c d) ^ 2 := by
  have h := bounded_weight_cs (I := G × G × G × G)
    (fun p => w p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun p => f p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun p => hw p.1 p.2.1 p.2.2.1 p.2.2.2)
  simpa only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, pow_succ,
    pow_zero, mul_one, one_mul, mul_assoc] using h

lemma cs_chain {s t u v n : ℝ} (_hn : 0 ≤ n)
    (h1 : s ^ 2 ≤ n ^ 2 * t) (h2 : t ^ 2 ≤ n ^ 3 * u)
    (h3 : u ^ 2 ≤ n ^ 4 * v) : s ^ 8 ≤ n ^ 18 * v := by
  have h1n : 0 ≤ n ^ 2 * t := (sq_nonneg s).trans h1
  have h2n : 0 ≤ n ^ 3 * u := (sq_nonneg t).trans h2
  have h12 : s ^ 4 ≤ n ^ 7 * u := by
    calc
      s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ ≤ (n ^ 2 * t) ^ 2 := pow_le_pow_left₀ (sq_nonneg s) h1 2
      _ = n ^ 4 * t ^ 2 := by ring
      _ ≤ n ^ 4 * (n ^ 3 * u) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = n ^ 7 * u := by ring
  have h12n : 0 ≤ n ^ 7 * u := (by positivity : 0 ≤ s ^ 4).trans h12
  calc
    s ^ 8 = (s ^ 4) ^ 2 := by ring
    _ ≤ (n ^ 7 * u) ^ 2 := pow_le_pow_left₀ (by positivity) h12 2
    _ = n ^ 14 * u ^ 2 := by ring
    _ ≤ n ^ 14 * (n ^ 4 * v) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = n ^ 18 * v := by ring

set_option maxHeartbeats 800000 in
lemma box_cs {G : Type*} [Fintype G]
    (F : G → G → G → ℝ) (g1 g2 g3 : G → G → ℝ)
    (h1 : ∀ b c, |g1 b c| ≤ 1) (h2 : ∀ a c, |g2 a c| ≤ 1)
    (h3 : ∀ a b, |g3 a b| ≤ 1) :
    (∑ a, ∑ b, ∑ c, F a b c * g1 b c * g2 a c * g3 a b) ^ 8 ≤
      (Fintype.card G : ℝ) ^ 18 *
        ∑ a, ∑ a', ∑ b, ∑ b', ∑ c, ∑ c',
          F a b c * F a' b c * F a b' c * F a' b' c *
          F a b c' * F a' b c' * F a b' c' * F a' b' c' := by
  let T1 : ℝ := ∑ b, ∑ c, (∑ a, F a b c * g2 a c * g3 a b) ^ 2
  let T2 : ℝ := ∑ a, ∑ a', ∑ c,
    (∑ b, F a b c * F a' b c * g3 a b * g3 a' b) ^ 2
  let T3 : ℝ := ∑ a, ∑ a', ∑ b, ∑ b',
    (∑ c, F a b c * F a' b c * F a b' c * F a' b' c) ^ 2
  have hs :
      (∑ a, ∑ b, ∑ c, F a b c * g1 b c * g2 a c * g3 a b) =
        ∑ b, ∑ c, g1 b c * ∑ a, F a b c * g2 a c * g3 a b := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    rw [sum_comm]
    apply sum_congr rfl
    intro c _
    apply sum_congr rfl
    intro a _
    ring
  have hc1 :
      (∑ a, ∑ b, ∑ c, F a b c * g1 b c * g2 a c * g3 a b) ^ 2 ≤
        (Fintype.card G : ℝ) ^ 2 * T1 := by
    rw [hs]
    exact bounded_weight_cs_two g1 (fun b c => ∑ a, F a b c * g2 a c * g3 a b) h1
  have ht1 : T1 = ∑ a, ∑ a', ∑ c,
      (g2 a c * g2 a' c) * ∑ b, F a b c * F a' b c * g3 a b * g3 a' b := by
    dsimp [T1]
    simp only [sum_square, mul_sum]
    rw [sum_four_permute]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro a' _
    apply sum_congr rfl
    intro c _
    apply sum_congr rfl
    intro b _
    ring
  have hc2 : T1 ^ 2 ≤ (Fintype.card G : ℝ) ^ 3 * T2 := by
    rw [ht1]
    exact bounded_weight_cs_three
      (fun a a' c => g2 a c * g2 a' c)
      (fun a a' c => ∑ b, F a b c * F a' b c * g3 a b * g3 a' b)
      (fun a a' c => bounded_mul (h2 a c) (h2 a' c))
  have ht2 : T2 = ∑ a, ∑ a', ∑ b, ∑ b',
      (g3 a b * g3 a' b * g3 a b' * g3 a' b') *
        ∑ c, F a b c * F a' b c * F a b' c * F a' b' c := by
    dsimp [T2]
    simp only [sum_square, mul_sum]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro a' _
    rw [sum_three_rotate, sum_three_rotate]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro b' _
    apply sum_congr rfl
    intro c _
    ring
  have hc3 : T2 ^ 2 ≤ (Fintype.card G : ℝ) ^ 4 * T3 := by
    rw [ht2]
    exact bounded_weight_cs_four
      (fun a a' b b' => g3 a b * g3 a' b * g3 a b' * g3 a' b')
      (fun a a' b b' => ∑ c, F a b c * F a' b c * F a b' c * F a' b' c)
      (fun a a' b b' => bounded_mul (bounded_mul (bounded_mul (h3 a b) (h3 a' b))
        (h3 a b')) (h3 a' b'))
  have hc := cs_chain (by positivity : (0 : ℝ) ≤ Fintype.card G) hc1 hc2 hc3
  convert hc using 1
  dsimp [T3]
  simp only [sum_square]
  congr 1
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro a' _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro b' _
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro c' _
  ring

end OMA142Box


open Finset

namespace OMA142Transforms

lemma triple_ap_sum (p : ℕ) [Fact p.Prime]
    (f₀ f₁ f₂ f₃ : ZMod p → ℝ) :
    (∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
      f₀ (a + 2 * b + 3 * c) * f₁ (b + 2 * c) *
        f₂ (-a + c) * f₃ (-2 * a - b)) =
      (p : ℝ) * ∑ x : ZMod p, ∑ d : ZMod p,
        f₀ x * f₁ (x + d) * f₂ (x + 2 * d) * f₃ (x + 3 * d) := by
  classical
  let e : (ZMod p × ZMod p × ZMod p) ≃ (ZMod p × ZMod p × ZMod p) :=
    { toFun := fun z => (z.1 + 2 * z.2.1 + 3 * z.2.2, -z.1 - z.2.1 - z.2.2, z.2.2)
      invFun := fun z => (-z.1 - 2 * z.2.1 + z.2.2, z.1 + z.2.1 - 2 * z.2.2, z.2.2)
      left_inv := by
        rintro ⟨a, b, c⟩
        apply Prod.ext
        · dsimp
          ring
        · apply Prod.ext
          · dsimp
            ring
          · rfl
      right_inv := by
        rintro ⟨x, d, c⟩
        apply Prod.ext
        · dsimp
          ring
        · apply Prod.ext
          · dsimp
            ring
          · rfl }
  have h := Fintype.sum_equiv e
    (fun z => f₀ (z.1 + 2 * z.2.1 + 3 * z.2.2) * f₁ (z.2.1 + 2 * z.2.2) *
      f₂ (-z.1 + z.2.2) * f₃ (-2 * z.1 - z.2.1))
    (fun z => f₀ z.1 * f₁ (z.1 + z.2.1) * f₂ (z.1 + 2 * z.2.1) *
      f₃ (z.1 + 3 * z.2.1)) (by
        rintro ⟨a, b, c⟩
        dsimp [e]
        congr 1
        · congr 1
          · congr 1
            congr 1
            ring
          · congr 1
            ring
        · congr 1
          ring)
  simpa only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul, ← Finset.mul_sum] using h

lemma cube_sum_linear (p : ℕ) [Fact p.Prime] (u v : ZMod p)
    (hu : u ≠ 0) (hv : v ≠ 0) (f : ZMod p → ℝ) :
    (∑ a : ZMod p, ∑ a' : ZMod p, ∑ b : ZMod p, ∑ b' : ZMod p,
      ∑ c : ZMod p, ∑ c' : ZMod p,
        f (a + u * b + v * c) * f (a' + u * b + v * c) *
        f (a + u * b' + v * c) * f (a' + u * b' + v * c) *
        f (a + u * b + v * c') * f (a' + u * b + v * c') *
        f (a + u * b' + v * c') * f (a' + u * b' + v * c')) =
      (p : ℝ) ^ 2 * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) *
        f (x + h₁ + h₂ + h₃) := by
  classical
  let e : (ZMod p × ZMod p × ZMod p × ZMod p × ZMod p × ZMod p) ≃
      (ZMod p × ZMod p × ZMod p × ZMod p × ZMod p × ZMod p) :=
    { toFun := fun ⟨a, a', b, b', c, c'⟩ =>
        (a + u * b + v * c, a' - a, u * (b' - b), v * (c' - c), b, c)
      invFun := fun ⟨x, h₁, h₂, h₃, b, c⟩ =>
        (x - u * b - v * c, x - u * b - v * c + h₁,
          b, b + h₂ / u, c, c + h₃ / v)
      left_inv := by
        rintro ⟨a, a', b, b', c, c'⟩
        dsimp
        simp only [mul_div_cancel_left₀ _ hu, mul_div_cancel_left₀ _ hv]
        ext <;> ring
      right_inv := by
        rintro ⟨x, h₁, h₂, h₃, b, c⟩
        dsimp
        simp only [add_sub_cancel_left, mul_div_cancel₀ _ hu, mul_div_cancel₀ _ hv]
        ext <;> ring }
  have h := Fintype.sum_equiv e
    (fun ⟨a, a', b, b', c, c'⟩ =>
      f (a + u * b + v * c) * f (a' + u * b + v * c) *
      f (a + u * b' + v * c) * f (a' + u * b' + v * c) *
      f (a + u * b + v * c') * f (a' + u * b + v * c') *
      f (a + u * b' + v * c') * f (a' + u * b' + v * c'))
    (fun ⟨x, h₁, h₂, h₃, _, _⟩ =>
      f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
      f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) *
      f (x + h₁ + h₂ + h₃)) (by
        rintro ⟨a, a', b, b', c, c'⟩
        dsimp [e]
        repeat' apply congrArg₂ (fun x y : ℝ => x * y)
        all_goals
          apply congrArg f
          ring)
  simpa only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, ZMod.card, Nat.cast_mul, nsmul_eq_mul,
    ← Finset.mul_sum, pow_two] using h

lemma cube_sum (p : ℕ) [Fact p.Prime] (hp : 3 < p) (f : ZMod p → ℝ) :
    (∑ a : ZMod p, ∑ a' : ZMod p, ∑ b : ZMod p, ∑ b' : ZMod p,
      ∑ c : ZMod p, ∑ c' : ZMod p,
        f (a + 2 * b + 3 * c) * f (a' + 2 * b + 3 * c) *
        f (a + 2 * b' + 3 * c) * f (a' + 2 * b' + 3 * c) *
        f (a + 2 * b + 3 * c') * f (a' + 2 * b + 3 * c') *
        f (a + 2 * b' + 3 * c') * f (a' + 2 * b' + 3 * c')) =
      (p : ℝ) ^ 2 * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) *
        f (x + h₁ + h₂ + h₃) := by
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hl : p ≤ 2 := Nat.le_of_dvd (by decide) hd
    exact (not_le_of_gt hp) (hl.trans (by decide))
  have hthree : (3 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h
    exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) hd)
  exact cube_sum_linear p 2 3 htwo hthree f

end OMA142Transforms

namespace OMA142VN

lemma four_ap_cube_bound (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (f₀ f₁ f₂ f₃ : ZMod p → ℝ)
    (h₁ : ∀ x, |f₁ x| ≤ 1) (h₂ : ∀ x, |f₂ x| ≤ 1)
    (h₃ : ∀ x, |f₃ x| ≤ 1) :
    (∑ x : ZMod p, ∑ d : ZMod p,
      f₀ x * f₁ (x + d) * f₂ (x + 2 * d) * f₃ (x + 3 * d)) ^ 8 ≤
      (p : ℝ) ^ 12 *
        ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          f₀ x * f₀ (x + h₁) * f₀ (x + h₂) * f₀ (x + h₁ + h₂) *
          f₀ (x + h₃) * f₀ (x + h₁ + h₃) * f₀ (x + h₂ + h₃) *
          f₀ (x + h₁ + h₂ + h₃) := by
  let L : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
    f₀ x * f₁ (x + d) * f₂ (x + 2 * d) * f₃ (x + 3 * d)
  let U : ℝ := ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
    f₀ x * f₀ (x + h₁) * f₀ (x + h₂) * f₀ (x + h₁ + h₂) *
    f₀ (x + h₃) * f₀ (x + h₁ + h₃) * f₀ (x + h₂ + h₃) *
    f₀ (x + h₁ + h₂ + h₃)
  change L ^ 8 ≤ (p : ℝ) ^ 12 * U
  have hb := OMA142Box.box_cs
    (fun a b c : ZMod p => f₀ (a + 2 * b + 3 * c))
    (fun b c : ZMod p => f₁ (b + 2 * c))
    (fun a c : ZMod p => f₂ (-a + c))
    (fun a b : ZMod p => f₃ (-2 * a - b))
    (fun b c => h₁ _) (fun a c => h₂ _) (fun a b => h₃ _)
  simp only [ZMod.card] at hb
  rw [OMA142Transforms.triple_ap_sum p f₀ f₁ f₂ f₃,
    OMA142Transforms.cube_sum p hp f₀] at hb
  change ((p : ℝ) * L) ^ 8 ≤ (p : ℝ) ^ 18 * ((p : ℝ) ^ 2 * U) at hb
  have hp0 : (0 : ℝ) < p := by
    exact_mod_cast (Fact.out : p.Prime).pos
  refine le_of_mul_le_mul_left (a := (p : ℝ) ^ 8) ?_ (pow_pos hp0 8)
  calc
    (p : ℝ) ^ 8 * L ^ 8 = ((p : ℝ) * L) ^ 8 := by ring
    _ ≤ (p : ℝ) ^ 18 * ((p : ℝ) ^ 2 * U) := hb
    _ = (p : ℝ) ^ 8 * ((p : ℝ) ^ 12 * U) := by ring

end OMA142VN

namespace OMA142Count

open Finset

noncomputable def ap4 {G : Type*} [Fintype G] [AddCommGroup G]
    (f₀ f₁ f₂ f₃ : G → ℝ) : ℝ :=
  ∑ x : G, ∑ d : G,
    f₀ x * f₁ (x + d) * f₂ (x + d + d) * f₃ (x + d + d + d)

lemma ap4_sub_const {G : Type*} [Fintype G] [AddCommGroup G]
    (f : G → ℝ) (δ : ℝ) :
    ap4 f f f f - δ ^ 4 * (Fintype.card G : ℝ) ^ 2 =
      ap4 (fun x => f x - δ) f f f +
      δ * ap4 (fun x => f x - δ) f f (fun _ => 1) +
      δ ^ 2 * ap4 (fun x => f x - δ) f (fun _ => 1) (fun _ => 1) +
      δ ^ 3 * ap4 (fun x => f x - δ) (fun _ => 1) (fun _ => 1) (fun _ => 1) := by
  classical
  have shift (j : G) (h : G → ℝ) : (∑ x : G, h (x + j)) = ∑ x : G, h x :=
    Equiv.sum_comp (Equiv.addRight j) h
  have h₁ :
      (∑ x : G, ∑ d : G, (f (x + d) - δ) * f (x + d + d) * f (x + d + d + d)) =
        ap4 (fun x => f x - δ) f f (fun _ => 1) := by
    rw [ap4, sum_comm, sum_comm (f := fun x d => (f x - δ) * f (x + d) * f (x + d + d) * (1 : ℝ))]
    apply sum_congr rfl
    intro d _
    simpa only [mul_one] using shift d (fun x => (f x - δ) * f (x + d) * f (x + d + d))
  have h₂ :
      (∑ x : G, ∑ d : G, (f (x + d + d) - δ) * f (x + d + d + d)) =
        ap4 (fun x => f x - δ) f (fun _ => 1) (fun _ => 1) := by
    rw [ap4, sum_comm, sum_comm (f := fun x d => (f x - δ) * f (x + d) * (1 : ℝ) * (1 : ℝ))]
    apply sum_congr rfl
    intro d _
    simpa only [mul_one, add_assoc] using shift (d + d) (fun x => (f x - δ) * f (x + d))
  have h₃ :
      (∑ x : G, ∑ d : G, (f (x + d + d + d) - δ)) =
        ap4 (fun x => f x - δ) (fun _ => 1) (fun _ => 1) (fun _ => 1) := by
    rw [ap4, sum_comm, sum_comm (f := fun x d => (f x - δ) * (1 : ℝ) * (1 : ℝ) * (1 : ℝ))]
    apply sum_congr rfl
    intro d _
    simpa only [mul_one, add_assoc] using shift (d + (d + d)) (fun x => f x - δ)
  have expand :
      ap4 f f f f - δ ^ 4 * (Fintype.card G : ℝ) ^ 2 =
        ap4 (fun x => f x - δ) f f f +
        δ * (∑ x : G, ∑ d : G, (f (x + d) - δ) * f (x + d + d) * f (x + d + d + d)) +
        δ ^ 2 * (∑ x : G, ∑ d : G, (f (x + d + d) - δ) * f (x + d + d + d)) +
        δ ^ 3 * (∑ x : G, ∑ d : G, (f (x + d + d + d) - δ)) := by
    have hc : (∑ _x : G, ∑ _d : G, δ ^ 4) = δ ^ 4 * (Fintype.card G : ℝ) ^ 2 := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      ring
    rw [← hc]
    simp only [ap4, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro d _
    ring
  rw [h₁, h₂, h₃] at expand
  exact expand

lemma ap4_one_tail_zero {G : Type*} [Fintype G] [AddCommGroup G]
    (g f : G → ℝ) (hg : ∑ x : G, g x = 0) :
    ap4 g f (fun _ => 1) (fun _ => 1) = 0 := by
  classical
  have shift (x : G) : (∑ d : G, f (x + d)) = ∑ d : G, f d :=
    Equiv.sum_comp (Equiv.addLeft x) f
  simp only [ap4, mul_one, ← mul_sum, shift, ← sum_mul, hg, zero_mul]

lemma ap4_three_ones_zero {G : Type*} [Fintype G] [AddCommGroup G]
    (g : G → ℝ) (hg : ∑ x : G, g x = 0) :
    ap4 g (fun _ => 1) (fun _ => 1) (fun _ => 1) = 0 :=
  ap4_one_tail_zero g (fun _ => 1) hg

lemma ap4_centered_decomposition {G : Type*} [Fintype G] [AddCommGroup G]
    (f : G → ℝ) (δ : ℝ) (hδ : ∑ x : G, (f x - δ) = 0) :
    ap4 f f f f - δ ^ 4 * (Fintype.card G : ℝ) ^ 2 =
      ap4 (fun x => f x - δ) f f f +
      δ * ap4 (fun x => f x - δ) f f (fun _ => 1) := by
  rw [ap4_sub_const, ap4_one_tail_zero _ _ hδ, ap4_three_ones_zero _ hδ]
  ring

lemma ap4_indicator_eq_card (p : ℕ) [NeZero p] (A : Finset (ZMod p)) :
    ap4 (fun x => if x ∈ A then 1 else 0) (fun x => if x ∈ A then 1 else 0)
      (fun x => if x ∈ A then 1 else 0) (fun x => if x ∈ A then 1 else 0) =
      ((univ.filter fun u : ZMod p × ZMod p =>
        ∀ i : Fin 4, u.1 + (i.val : ZMod p) * u.2 ∈ A).card : ℝ) := by
  classical
  rw [card_filter, Nat.cast_sum, Fintype.sum_prod_type, ap4]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro d _
  have heq : (∀ i : Fin 4, x + (i.val : ZMod p) * d ∈ A) ↔
      x ∈ A ∧ x + d ∈ A ∧ x + d + d ∈ A ∧ x + d + d + d ∈ A := by
    constructor
    · intro h
      constructor
      · simpa using h 0
      constructor
      · simpa using h 1
      constructor
      · simpa [two_mul, add_assoc] using h 2
      · simpa [show (3 : ZMod p) * d = d + d + d by ring, add_assoc] using h 3
    · rintro ⟨h₀, h₁, h₂, h₃⟩ i
      fin_cases i
      · simpa using h₀
      · simpa using h₁
      · simpa [two_mul, add_assoc] using h₂
      · simpa [show (3 : ZMod p) * d = d + d + d by ring, add_assoc] using h₃
  simp only [heq, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  split_ifs <;> simp_all

lemma centered_indicator_sum (p : ℕ) [NeZero p] (A : Finset (ZMod p)) :
    (∑ x : ZMod p, ((if x ∈ A then (1 : ℝ) else 0) - (A.card : ℝ) / p)) = 0 := by
  classical
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  simp only [sum_sub_distrib, sum_boole, filter_mem_eq_inter, univ_inter,
    sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  field_simp
  ring

lemma indicator_density_bounds (p : ℕ) [NeZero p] (A : Finset (ZMod p)) :
    0 ≤ (A.card : ℝ) / p ∧ (A.card : ℝ) / p ≤ 1 := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  refine ⟨by positivity, (div_le_one hp).mpr ?_⟩
  exact_mod_cast (show A.card ≤ p by simpa only [ZMod.card] using A.card_le_univ)

end OMA142Count
namespace OMA142Count

open Finset

noncomputable def cube3 {G : Type*} [Fintype G] [AddCommGroup G] (f : G → ℝ) : ℝ :=
  ∑ x : G, ∑ h₁ : G, ∑ h₂ : G, ∑ h₃ : G,
    f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
    f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) *
    f (x + h₁ + h₂ + h₃)

lemma ap4_cube_bound (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (f₀ f₁ f₂ f₃ : ZMod p → ℝ)
    (h₁ : ∀ x, |f₁ x| ≤ 1) (h₂ : ∀ x, |f₂ x| ≤ 1)
    (h₃ : ∀ x, |f₃ x| ≤ 1) :
    (ap4 f₀ f₁ f₂ f₃) ^ 8 ≤ (p : ℝ) ^ 12 * cube3 f₀ := by
  have h := OMA142VN.four_ap_cube_bound p hp f₀ f₁ f₂ f₃ h₁ h₂ h₃
  have hthree (d : ZMod p) : 3 * d = d + d + d := by ring
  simpa only [ap4, cube3, two_mul, hthree, add_assoc] using h

lemma ap4_small_cube (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (f₀ f₁ f₂ f₃ : ZMod p → ℝ)
    (h₁ : ∀ x, |f₁ x| ≤ 1) (h₂ : ∀ x, |f₂ x| ≤ 1)
    (h₃ : ∀ x, |f₃ x| ≤ 1) (η : ℝ) (hη : 0 ≤ η)
    (hcube : cube3 f₀ ≤ η ^ 8 * (p : ℝ) ^ 4) :
    |ap4 f₀ f₁ f₂ f₃| ≤ η * (p : ℝ) ^ 2 := by
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by decide : 8 ≠ 0)).mp
  calc
    |ap4 f₀ f₁ f₂ f₃| ^ 8 = (ap4 f₀ f₁ f₂ f₃) ^ 8 := by
      rw [← abs_pow, abs_of_nonneg (by positivity)]
    _ ≤ (p : ℝ) ^ 12 * cube3 f₀ := ap4_cube_bound p hp f₀ f₁ f₂ f₃ h₁ h₂ h₃
    _ ≤ (p : ℝ) ^ 12 * (η ^ 8 * (p : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_left hcube (by positivity)
    _ = (η * (p : ℝ) ^ 2) ^ 8 := by ring

lemma ap4_discrepancy (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (δ η : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hη : 0 ≤ η)
    (hmean : ∑ x : ZMod p, (f x - δ) = 0)
    (hcube : cube3 (fun x => f x - δ) ≤ η ^ 8 * (p : ℝ) ^ 4) :
    |ap4 f f f f - δ ^ 4 * (p : ℝ) ^ 2| ≤ 2 * η * (p : ℝ) ^ 2 := by
  have h₁ := ap4_small_cube p hp (fun x => f x - δ) f f f hf hf hf η hη hcube
  have h₂ := ap4_small_cube p hp (fun x => f x - δ) f f (fun _ => 1)
    hf hf (by intro x; simp) η hη hcube
  have hd := ap4_centered_decomposition f δ hmean
  simp only [ZMod.card] at hd
  rw [hd]
  calc
    _ ≤ |ap4 (fun x => f x - δ) f f f| +
        |δ * ap4 (fun x => f x - δ) f f (fun _ => 1)| := abs_add_le _ _
    _ = |ap4 (fun x => f x - δ) f f f| +
        δ * |ap4 (fun x => f x - δ) f f (fun _ => 1)| := by
      rw [abs_mul, abs_of_nonneg hδ₀]
    _ ≤ η * (p : ℝ) ^ 2 + δ * (η * (p : ℝ) ^ 2) :=
      add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hδ₀)
    _ ≤ η * (p : ℝ) ^ 2 + 1 * (η * (p : ℝ) ^ 2) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hδ₁
        (show 0 ≤ η * (p : ℝ) ^ 2 by positivity))
    _ = 2 * η * (p : ℝ) ^ 2 := by ring

theorem count_gt_modulus_of_small_cube (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (A : Finset (ZMod p))
    (hmass : 2 < ((A.card : ℝ) / p) ^ 4 * p)
    (hcube : cube3 (fun x => (if x ∈ A then (1 : ℝ) else 0) - (A.card : ℝ) / p) ≤
      (((A.card : ℝ) / p) ^ 4 / 4) ^ 8 * (p : ℝ) ^ 4) :
    p < (univ.filter fun u : ZMod p × ZMod p =>
      ∀ i : Fin 4, u.1 + (i.val : ZMod p) * u.2 ∈ A).card := by
  classical
  let f : ZMod p → ℝ := fun x => if x ∈ A then 1 else 0
  let δ : ℝ := (A.card : ℝ) / p
  obtain ⟨hδ₀, hδ₁⟩ := indicator_density_bounds p A
  have hf (x : ZMod p) : |f x| ≤ 1 := by
    dsimp [f]
    split_ifs <;> norm_num
  have hmean : ∑ x : ZMod p, (f x - δ) = 0 := centered_indicator_sum p A
  have hd := ap4_discrepancy p hp f hf δ (δ ^ 4 / 4) hδ₀ hδ₁ (by positivity)
    hmean hcube
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hbase : 2 * (p : ℝ) < δ ^ 4 * (p : ℝ) ^ 2 := by
    have h := mul_lt_mul_of_pos_right hmass hp₀
    change 2 * (p : ℝ) < (δ ^ 4 * p) * p at h
    nlinarith only [h]
  have hlow : δ ^ 4 * (p : ℝ) ^ 2 - ap4 f f f f ≤ δ ^ 4 * (p : ℝ) ^ 2 / 2 := by
    have h := le_abs_self (δ ^ 4 * (p : ℝ) ^ 2 - ap4 f f f f)
    rw [abs_sub_comm] at h
    linarith only [h, hd]
  have hcount : (p : ℝ) < ap4 f f f f := by linarith only [hbase, hlow]
  dsimp only [f] at hcount
  rw [ap4_indicator_eq_card p A] at hcount
  exact_mod_cast hcount

end OMA142Count
