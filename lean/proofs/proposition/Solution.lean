import Target
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic

open BigOperators

/-! Part D: Elementary calculus bound for z * log z - (z - 1) - (z - 1)^2 / 2 -/

lemma abs_mul_log_sub_quad_le (z : ℝ) (hz : 0 ≤ z) :
    |z * Real.log z - (z - 1) - (z - 1) ^ 2 / 2| ≤ 4 * |z - 1| ^ 3 := by
  by_cases hz_half : z < 1 / 2
  · have h1 : 1 / 2 ≤ 1 - z := by linarith
    have habs : |z - 1| = 1 - z := by
      rw [abs_of_nonpos (by linarith)]; ring
    have hcube : (1 / 2 : ℝ) ≤ 4 * |z - 1| ^ 3 := by
      rw [habs]
      nlinarith [sq_nonneg (1 - z - 1 / 2)]
    have h_zlog_nonpos : z * Real.log z ≤ 0 := by
      rcases eq_or_lt_of_le hz with rfl | hzpos
      · simp
      · exact mul_nonpos_of_nonneg_of_nonpos hz (Real.log_nonpos hz (by linarith))
    have h_zlog_ge : -(1 / 2 : ℝ) ≤ z * Real.log z := by
      rcases eq_or_lt_of_le hz with rfl | hzpos
      · norm_num
      · have hsq : 0 < Real.sqrt z := Real.sqrt_pos.mpr hzpos
        have hlog : Real.log (1 / Real.sqrt z) ≤ 1 / Real.sqrt z - 1 :=
          Real.log_le_sub_one_of_pos (div_pos one_pos hsq)
        have hlog2 : -Real.log z ≤ 2 / Real.sqrt z - 2 := by
          have h1z : -Real.log z = 2 * Real.log (1 / Real.sqrt z) := by
            rw [one_div, Real.log_inv, Real.log_sqrt hz]
            ring
          have hdiv : 2 * (1 / Real.sqrt z - 1) = 2 / Real.sqrt z - 2 := by ring
          linarith
        have hmul : -(z * Real.log z) ≤ z * (2 / Real.sqrt z - 2) := by
          have := mul_le_mul_of_nonneg_left hlog2 hz
          linarith
        have hsimp : z * (2 / Real.sqrt z - 2) = 2 * Real.sqrt z - 2 * z := by
          have hsq2 : Real.sqrt z * Real.sqrt z = z := Real.mul_self_sqrt hz
          field_simp [hsq.ne']
          nlinarith
        have hquad : 2 * Real.sqrt z - 2 * z ≤ 1 / 2 := by
          have hsq2 : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz
          nlinarith [sq_nonneg (2 * Real.sqrt z - 1)]
        linarith
    have hpoly_lo : (1 / 4 : ℝ) ≤ -(z - 1) - (z - 1) ^ 2 / 2 := by nlinarith
    have hpoly_hi : -(z - 1) - (z - 1) ^ 2 / 2 ≤ 1 / 2 := by nlinarith
    rw [abs_le]
    constructor <;> linarith
  · push Not at hz_half
    let g : ℝ → ℝ := fun t => t * Real.log t - (t - 1) - (t - 1) ^ 2 / 2
    let g' : ℝ → ℝ := fun t => Real.log t - (t - 1)
    let h1 : ℝ → ℝ := fun t => t * Real.log t - (t - 1) - (t - 1) ^ 2 / 2 + (t - 1) ^ 3 / 3
    let h1' : ℝ → ℝ := fun t => Real.log t - (t - 1) + (t - 1) ^ 2
    have hg_deriv : ∀ t : ℝ, 0 < t → HasDerivAt g (g' t) t := by
      intro t ht
      have h1d : HasDerivAt (fun s => s * Real.log s) (1 * Real.log t + t * t⁻¹) t :=
        (hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne')
      have h2d : HasDerivAt (fun s => s - 1) 1 t := (hasDerivAt_id t).sub_const 1
      have h3d : HasDerivAt (fun s => (s - 1) ^ 2 / 2) ((2 * (t - 1) ^ 1 * 1) / 2) t :=
        ((h2d.pow 2).div_const 2)
      convert (h1d.sub h2d).sub h3d using 1
      simp only [g']
      field_simp [ht.ne']
      ring
    have hg'_deriv : ∀ t : ℝ, 0 < t → HasDerivAt g' (1 / t - 1) t := by
      intro t ht
      have hd : HasDerivAt (fun s => Real.log s - (s - 1)) (t⁻¹ - 1) t :=
        (Real.hasDerivAt_log ht.ne').sub ((hasDerivAt_id t).sub_const 1)
      convert hd using 1
      rw [one_div]
    have hh1_deriv : ∀ t : ℝ, 0 < t → HasDerivAt h1 (h1' t) t := by
      intro t ht
      have h2d : HasDerivAt (fun s => s - 1) 1 t := (hasDerivAt_id t).sub_const 1
      have h3d : HasDerivAt (fun s => (s - 1) ^ 3 / 3) ((3 * (t - 1) ^ 2 * 1) / 3) t :=
        ((h2d.pow 3).div_const 3)
      convert (hg_deriv t ht).add h3d using 1
      simp only [h1', g']
      ring
    have hh1'_deriv : ∀ t : ℝ, 0 < t → HasDerivAt h1' (1 / t - 1 + 2 * (t - 1)) t := by
      intro t ht
      have h2d : HasDerivAt (fun s => s - 1) 1 t := (hasDerivAt_id t).sub_const 1
      convert (hg'_deriv t ht).add (h2d.pow 2) using 1
      ring
    have hg'_nonpos : ∀ t : ℝ, 0 < t → g' t ≤ 0 := by
      intro t ht
      simp only [g']
      linarith [Real.log_le_sub_one_of_pos ht]
    have hh1'_nonneg_ge : ∀ t : ℝ, 1 ≤ t → 0 ≤ h1' t := by
      intro t ht
      have hmono : MonotoneOn h1' (Set.Ici 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
        · exact fun x hx => (hh1'_deriv x (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt
        · intro x hx
          have hx1 : (1 : ℝ) ≤ x := Set.mem_Ici.mp (interior_subset hx)
          exact (hh1'_deriv x (by linarith)).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx1 : (1 : ℝ) ≤ x := Set.mem_Ici.mp (interior_subset hx)
          rw [(hh1'_deriv x (by linarith)).deriv]
          have hpos : (0 : ℝ) < x := by linarith
          rw [show 1 / x - 1 + 2 * (x - 1) = (x - 1) * (2 * x - 1) / x by field_simp; ring]
          exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hpos.le
      have h10 : h1' 1 = 0 := by simp [h1']
      rw [← h10]
      exact hmono (Set.mem_Ici.mpr le_rfl) ht ht
    have hh1'_nonneg_le : ∀ t : ℝ, 1 / 2 ≤ t → t ≤ 1 → 0 ≤ h1' t := by
      intro t ht1 ht2
      have hanti : AntitoneOn h1' (Set.Icc (1 / 2) 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc (1 / 2) 1)
        · exact fun x hx => (hh1'_deriv x (by linarith [hx.1])).continuousAt.continuousWithinAt
        · intro x hx
          have hx' : x ∈ Set.Icc (1 / 2 : ℝ) 1 := interior_subset hx
          exact (hh1'_deriv x (by linarith [hx'.1])).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' : x ∈ Set.Icc (1 / 2 : ℝ) 1 := interior_subset hx
          rw [(hh1'_deriv x (by linarith [hx'.1])).deriv]
          have hpos : (0 : ℝ) < x := by linarith [hx'.1]
          rw [show 1 / x - 1 + 2 * (x - 1) = (x - 1) * (2 * x - 1) / x by field_simp; ring]
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith [hx'.2]) (by linarith [hx'.1])) hpos.le
      have h10 : h1' 1 = 0 := by simp [h1']
      rw [← h10]
      exact hanti ⟨ht1, ht2⟩ ⟨by norm_num, le_rfl⟩ ht2
    have hg_anti : AntitoneOn g (Set.Ici (1 / 2)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici (1 / 2))
      · exact fun x hx => (hg_deriv x (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt
      · intro x hx
        have hx' : (1 / 2 : ℝ) ≤ x := Set.mem_Ici.mp (interior_subset hx)
        exact (hg_deriv x (by linarith)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : (1 / 2 : ℝ) ≤ x := Set.mem_Ici.mp (interior_subset hx)
        rw [(hg_deriv x (by linarith)).deriv]
        exact hg'_nonpos x (by linarith)
    have hh1_mono : MonotoneOn h1 (Set.Ici (1 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici (1 / 2))
      · exact fun x hx => (hh1_deriv x (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt
      · intro x hx
        have hx' : (1 / 2 : ℝ) ≤ x := Set.mem_Ici.mp (interior_subset hx)
        exact (hh1_deriv x (by linarith)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : (1 / 2 : ℝ) ≤ x := Set.mem_Ici.mp (interior_subset hx)
        rw [(hh1_deriv x (by linarith)).deriv]
        by_cases hx1 : x ≤ 1
        · exact hh1'_nonneg_le x hx' hx1
        · exact hh1'_nonneg_ge x (by linarith)
    have hg1 : g 1 = 0 := by simp [g]
    have hh11 : h1 1 = 0 := by simp [h1]
    by_cases hz1 : z ≤ 1
    · have hg_ge : 0 ≤ g z := by rw [← hg1]; exact hg_anti hz_half (by norm_num) hz1
      have hh1_le : h1 z ≤ 0 := by rw [← hh11]; exact hh1_mono hz_half (by norm_num) hz1
      have habs : |z - 1| = 1 - z := by rw [abs_of_nonpos (by linarith)]; ring
      have hgz : g z ≤ (1 - z) ^ 3 / 3 := by
        simp only [g, h1] at hh1_le ⊢; linarith [show (z - 1) ^ 3 = -(1 - z) ^ 3 by ring]
      rw [abs_of_nonneg hg_ge, habs]
      have hpos3 : 0 ≤ (1 - z) ^ 3 := pow_nonneg (by linarith) 3
      linarith
    · push Not at hz1
      have hg_le : g z ≤ 0 := by rw [← hg1]; exact hg_anti (by norm_num) hz_half hz1.le
      have hh1_ge : 0 ≤ h1 z := by rw [← hh11]; exact hh1_mono (by norm_num) hz_half hz1.le
      have habs : |z - 1| = z - 1 := abs_of_nonneg (by linarith)
      have hgz : -(z - 1) ^ 3 / 3 ≤ g z := by
        simp only [g, h1] at hh1_ge ⊢; linarith
      rw [abs_of_nonpos hg_le, habs]
      have hpos3 : 0 ≤ (z - 1) ^ 3 := pow_nonneg (by linarith) 3
      linarith

/-! Part E: Period-6 counterexample to the Bernstein L2 quadratic form -/

def bitSign (b : Bool) : ℝ := if b then 1 else -1

def varQuadForm (m : ℕ) (x : Fin m → Bool) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m,
    bitSign (x i) * bitSign (x j) *
      (Nat.choose (i.val + j.val) i.val : ℝ) *
      (Nat.choose (2 * m - 2 - i.val - j.val) (m - 1 - i.val) : ℝ)

lemma beta_integral_nat (a b : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b =
      (Nat.factorial a * Nat.factorial b : ℝ) / (Nat.factorial (a + b + 1) : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero a), one_pow, sub_zero]
    rw [Nat.factorial_succ]
    push_cast
    have ha : (Nat.factorial a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    field_simp [ha]
  | succ b ih =>
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun t : ℝ => (1 - t) ^ (b + 1))
      (u' := fun t : ℝ => -((b + 1 : ℝ) * (1 - t) ^ b))
      (v := fun t : ℝ => t ^ (a + 1) / (a + 1 : ℝ))
      (v' := fun t : ℝ => t ^ a)
      (a := (0 : ℝ)) (b := 1)
      (fun t _ => by
        have h1 : HasDerivAt (fun s : ℝ => 1 - s) (0 - 1) t :=
          (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
        convert h1.pow (b + 1) using 1
        push_cast; ring)
      (fun t _ => by
        have h1 : HasDerivAt (fun s : ℝ => s ^ (a + 1)) (((a + 1 : ℕ) : ℝ) * t ^ a) t :=
          hasDerivAt_pow (a + 1) t
        convert h1.div_const (a + 1 : ℝ) using 1
        push_cast
        have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
        field_simp [ha1])
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have h01 : (1 - (1 : ℝ)) ^ (b + 1) * ((1 : ℝ) ^ (a + 1) / (a + 1 : ℝ)) -
        (1 - (0 : ℝ)) ^ (b + 1) * ((0 : ℝ) ^ (a + 1) / (a + 1 : ℝ)) = 0 := by
      simp [zero_pow (Nat.succ_ne_zero b), zero_pow (Nat.succ_ne_zero a)]
    rw [h01] at hparts
    have hcomm : ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ (b + 1) =
        ∫ t in (0 : ℝ)..1, (1 - t) ^ (b + 1) * t ^ a := by
      congr 1; ext t; ring
    rw [hcomm, hparts]
    have hsimp : ∫ t in (0 : ℝ)..1, -((b + 1 : ℝ) * (1 - t) ^ b) * (t ^ (a + 1) / (a + 1 : ℝ)) =
        -((b + 1 : ℝ) / (a + 1 : ℝ)) * ∫ t in (0 : ℝ)..1, t ^ (a + 1) * (1 - t) ^ b := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext t; ring
    rw [hsimp, ih (a + 1)]
    have hidx : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    rw [hidx, Nat.factorial_succ a, Nat.factorial_succ b]
    push_cast
    have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
    have hfac : (Nat.factorial (a + (b + 1) + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [ha1, hfac]
    ring

lemma varQuadForm_eq_bernstein_integral (m : ℕ) (hm : 1 ≤ m) (x : Fin m → Bool) :
    varQuadForm m x =
      ((2 * m - 1 : ℕ) : ℝ) * (Nat.choose (2 * m - 2) (m - 1) : ℝ) *
        ∫ t in (0 : ℝ)..1,
          (∑ i : Fin m, bitSign (x i) * (Nat.choose (m - 1) i.val : ℝ) *
            t ^ i.val * (1 - t) ^ (m - 1 - i.val)) ^ 2 := by
  have hexpand : ∀ t : ℝ,
      (∑ i : Fin m, bitSign (x i) * (Nat.choose (m - 1) i.val : ℝ) *
          t ^ i.val * (1 - t) ^ (m - 1 - i.val)) ^ 2 =
      ∑ i : Fin m, ∑ j : Fin m,
        (bitSign (x i) * bitSign (x j) * (Nat.choose (m - 1) i.val : ℝ) *
          (Nat.choose (m - 1) j.val : ℝ)) *
          (t ^ (i.val + j.val) * (1 - t) ^ (2 * m - 2 - i.val - j.val)) := by
    intro t
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpow : (m - 1 - i.val) + (m - 1 - j.val) = 2 * m - 2 - i.val - j.val := by omega
    rw [pow_add, ← hpow, pow_add]
    ring
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum (fun i _ => Continuous.intervalIntegrable (by fun_prop) 0 1)]
  have hinner : ∀ i : Fin m,
      ∫ t in (0 : ℝ)..1, ∑ j : Fin m,
        (bitSign (x i) * bitSign (x j) * (Nat.choose (m - 1) i.val : ℝ) *
          (Nat.choose (m - 1) j.val : ℝ)) *
          (t ^ (i.val + j.val) * (1 - t) ^ (2 * m - 2 - i.val - j.val)) =
      ∑ j : Fin m,
        (bitSign (x i) * bitSign (x j) * (Nat.choose (m - 1) i.val : ℝ) *
          (Nat.choose (m - 1) j.val : ℝ)) *
          ((Nat.factorial (i.val + j.val) * Nat.factorial (2 * m - 2 - i.val - j.val) : ℝ) /
            (Nat.factorial (i.val + j.val + (2 * m - 2 - i.val - j.val) + 1) : ℝ)) := by
    intro i
    rw [intervalIntegral.integral_finsetSum (fun j _ => Continuous.intervalIntegrable (by fun_prop) 0 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, beta_integral_nat]
  simp_rw [hinner]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : i.val + j.val + (2 * m - 2 - i.val - j.val) + 1 = 2 * m - 1 := by omega
  rw [h1]
  have hi : i.val ≤ m - 1 := by omega
  have hj : j.val ≤ m - 1 := by omega
  have h2m : m - 1 ≤ 2 * m - 2 := by omega
  have hij : i.val ≤ i.val + j.val := Nat.le_add_right _ _
  have hrem : m - 1 - i.val ≤ 2 * m - 2 - i.val - j.val := by omega
  have hsub1 : (i.val + j.val) - i.val = j.val := by omega
  have hsub2 : (2 * m - 2 - i.val - j.val) - (m - 1 - i.val) = m - 1 - j.val := by omega
  have hsub3 : (2 * m - 2) - (m - 1) = m - 1 := by omega
  have h2m1 : 2 * m - 1 = (2 * m - 2) + 1 := by omega
  have hc1 : (Nat.choose (m - 1) i.val : ℝ) * (Nat.factorial i.val : ℝ) * (Nat.factorial (m - 1 - i.val) : ℝ) =
      (Nat.factorial (m - 1) : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hc2 : (Nat.choose (m - 1) j.val : ℝ) * (Nat.factorial j.val : ℝ) * (Nat.factorial (m - 1 - j.val) : ℝ) =
      (Nat.factorial (m - 1) : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have hc3 : (Nat.choose (2 * m - 2) (m - 1) : ℝ) * (Nat.factorial (m - 1) : ℝ) * (Nat.factorial (m - 1) : ℝ) =
      (Nat.factorial (2 * m - 2) : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial h2m
    rw [hsub3] at this
    exact_mod_cast this
  have hc4 : (Nat.choose (i.val + j.val) i.val : ℝ) * (Nat.factorial i.val : ℝ) * (Nat.factorial j.val : ℝ) =
      (Nat.factorial (i.val + j.val) : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial hij
    rw [hsub1] at this
    exact_mod_cast this
  have hc5 : (Nat.choose (2 * m - 2 - i.val - j.val) (m - 1 - i.val) : ℝ) *
      (Nat.factorial (m - 1 - i.val) : ℝ) * (Nat.factorial (m - 1 - j.val) : ℝ) =
      (Nat.factorial (2 * m - 2 - i.val - j.val) : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial hrem
    rw [hsub2] at this
    exact_mod_cast this
  have hfac2m1 : (Nat.factorial (2 * m - 1) : ℝ) = ((2 * m - 1 : ℕ) : ℝ) * (Nat.factorial (2 * m - 2) : ℝ) := by
    rw [h2m1, Nat.factorial_succ]; push_cast; ring
  have hne6 : ((2 * m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hfac2m1]
  have hmain : (Nat.choose (i.val + j.val) i.val : ℝ) *
      (Nat.choose (2 * m - 2 - i.val - j.val) (m - 1 - i.val) : ℝ) =
      ((2 * m - 1 : ℕ) : ℝ) * (Nat.choose (2 * m - 2) (m - 1) : ℝ) *
        ((Nat.choose (m - 1) i.val : ℝ) * (Nat.choose (m - 1) j.val : ℝ) *
          ((Nat.factorial (i.val + j.val) : ℝ) * (Nat.factorial (2 * m - 2 - i.val - j.val) : ℝ) /
            (((2 * m - 1 : ℕ) : ℝ) * (Nat.factorial (2 * m - 2) : ℝ)))) := by
    have hfac2m2 : (Nat.factorial (2 * m - 2) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hne6, hfac2m2]
    have hprod : (Nat.factorial i.val : ℝ) * (Nat.factorial j.val : ℝ) *
        (Nat.factorial (m - 1 - i.val) : ℝ) * (Nat.factorial (m - 1 - j.val) : ℝ) *
        (Nat.factorial (m - 1) : ℝ) * (Nat.factorial (m - 1) : ℝ) ≠ 0 := by positivity
    apply mul_right_cancel₀ hprod
    calc (Nat.choose (i.val + j.val) i.val : ℝ) *
          (Nat.choose (2 * m - 2 - i.val - j.val) (m - 1 - i.val) : ℝ) *
          (Nat.factorial (2 * m - 2) : ℝ) *
          ((Nat.factorial i.val : ℝ) * (Nat.factorial j.val : ℝ) *
            (Nat.factorial (m - 1 - i.val) : ℝ) * (Nat.factorial (m - 1 - j.val) : ℝ) *
            (Nat.factorial (m - 1) : ℝ) * (Nat.factorial (m - 1) : ℝ))
        = ((Nat.choose (i.val + j.val) i.val : ℝ) * (Nat.factorial i.val : ℝ) * (Nat.factorial j.val : ℝ)) *
          ((Nat.choose (2 * m - 2 - i.val - j.val) (m - 1 - i.val) : ℝ) *
            (Nat.factorial (m - 1 - i.val) : ℝ) * (Nat.factorial (m - 1 - j.val) : ℝ)) *
          (Nat.factorial (2 * m - 2) : ℝ) *
          ((Nat.factorial (m - 1) : ℝ) * (Nat.factorial (m - 1) : ℝ)) := by ring
      _ = (Nat.factorial (i.val + j.val) : ℝ) * (Nat.factorial (2 * m - 2 - i.val - j.val) : ℝ) *
          ((Nat.choose (2 * m - 2) (m - 1) : ℝ) * (Nat.factorial (m - 1) : ℝ) * (Nat.factorial (m - 1) : ℝ)) *
          ((Nat.factorial (m - 1) : ℝ) * (Nat.factorial (m - 1) : ℝ)) := by rw [hc4, hc5, hc3]
      _ = (Nat.choose (2 * m - 2) (m - 1) : ℝ) *
          ((Nat.choose (m - 1) i.val : ℝ) * (Nat.factorial i.val : ℝ) * (Nat.factorial (m - 1 - i.val) : ℝ)) *
          ((Nat.choose (m - 1) j.val : ℝ) * (Nat.factorial j.val : ℝ) * (Nat.factorial (m - 1 - j.val) : ℝ)) *
          ((Nat.factorial (i.val + j.val) : ℝ) * (Nat.factorial (2 * m - 2 - i.val - j.val) : ℝ)) *
          ((Nat.factorial (m - 1) : ℝ) * (Nat.factorial (m - 1) : ℝ)) := by rw [hc1, hc2]; ring
      _ = (Nat.choose (2 * m - 2) (m - 1) : ℝ) * (Nat.choose (m - 1) i.val : ℝ) *
          (Nat.choose (m - 1) j.val : ℝ) * (Nat.factorial (i.val + j.val) : ℝ) *
          (Nat.factorial (2 * m - 2 - i.val - j.val) : ℝ) *
          ((Nat.factorial i.val : ℝ) * (Nat.factorial j.val : ℝ) *
            (Nat.factorial (m - 1 - i.val) : ℝ) * (Nat.factorial (m - 1 - j.val) : ℝ) *
            (Nat.factorial (m - 1) : ℝ) * (Nat.factorial (m - 1) : ℝ)) := by ring
  calc bitSign (x i) * bitSign (x j) * (Nat.choose (i.val + j.val) i.val : ℝ) *
        (Nat.choose (2 * m - 2 - i.val - j.val) (m - 1 - i.val) : ℝ)
      = bitSign (x i) * bitSign (x j) *
        ((Nat.choose (i.val + j.val) i.val : ℝ) *
          (Nat.choose (2 * m - 2 - i.val - j.val) (m - 1 - i.val) : ℝ)) := by ring
    _ = bitSign (x i) * bitSign (x j) *
        (((2 * m - 1 : ℕ) : ℝ) * (Nat.choose (2 * m - 2) (m - 1) : ℝ) *
          ((Nat.choose (m - 1) i.val : ℝ) * (Nat.choose (m - 1) j.val : ℝ) *
            ((Nat.factorial (i.val + j.val) : ℝ) * (Nat.factorial (2 * m - 2 - i.val - j.val) : ℝ) /
              (((2 * m - 1 : ℕ) : ℝ) * (Nat.factorial (2 * m - 2) : ℝ))))) := by rw [hmain]
    _ = ((2 * m - 1 : ℕ) : ℝ) * (Nat.choose (2 * m - 2) (m - 1) : ℝ) *
        (bitSign (x i) * bitSign (x j) * (Nat.choose (m - 1) i.val : ℝ) *
          (Nat.choose (m - 1) j.val : ℝ) *
          ((Nat.factorial (i.val + j.val) : ℝ) * (Nat.factorial (2 * m - 2 - i.val - j.val) : ℝ) /
            (((2 * m - 1 : ℕ) : ℝ) * (Nat.factorial (2 * m - 2) : ℝ)))) := by ring

lemma varQuadForm_alternating (m : ℕ) (hm : 1 ≤ m) :
    varQuadForm m (alternatingDeletionOutput m) = (Nat.choose (2 * m - 2) (m - 1) : ℝ) := by
  rw [varQuadForm_eq_bernstein_integral m hm]
  have hsum : ∀ t : ℝ,
      (∑ i : Fin m, bitSign (alternatingDeletionOutput m i) * (Nat.choose (m - 1) i.val : ℝ) *
          t ^ i.val * (1 - t) ^ (m - 1 - i.val)) = (1 - 2 * t) ^ (m - 1) := by
    intro t
    have h1 : (1 - 2 * t) ^ (m - 1) = ((-t) + (1 - t)) ^ (m - 1) := by ring
    rw [h1, add_pow, ← Fin.sum_univ_eq_sum_range]
    have hlen : m - 1 + 1 = m := by omega
    symm
    refine Finset.sum_equiv (finCongr hlen) (fun _ => by simp) (fun i _ => ?_)
    have hsign : bitSign (alternatingDeletionOutput m (finCongr hlen i)) = (-1 : ℝ) ^ i.val := by
      simp only [bitSign, alternatingDeletionOutput, finCongr_apply, Fin.val_cast, decide_eq_true_eq]
      rcases Nat.even_or_odd i.val with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hmod : (k + k) % 2 = 0 := by omega
        simp only [hk, hmod, ↓reduceIte, Even.neg_one_pow ⟨k, rfl⟩]
      · have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
        simp only [hk, hmod, ↓reduceIte, Odd.neg_one_pow ⟨k, rfl⟩]
    rw [hsign, finCongr_apply, Fin.val_cast, neg_eq_neg_one_mul, mul_pow]
    ring
  simp_rw [hsum]
  have hne : ((2 * m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hint : ∫ t in (0 : ℝ)..1, ((1 - 2 * t) ^ (m - 1)) ^ 2 = 1 / ((2 * m - 1 : ℕ) : ℝ) := by
    have hsq : ∀ t : ℝ, ((1 - 2 * t) ^ (m - 1)) ^ 2 = (1 - 2 * t) ^ (2 * m - 2) := by
      intro t; rw [← pow_mul]; congr 1; omega
    simp_rw [hsq]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => -((1 - 2 * t) ^ (2 * m - 1)) / (2 * ((2 * m - 1 : ℕ) : ℝ)))
      (f' := fun t : ℝ => (1 - 2 * t) ^ (2 * m - 2))
      (a := (0 : ℝ)) (b := 1)
      (fun t _ => by
        have h1 : HasDerivAt (fun s : ℝ => 1 - 2 * s) (0 - 2 * 1) t :=
          (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul 2)
        have h2 := h1.pow (2 * m - 1)
        have h2m : 2 * m - 1 - 1 = 2 * m - 2 := by omega
        rw [h2m] at h2
        convert (h2.neg).div_const (2 * ((2 * m - 1 : ℕ) : ℝ)) using 1
        field_simp [hne]; ring)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [hftc]
    have hodd : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
    have hneg : (1 - 2 * (1 : ℝ)) ^ (2 * m - 1) = -1 := by
      rw [show (1 : ℝ) - 2 * 1 = -1 by ring, hodd.neg_one_pow]
    rw [hneg]
    norm_num
    field_simp [hne]; ring
  rw [hint]
  field_simp [hne]

/-! Period-6 witness: pat = [1, 0, 0, 1, 1, 0] -/

def pat6Bit (j : ℕ) : Bool :=
  match j % 6 with
  | 0 | 3 | 4 => true
  | _ => false

def pat6Bool (m : ℕ) (i : Fin m) : Bool := pat6Bit i.val

noncomputable def zeta6 : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

noncomputable def coeff6 : Fin 5 → ℂ
  | ⟨0, _⟩ => ⟨-1 / 6, Real.sqrt 3 / 6⟩
  | ⟨1, _⟩ => ⟨1 / 2, -Real.sqrt 3 / 6⟩
  | ⟨2, _⟩ => ⟨1 / 3, 0⟩
  | ⟨3, _⟩ => ⟨1 / 2, Real.sqrt 3 / 6⟩
  | ⟨4, _⟩ => ⟨-1 / 6, -Real.sqrt 3 / 6⟩

lemma zeta6_pow_two : zeta6 ^ 2 = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [zeta6, sq, Complex.mul_re, Complex.mul_im] <;> nlinarith

lemma zeta6_pow_three : zeta6 ^ 3 = -1 := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, zeta6_pow_two]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [zeta6, Complex.mul_re, Complex.mul_im] <;> nlinarith

lemma zeta6_pow_four : zeta6 ^ 4 = ⟨-1 / 2, -Real.sqrt 3 / 2⟩ := by
  rw [show (4 : ℕ) = 3 + 1 by rfl, pow_add, pow_one, zeta6_pow_three]
  apply Complex.ext <;> simp [zeta6] <;> ring

lemma zeta6_pow_five : zeta6 ^ 5 = ⟨1 / 2, -Real.sqrt 3 / 2⟩ := by
  rw [show (5 : ℕ) = 3 + 2 by rfl, pow_add, zeta6_pow_three, zeta6_pow_two]
  apply Complex.ext <;> simp <;> ring

lemma zeta6_pow_six : zeta6 ^ 6 = 1 := by
  rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, zeta6_pow_three]
  norm_num

lemma zeta6_pow_mod (k : ℕ) : zeta6 ^ k = zeta6 ^ (k % 6) := by
  conv_lhs => rw [← Nat.div_add_mod k 6, pow_add, pow_mul, zeta6_pow_six, one_pow, one_mul]

lemma bitSign_pat6Bit_eq_fourier (j : ℕ) :
    (bitSign (pat6Bit j) : ℂ) = ∑ r : Fin 5, coeff6 r * (zeta6 ^ (r.val + 1)) ^ j := by
  have hmod : ∀ r : Fin 5, (zeta6 ^ (r.val + 1)) ^ j = zeta6 ^ (((r.val + 1) * (j % 6)) % 6) := by
    intro r
    rw [← pow_mul, zeta6_pow_mod]
    congr 1
    rw [Nat.mul_mod, Nat.mul_mod (r.val + 1) (j % 6), Nat.mod_mod]
  simp_rw [hmod]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hlt : j % 6 < 6 := Nat.mod_lt j (by omega)
  simp only [pat6Bit, Fin.sum_univ_five]
  have hv0 : (0 : Fin 5).val = 0 := rfl
  have hv1 : (1 : Fin 5).val = 1 := rfl
  have hv2 : (2 : Fin 5).val = 2 := rfl
  have hv3 : (3 : Fin 5).val = 3 := rfl
  have hv4 : (4 : Fin 5).val = 4 := rfl
  rw [hv0, hv1, hv2, hv3, hv4]
  interval_cases (j % 6) <;>
    (norm_num only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod]
     simp only [pow_zero, pow_one, zeta6_pow_two, zeta6_pow_three, zeta6_pow_four, zeta6_pow_five]
     apply Complex.ext <;>
       simp [bitSign, coeff6, zeta6, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] <;>
       nlinarith [hsq])

lemma bernstein_pat6_eq (m : ℕ) (hm : 1 ≤ m) (t : ℝ) :
    ((∑ i : Fin m, bitSign (pat6Bool m i) * (Nat.choose (m - 1) i.val : ℝ) *
        t ^ i.val * (1 - t) ^ (m - 1 - i.val) : ℝ) : ℂ) =
    ∑ r : Fin 5, coeff6 r * ((1 - t : ℂ) + zeta6 ^ (r.val + 1) * (t : ℂ)) ^ (m - 1) := by
  have hlen : m - 1 + 1 = m := by omega
  push_cast
  simp_rw [pat6Bool, bitSign_pat6Bit_eq_fourier]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  rw [add_comm ((1 - t : ℂ)), add_pow, ← Fin.sum_univ_eq_sum_range]
  symm
  refine Finset.sum_equiv (finCongr hlen) (fun _ => by simp) (fun i _ => ?_)
  simp only [finCongr_apply, Fin.val_cast, mul_pow]
  ring

lemma bernstein_pat6_antisymm (k : ℕ) (hk : 1 ≤ k) (t : ℝ) :
    (∑ i : Fin (6 * k), bitSign (pat6Bool (6 * k) i) * (Nat.choose (6 * k - 1) i.val : ℝ) *
        (1 - t) ^ i.val * (1 - (1 - t)) ^ (6 * k - 1 - i.val)) =
    -(∑ i : Fin (6 * k), bitSign (pat6Bool (6 * k) i) * (Nat.choose (6 * k - 1) i.val : ℝ) *
        t ^ i.val * (1 - t) ^ (6 * k - 1 - i.val)) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_equiv (Equiv.ofBijective Fin.rev (Function.Involutive.bijective Fin.rev_rev)) (fun _ => by simp) (fun i _ => ?_)
  simp only [Equiv.ofBijective_apply, Fin.val_rev]
  have hrev_eq : 6 * k - (i.val + 1) = 6 * k - 1 - i.val := by omega
  have hsub : 6 * k - 1 - (6 * k - 1 - i.val) = i.val := by omega
  have hch : Nat.choose (6 * k - 1) (6 * k - 1 - i.val) = Nat.choose (6 * k - 1) i.val :=
    Nat.choose_symm (by omega)
  have hsign : bitSign (pat6Bool (6 * k) i) = -bitSign (pat6Bool (6 * k) (Fin.rev i)) := by
    have hmod : (Fin.rev i).val % 6 = 5 - i.val % 6 := by
      rw [Fin.val_rev]; omega
    have hlt : i.val % 6 < 6 := Nat.mod_lt _ (by omega)
    unfold pat6Bool pat6Bit
    rw [hmod]
    generalize i.val % 6 = r at hlt ⊢
    interval_cases r <;> simp [bitSign]
  rw [hrev_eq, hsub, hch, hsign]
  ring

lemma norm_zeta6_pow (r : Fin 5) : ‖zeta6 ^ (r.val + 1)‖ = 1 := by
  rw [norm_pow]
  have hz : ‖zeta6‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [zeta6]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    rw [show (1 / 2 : ℝ) * (1 / 2) + Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 1 by nlinarith]
    exact Real.sqrt_one
  rw [hz, one_pow]

lemma re_zeta6_pow_le_half (r : Fin 5) : (zeta6 ^ (r.val + 1)).re ≤ 1 / 2 := by
  fin_cases r <;> dsimp only
  · simp [zeta6]
  · rw [show (1 : ℕ) + 1 = 2 from rfl, zeta6_pow_two]; norm_num
  · rw [show (2 : ℕ) + 1 = 3 from rfl, zeta6_pow_three]; norm_num
  · rw [show (3 : ℕ) + 1 = 4 from rfl, zeta6_pow_four]; norm_num
  · rw [show (4 : ℕ) + 1 = 5 from rfl, zeta6_pow_five]

lemma norm_lin_le_exp (r : Fin 5) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    ‖(1 - t : ℂ) + zeta6 ^ (r.val + 1) * (t : ℂ)‖ ≤ Real.exp (-t / 4) := by
  have hre : (zeta6 ^ (r.val + 1)).re ≤ 1 / 2 := re_zeta6_pow_le_half r
  have hnorm : ‖zeta6 ^ (r.val + 1)‖ = 1 := norm_zeta6_pow r
  have hnsq : Complex.normSq (zeta6 ^ (r.val + 1)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
  have hsq_le : ‖(1 - t : ℂ) + zeta6 ^ (r.val + 1) * (t : ℂ)‖ ^ 2 ≤ Real.exp (-t / 2) := by
    rw [← Complex.normSq_eq_norm_sq]
    have hexp : Complex.normSq ((1 - t : ℂ) + zeta6 ^ (r.val + 1) * (t : ℂ)) =
        (1 - t) ^ 2 + 2 * (1 - t) * t * (zeta6 ^ (r.val + 1)).re +
          t ^ 2 * Complex.normSq (zeta6 ^ (r.val + 1)) := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im]
      ring
    rw [hexp, hnsq, mul_one]
    have h1 : (1 - t) ^ 2 + 2 * (1 - t) * t * (zeta6 ^ (r.val + 1)).re + t ^ 2 ≤ 1 - t / 2 := by
      have h2t : 0 ≤ 2 * (1 - t) * t := by nlinarith
      nlinarith
    have h2 : 1 - t / 2 ≤ Real.exp (-t / 2) := by
      linarith [Real.add_one_le_exp (-t / 2)]
    linarith
  have hsqrt : Real.sqrt (Real.exp (-t / 2)) = Real.exp (-t / 4) := by
    rw [← Real.exp_half]
    congr 1; ring
  calc ‖(1 - t : ℂ) + zeta6 ^ (r.val + 1) * (t : ℂ)‖
      = Real.sqrt (‖(1 - t : ℂ) + zeta6 ^ (r.val + 1) * (t : ℂ)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (Real.exp (-t / 2)) := Real.sqrt_le_sqrt hsq_le
    _ = Real.exp (-t / 4) := hsqrt

lemma sum_norm_coeff6_le : ∑ r : Fin 5, ‖coeff6 r‖ ≤ 3 := by
  rw [Fin.sum_univ_five]
  have h0 : ‖coeff6 0‖ ≤ 1 / 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp only [coeff6]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    calc Real.sqrt ((-1 / 6) * (-1 / 6) + Real.sqrt 3 / 6 * (Real.sqrt 3 / 6))
        ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 / 2 := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : ‖coeff6 1‖ ≤ 2 / 3 := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp only [coeff6]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    calc Real.sqrt ((1 / 2) * (1 / 2) + -Real.sqrt 3 / 6 * (-Real.sqrt 3 / 6))
        ≤ Real.sqrt (4 / 9) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 / 3 := by rw [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2 : ‖coeff6 2‖ ≤ 1 / 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp only [coeff6]
    calc Real.sqrt ((1 / 3) * (1 / 3) + 0 * 0)
        ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt (by norm_num)
      _ = 1 / 2 := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h3 : ‖coeff6 3‖ ≤ 2 / 3 := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp only [coeff6]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    calc Real.sqrt ((1 / 2) * (1 / 2) + Real.sqrt 3 / 6 * (Real.sqrt 3 / 6))
        ≤ Real.sqrt (4 / 9) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 / 3 := by rw [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h4 : ‖coeff6 4‖ ≤ 1 / 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp only [coeff6]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    calc Real.sqrt ((-1 / 6) * (-1 / 6) + -Real.sqrt 3 / 6 * (-Real.sqrt 3 / 6))
        ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 / 2 := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

lemma norm_pow_sub_pow_le {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (M : ℕ) :
    ‖a ^ M - b ^ M‖ ≤ (M : ℝ) * ‖a - b‖ := by
  induction M with
  | zero => simp
  | succ n ih =>
    have hstep : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by ring
    rw [hstep]
    have h1 : ‖a * (a ^ n - b ^ n)‖ ≤ (n : ℝ) * ‖a - b‖ := by
      rw [norm_mul]
      calc ‖a‖ * ‖a ^ n - b ^ n‖ ≤ 1 * ((n : ℝ) * ‖a - b‖) :=
            mul_le_mul ha ih (norm_nonneg _) zero_le_one
        _ = (n : ℝ) * ‖a - b‖ := one_mul _
    have h2 : ‖(a - b) * b ^ n‖ ≤ ‖a - b‖ := by
      rw [norm_mul, norm_pow]
      have hbn : ‖b‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hb
      calc ‖a - b‖ * ‖b‖ ^ n ≤ ‖a - b‖ * 1 :=
            mul_le_mul_of_nonneg_left hbn (norm_nonneg _)
        _ = ‖a - b‖ := mul_one _
    calc ‖a * (a ^ n - b ^ n) + (a - b) * b ^ n‖
        ≤ ‖a * (a ^ n - b ^ n)‖ + ‖(a - b) * b ^ n‖ := norm_add_le _ _
      _ ≤ (n : ℝ) * ‖a - b‖ + ‖a - b‖ := add_le_add h1 h2
      _ = ((n + 1 : ℕ) : ℝ) * ‖a - b‖ := by push_cast; ring

lemma norm_exp_sub_one_sub_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.exp w - (1 + w)‖ ≤ ‖w‖ ^ 2 := by
  have hb := Complex.exp_bound hw (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at hb
  have hfac : ((2 + 1 : ℕ) : ℝ) / ((Nat.factorial 2 : ℕ) * (2 : ℕ)) ≤ 1 := by norm_num
  have hsq : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
  calc ‖Complex.exp w - (1 + w)‖
      ≤ ‖w‖ ^ 2 * (((2 + 1 : ℕ) : ℝ) / ((Nat.factorial 2 : ℕ) * (2 : ℕ))) := hb
    _ ≤ ‖w‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hfac hsq
    _ = ‖w‖ ^ 2 := mul_one _

lemma sum_poisson_exact :
    (∑ r : Fin 5, ∑ s : Fin 5,
      coeff6 r * coeff6 s / (2 - zeta6 ^ (r.val + 1) - zeta6 ^ (s.val + 1))) = (815 / 3276 : ℂ) := by
  have hv0 : (0 : Fin 5).val = 0 := rfl
  have hv1 : (1 : Fin 5).val = 1 := rfl
  have hv2 : (2 : Fin 5).val = 2 := rfl
  have hv3 : (3 : Fin 5).val = 3 := rfl
  have hv4 : (4 : Fin 5).val = 4 := rfl
  simp only [Fin.sum_univ_five]
  rw [hv0, hv1, hv2, hv3, hv4]
  norm_num only [Nat.reduceAdd]
  simp only [pow_one, zeta6_pow_two, zeta6_pow_three, zeta6_pow_four, zeta6_pow_five]
  simp only [coeff6, zeta6]
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;>
    (simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq_apply,
      Complex.re_ofNat, Complex.im_ofNat,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im]
     ring_nf
     try (simp only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num))

lemma varQuadForm_pat6_lt_alternating (k : ℕ) (hk10 : 10 ^ 10 ≤ k) :
    varQuadForm (6 * k) (pat6Bool (6 * k)) < varQuadForm (6 * k) (alternatingDeletionOutput (6 * k)) := by
  have hk : 1 ≤ k := by omega
  have hm : 1 ≤ 6 * k := by omega
  set m : ℕ := 6 * k
  set M : ℕ := m - 1
  have hM_ge_nat : 6 * 10 ^ 10 - 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : 0 < M := by omega
    exact_mod_cast this
  have hM_ge : (80 : ℝ) ≤ (M : ℝ) := by
    have : 80 ≤ M := by omega
    exact_mod_cast this
  have hM_big : (6 * 10 ^ 10 - 1 : ℝ) ≤ (M : ℝ) := by
    have h1 : ((59999999999 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge_nat
    push_cast at h1
    linarith
  rw [varQuadForm_eq_bernstein_integral m hm (pat6Bool m), varQuadForm_alternating m hm]
  have hchoose_pos : (0 : ℝ) < (Nat.choose (2 * m - 2) (m - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  suffices hgoal : ((2 * m - 1 : ℕ) : ℝ) *
      ∫ t in (0 : ℝ)..1,
        (∑ i : Fin m, bitSign (pat6Bool m i) * (Nat.choose (m - 1) i.val : ℝ) *
          t ^ i.val * (1 - t) ^ (m - 1 - i.val)) ^ 2 < 1 by
    nlinarith
  let P : ℝ → ℝ := fun t =>
    ∑ i : Fin m, bitSign (pat6Bool m i) * (Nat.choose (m - 1) i.val : ℝ) *
      t ^ i.val * (1 - t) ^ (m - 1 - i.val)
  have hP_cont : Continuous P := by fun_prop
  have hsymm : ∫ t in (0 : ℝ)..1, (P t) ^ 2 = 2 * ∫ t in (0 : ℝ)..(1 / 2), (P t) ^ 2 := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (Continuous.intervalIntegrable (hP_cont.pow 2) 0 (1 / 2))
      (Continuous.intervalIntegrable (hP_cont.pow 2) (1 / 2) 1)).symm
    have hright : ∫ t in (1 / 2 : ℝ)..1, (P t) ^ 2 = ∫ t in (0 : ℝ)..(1 / 2), (P t) ^ 2 := by
      have hcomp := intervalIntegral.integral_comp_sub_left (fun t => (P t) ^ 2) (1 : ℝ) (a := (1 / 2 : ℝ)) (b := 1)
      norm_num at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have ha := bernstein_pat6_antisymm k hk t
      change (P t) ^ 2 = (P (1 - t)) ^ 2
      simp only [P, m]
      rw [ha, neg_sq]
    change ∫ t in (0 : ℝ)..1, (P ^ 2) t = 2 * ∫ t in (0 : ℝ)..(1 / 2), (P ^ 2) t
    change ∫ t in (1 / 2 : ℝ)..1, (P ^ 2) t = ∫ t in (0 : ℝ)..(1 / 2), (P ^ 2) t at hright
    linarith
  have hchg : (M : ℝ) * ∫ t in (0 : ℝ)..(1 / 2), (P t) ^ 2 =
      ∫ u in (0 : ℝ)..((M : ℝ) / 2), (P (u / (M : ℝ))) ^ 2 := by
    have hc := intervalIntegral.integral_comp_div (f := fun t => (P t) ^ 2) (a := (0 : ℝ)) (b := (M : ℝ) / 2) hM_pos.ne'
    rw [zero_div, div_div, mul_comm (2 : ℝ) (M : ℝ), ← div_div, div_self hM_pos.ne'] at hc
    rw [hc, smul_eq_mul]
  have hsplit2 : ∫ u in (0 : ℝ)..((M : ℝ) / 2), (P (u / (M : ℝ))) ^ 2 =
      (∫ u in (0 : ℝ)..40, (P (u / (M : ℝ))) ^ 2) +
      (∫ u in (40 : ℝ)..((M : ℝ) / 2), (P (u / (M : ℝ))) ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (Continuous.intervalIntegrable ((hP_cont.comp (continuous_id.div_const _)).pow 2) 0 40)
      (Continuous.intervalIntegrable ((hP_cont.comp (continuous_id.div_const _)).pow 2) 40 ((M : ℝ) / 2))).symm
  have hP_bound : ∀ u : ℝ, 0 ≤ u → u ≤ (M : ℝ) / 2 → |P (u / (M : ℝ))| ≤ 3 * Real.exp (-u / 4) := by
    intro u hu0 hu1
    have ht0 : 0 ≤ u / (M : ℝ) := div_nonneg hu0 hM_pos.le
    have ht1 : u / (M : ℝ) ≤ 1 / 2 := (div_le_iff₀ hM_pos).mpr (by linarith)
    have hnorm : |P (u / (M : ℝ))| = ‖(P (u / (M : ℝ)) : ℂ)‖ := (Complex.norm_real _).symm
    rw [hnorm]
    have hbeq : (P (u / (M : ℝ)) : ℂ) =
        ∑ r : Fin 5, coeff6 r * ((1 - ((u / (M : ℝ) : ℝ) : ℂ)) + zeta6 ^ (r.val + 1) * ((u / (M : ℝ) : ℝ) : ℂ)) ^ M :=
      bernstein_pat6_eq m hm (u / (M : ℝ))
    rw [hbeq]
    calc ‖∑ r : Fin 5, coeff6 r * ((1 - ((u / (M : ℝ) : ℝ) : ℂ)) + zeta6 ^ (r.val + 1) * ((u / (M : ℝ) : ℝ) : ℂ)) ^ M‖
        ≤ ∑ r : Fin 5, ‖coeff6 r * ((1 - ((u / (M : ℝ) : ℝ) : ℂ)) + zeta6 ^ (r.val + 1) * ((u / (M : ℝ) : ℝ) : ℂ)) ^ M‖ :=
          norm_sum_le _ _
      _ ≤ ∑ r : Fin 5, ‖coeff6 r‖ * Real.exp (-u / 4) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [norm_mul, norm_pow]
          have h1 := norm_lin_le_exp r ht0 ht1
          have h2 : ‖(1 - ((u / (M : ℝ) : ℝ) : ℂ)) + zeta6 ^ (r.val + 1) * ((u / (M : ℝ) : ℝ) : ℂ)‖ ^ M ≤
              (Real.exp (-(u / (M : ℝ)) / 4)) ^ M :=
            pow_le_pow_left₀ (norm_nonneg _) h1 M
          rw [← Real.exp_nat_mul] at h2
          have harg : (M : ℝ) * (-(u / (M : ℝ)) / 4) = -u / 4 := by field_simp [hM_pos.ne']
          rw [harg] at h2
          exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = (∑ r : Fin 5, ‖coeff6 r‖) * Real.exp (-u / 4) := (Finset.sum_mul _ _ _).symm
      _ ≤ 3 * Real.exp (-u / 4) := mul_le_mul_of_nonneg_right sum_norm_coeff6_le (Real.exp_pos _).le
  have htail : ∫ u in (40 : ℝ)..((M : ℝ) / 2), (P (u / (M : ℝ))) ^ 2 ≤ 1 / 50000 := by
    have hle : ∫ u in (40 : ℝ)..((M : ℝ) / 2), (P (u / (M : ℝ))) ^ 2 ≤
        ∫ u in (40 : ℝ)..((M : ℝ) / 2), 9 * Real.exp (-u / 2) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (Continuous.intervalIntegrable ((hP_cont.comp (continuous_id.div_const _)).pow 2) 40 ((M : ℝ) / 2))
        (Continuous.intervalIntegrable (by fun_prop) 40 ((M : ℝ) / 2)) ?_
      intro u hu
      have hb := hP_bound u (by linarith [hu.1]) hu.2
      have hsq : (P (u / (M : ℝ))) ^ 2 ≤ (3 * Real.exp (-u / 4)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      have hexp : (3 * Real.exp (-u / 4)) ^ 2 = 9 * Real.exp (-u / 2) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        have harg : (2 : ℕ) * (-u / 4) = -u / 2 := by push_cast; ring
        rw [harg]; norm_num
      linarith
    have heval : ∫ u in (40 : ℝ)..((M : ℝ) / 2), 9 * Real.exp (-u / 2) =
        18 * Real.exp (-20) - 18 * Real.exp (-((M : ℝ) / 2) / 2) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ => -18 * Real.exp (-u / 2))
        (f' := fun u : ℝ => 9 * Real.exp (-u / 2))
        (a := (40 : ℝ)) (b := (M : ℝ) / 2)
        (fun u _ => by
          have h1 : HasDerivAt (fun s : ℝ => -s / 2) (-1 / 2) u := by
            simpa using ((hasDerivAt_id u).neg).div_const 2
          convert (h1.exp).const_mul (-18 : ℝ) using 1
          ring)
        (Continuous.intervalIntegrable (by fun_prop) 40 ((M : ℝ) / 2))
      rw [hftc]; norm_num; ring
    have hexp20 : Real.exp (-20) ≤ (1 / 2 : ℝ) ^ 20 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h20 : (2 : ℝ) ^ 20 ≤ Real.exp 20 := by
        calc (2 : ℝ) ^ 20 ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) h2 20
          _ = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
      rw [Real.exp_neg, one_div, inv_pow]
      exact inv_anti₀ (by positivity) h20
    have hpos_tail : 0 ≤ 18 * Real.exp (-((M : ℝ) / 2) / 2) := by positivity
    calc ∫ u in (40 : ℝ)..((M : ℝ) / 2), (P (u / (M : ℝ))) ^ 2
        ≤ 18 * Real.exp (-20) - 18 * Real.exp (-((M : ℝ) / 2) / 2) := by linarith
      _ ≤ 18 * (1 / 2 : ℝ) ^ 20 := by linarith
      _ ≤ 1 / 50000 := by norm_num
  let fC : ℝ → ℂ := fun u => ∑ r : Fin 5, coeff6 r * Complex.exp ((zeta6 ^ (r.val + 1) - 1) * (u : ℂ))
  have hfC_norm : ∀ u : ℝ, 0 ≤ u → ‖fC u‖ ≤ 3 := by
    intro u hu
    calc ‖fC u‖ ≤ ∑ r : Fin 5, ‖coeff6 r * Complex.exp ((zeta6 ^ (r.val + 1) - 1) * (u : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ r : Fin 5, ‖coeff6 r‖ := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [norm_mul, Complex.norm_exp]
          have hre : ((zeta6 ^ (r.val + 1) - 1) * (u : ℂ)).re ≤ 0 := by
            simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
            have := re_zeta6_pow_le_half r
            nlinarith
          have hexp1 : Real.exp ((zeta6 ^ (r.val + 1) - 1) * (u : ℂ)).re ≤ 1 := Real.exp_le_one_iff.mpr hre
          calc ‖coeff6 r‖ * Real.exp ((zeta6 ^ (r.val + 1) - 1) * (u : ℂ)).re
              ≤ ‖coeff6 r‖ * 1 := mul_le_mul_of_nonneg_left hexp1 (norm_nonneg _)
            _ = ‖coeff6 r‖ := mul_one _
      _ ≤ 3 := sum_norm_coeff6_le
  have hdiff_u : ∀ u : ℝ, 0 ≤ u → u ≤ 40 →
      ‖((P (u / (M : ℝ)) : ℂ) ^ 2) - (fC u) ^ 2‖ ≤ 120000 / (M : ℝ) := by
    intro u hu0 hu40
    have hP3 : ‖(P (u / (M : ℝ)) : ℂ)‖ ≤ 3 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hb := hP_bound u hu0 (by linarith)
      have hexp1 : Real.exp (-u / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hPf : ‖(P (u / (M : ℝ)) : ℂ) - fC u‖ ≤ 19200 / (M : ℝ) := by
      have hbeq : (P (u / (M : ℝ)) : ℂ) =
          ∑ r : Fin 5, coeff6 r * ((1 - ((u / (M : ℝ) : ℝ) : ℂ)) + zeta6 ^ (r.val + 1) * ((u / (M : ℝ) : ℝ) : ℂ)) ^ M :=
        bernstein_pat6_eq m hm (u / (M : ℝ))
      rw [hbeq]
      simp only [fC, ← Finset.sum_sub_distrib, ← mul_sub]
      calc ‖∑ r : Fin 5, coeff6 r * (((1 - ((u / (M : ℝ) : ℝ) : ℂ)) + zeta6 ^ (r.val + 1) * ((u / (M : ℝ) : ℝ) : ℂ)) ^ M -
              Complex.exp ((zeta6 ^ (r.val + 1) - 1) * (u : ℂ)))‖
          ≤ ∑ r : Fin 5, ‖coeff6 r * (((1 - ((u / (M : ℝ) : ℝ) : ℂ)) + zeta6 ^ (r.val + 1) * ((u / (M : ℝ) : ℝ) : ℂ)) ^ M -
              Complex.exp ((zeta6 ^ (r.val + 1) - 1) * (u : ℂ)))‖ := norm_sum_le _ _
        _ ≤ ∑ r : Fin 5, ‖coeff6 r‖ * (6400 / (M : ℝ)) := by
            refine Finset.sum_le_sum fun r _ => ?_
            rw [norm_mul]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            let w : ℂ := (zeta6 ^ (r.val + 1) - 1) * ((u / (M : ℝ) : ℝ) : ℂ)
            have hw_eq1 : (1 - ((u / (M : ℝ) : ℝ) : ℂ)) + zeta6 ^ (r.val + 1) * ((u / (M : ℝ) : ℝ) : ℂ) = 1 + w := by
              simp only [w]; ring
            have hw_eq2 : Complex.exp ((zeta6 ^ (r.val + 1) - 1) * (u : ℂ)) = (Complex.exp w) ^ M := by
              rw [← Complex.exp_nat_mul]
              congr 1
              simp only [w, Complex.ofReal_div, Complex.ofReal_natCast]
              have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              field_simp [hMc]
            rw [hw_eq1, hw_eq2]
            have ha1 : ‖(1 : ℂ) + w‖ ≤ 1 := by
              rw [← hw_eq1]
              calc ‖(1 - ((u / (M : ℝ) : ℝ) : ℂ)) + zeta6 ^ (r.val + 1) * ((u / (M : ℝ) : ℝ) : ℂ)‖
                  ≤ Real.exp (-(u / (M : ℝ)) / 4) := norm_lin_le_exp r (div_nonneg hu0 hM_pos.le) ((div_le_iff₀ hM_pos).mpr (by linarith))
                _ ≤ 1 := Real.exp_le_one_iff.mpr (by have := div_nonneg hu0 hM_pos.le; linarith)
            have hb1 : ‖Complex.exp w‖ ≤ 1 := by
              rw [Complex.norm_exp]
              refine Real.exp_le_one_iff.mpr ?_
              simp only [w, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
              have := re_zeta6_pow_le_half r
              have := div_nonneg hu0 hM_pos.le
              nlinarith
            have hw_norm : ‖w‖ ≤ 80 / (M : ℝ) := by
              simp only [w, norm_mul, Complex.norm_real, Real.norm_eq_abs]
              have hzeta : ‖zeta6 ^ (r.val + 1) - 1‖ ≤ 2 := by
                calc ‖zeta6 ^ (r.val + 1) - 1‖ ≤ ‖zeta6 ^ (r.val + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
                  _ = 1 + 1 := by rw [norm_zeta6_pow, norm_one]
                  _ = 2 := by norm_num
              have huM : |u / (M : ℝ)| ≤ 40 / (M : ℝ) := by
                rw [abs_of_nonneg (div_nonneg hu0 hM_pos.le)]
                exact div_le_div_of_nonneg_right hu40 hM_pos.le
              calc ‖zeta6 ^ (r.val + 1) - 1‖ * |u / (M : ℝ)|
                  ≤ 2 * (40 / (M : ℝ)) := mul_le_mul hzeta huM (abs_nonneg _) (by norm_num)
                _ = 80 / (M : ℝ) := by ring
            have hw1 : ‖w‖ ≤ 1 := le_trans hw_norm ((div_le_one hM_pos).mpr hM_ge)
            have hstep := norm_pow_sub_pow_le ha1 hb1 M
            have hexp_b : ‖(1 + w) - Complex.exp w‖ ≤ ‖w‖ ^ 2 := by
              rw [norm_sub_rev]
              exact norm_exp_sub_one_sub_le hw1
            have hsq_b : ‖w‖ ^ 2 ≤ (80 / (M : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_norm 2
            calc ‖(1 + w) ^ M - Complex.exp w ^ M‖
                ≤ (M : ℝ) * ‖(1 + w) - Complex.exp w‖ := hstep
              _ ≤ (M : ℝ) * ((80 / (M : ℝ)) ^ 2) := mul_le_mul_of_nonneg_left (le_trans hexp_b hsq_b) hM_pos.le
              _ = 6400 / (M : ℝ) := by field_simp [hM_pos.ne']; ring
        _ = (∑ r : Fin 5, ‖coeff6 r‖) * (6400 / (M : ℝ)) := (Finset.sum_mul _ _ _).symm
        _ ≤ 3 * (6400 / (M : ℝ)) := mul_le_mul_of_nonneg_right sum_norm_coeff6_le (by positivity)
        _ = 19200 / (M : ℝ) := by ring
    have hfac : ((P (u / (M : ℝ)) : ℂ) ^ 2) - (fC u) ^ 2 =
        ((P (u / (M : ℝ)) : ℂ) - fC u) * ((P (u / (M : ℝ)) : ℂ) + fC u) := by ring
    rw [hfac, norm_mul]
    have hsum6 : ‖(P (u / (M : ℝ)) : ℂ) + fC u‖ ≤ 6 := by
      calc ‖(P (u / (M : ℝ)) : ℂ) + fC u‖ ≤ ‖(P (u / (M : ℝ)) : ℂ)‖ + ‖fC u‖ := norm_add_le _ _
        _ ≤ 3 + 3 := add_le_add hP3 (hfC_norm u hu0)
        _ = 6 := by norm_num
    calc ‖(P (u / (M : ℝ)) : ℂ) - fC u‖ * ‖(P (u / (M : ℝ)) : ℂ) + fC u‖
        ≤ (19200 / (M : ℝ)) * 6 := mul_le_mul hPf hsum6 (norm_nonneg _) (by positivity)
      _ ≤ 120000 / (M : ℝ) := by
          rw [show (19200 : ℝ) / (M : ℝ) * 6 = 115200 / (M : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by norm_num) hM_pos.le
  let FC : ℝ → ℂ := fun u =>
    ∑ r : Fin 5, ∑ s : Fin 5,
      (coeff6 r * coeff6 s / (zeta6 ^ (r.val + 1) + zeta6 ^ (s.val + 1) - 2)) *
        Complex.exp ((zeta6 ^ (r.val + 1) + zeta6 ^ (s.val + 1) - 2) * (u : ℂ))
  have hdenom_ne : ∀ r s : Fin 5, zeta6 ^ (r.val + 1) + zeta6 ^ (s.val + 1) - 2 ≠ 0 := by
    intro r s h
    have hre : (zeta6 ^ (r.val + 1) + zeta6 ^ (s.val + 1) - 2).re ≤ -1 := by
      simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat]
      linarith [re_zeta6_pow_le_half r, re_zeta6_pow_le_half s]
    rw [h, Complex.zero_re] at hre
    linarith
  have hFTC_fC : ∫ u in (0 : ℝ)..40, (fC u) ^ 2 = FC 40 - FC 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) 0 40)
    have hsq_eq : (fC u) ^ 2 = ∑ r : Fin 5, ∑ s : Fin 5,
        (coeff6 r * coeff6 s) * Complex.exp ((zeta6 ^ (r.val + 1) + zeta6 ^ (s.val + 1) - 2) * (u : ℂ)) := by
      simp only [fC, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [show (coeff6 r * Complex.exp ((zeta6 ^ (r.val + 1) - 1) * (u : ℂ))) *
            (coeff6 s * Complex.exp ((zeta6 ^ (s.val + 1) - 1) * (u : ℂ))) =
          (coeff6 r * coeff6 s) * (Complex.exp ((zeta6 ^ (r.val + 1) - 1) * (u : ℂ)) *
            Complex.exp ((zeta6 ^ (s.val + 1) - 1) * (u : ℂ))) by ring, ← Complex.exp_add]
      congr 2; ring
    rw [hsq_eq]
    refine HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum fun s _ => ?_
    let a : ℂ := zeta6 ^ (r.val + 1) + zeta6 ^ (s.val + 1) - 2
    have ha : a ≠ 0 := hdenom_ne r s
    have h1 : HasDerivAt (fun t : ℝ => a * (t : ℂ)) a u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul a
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp (a * (t : ℂ))) (Complex.exp (a * (u : ℂ)) * a) u :=
      h1.cexp
    convert h2.const_mul (coeff6 r * coeff6 s / a) using 1
    field_simp [ha]
    rw [mul_comm (u : ℂ) a]
  have hFC0 : -FC 0 = (815 / 3276 : ℂ) := by
    simp only [FC, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, ← Finset.sum_neg_distrib]
    rw [← sum_poisson_exact]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [← neg_div, div_eq_div_iff (hdenom_ne r s) (by intro h; apply hdenom_ne r s; linear_combination -h)]
    ring
  have hFC40 : ‖FC 40‖ ≤ 1 / 50000 := by
    have hsum : ‖FC 40‖ ≤ ∑ r : Fin 5, ∑ s : Fin 5, ‖coeff6 r‖ * ‖coeff6 s‖ * Real.exp (-40) := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun r _ => ?_)
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun s _ => ?_)
      rw [norm_mul, norm_div, norm_mul, Complex.norm_exp]
      have hre : ((zeta6 ^ (r.val + 1) + zeta6 ^ (s.val + 1) - 2) * (40 : ℂ)).re ≤ -40 := by
        simp only [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.im_ofNat]
        linarith [re_zeta6_pow_le_half r, re_zeta6_pow_le_half s]
      have hden1 : 1 ≤ ‖zeta6 ^ (r.val + 1) + zeta6 ^ (s.val + 1) - 2‖ := by
        have h1 : (1 : ℝ) ≤ |(zeta6 ^ (r.val + 1) + zeta6 ^ (s.val + 1) - 2).re| := by
          have hr : (zeta6 ^ (r.val + 1) + zeta6 ^ (s.val + 1) - 2).re ≤ -1 := by
            simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat]
            linarith [re_zeta6_pow_le_half r, re_zeta6_pow_le_half s]
          rw [abs_of_nonpos (by linarith)]; linarith
        exact le_trans h1 (Complex.abs_re_le_norm _)
      have hdiv : ‖coeff6 r‖ * ‖coeff6 s‖ / ‖zeta6 ^ (r.val + 1) + zeta6 ^ (s.val + 1) - 2‖ ≤ ‖coeff6 r‖ * ‖coeff6 s‖ :=
        div_le_self (by positivity) hden1
      exact mul_le_mul hdiv (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le (by positivity)
    have hfactor : (∑ r : Fin 5, ∑ s : Fin 5, ‖coeff6 r‖ * ‖coeff6 s‖ * Real.exp (-40)) =
        (∑ r : Fin 5, ‖coeff6 r‖) * (∑ s : Fin 5, ‖coeff6 s‖) * Real.exp (-40) := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_mul]
    rw [hfactor] at hsum
    have hexp40 : Real.exp (-40) ≤ (1 / 2 : ℝ) ^ 40 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h40 : (2 : ℝ) ^ 40 ≤ Real.exp 40 := by
        calc (2 : ℝ) ^ 40 ≤ (Real.exp 1) ^ 40 := pow_le_pow_left₀ (by norm_num) h2 40
          _ = Real.exp 40 := by rw [← Real.exp_nat_mul]; norm_num
      rw [Real.exp_neg, one_div, inv_pow]
      exact inv_anti₀ (by positivity) h40
    have h9 : (∑ r : Fin 5, ‖coeff6 r‖) * (∑ s : Fin 5, ‖coeff6 s‖) ≤ 9 := by
      have h3 := sum_norm_coeff6_le
      have h0 : 0 ≤ ∑ r : Fin 5, ‖coeff6 r‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      nlinarith
    calc ‖FC 40‖ ≤ 9 * (1 / 2 : ℝ) ^ 40 := le_trans hsum (mul_le_mul h9 hexp40 (Real.exp_pos _).le (by norm_num))
      _ ≤ 1 / 50000 := by norm_num
  have hmain : ∫ u in (0 : ℝ)..40, (P (u / (M : ℝ))) ^ 2 ≤ 815 / 3276 + 1 / 50000 + 4800000 / (M : ℝ) := by
    have hcast : ((∫ u in (0 : ℝ)..40, (P (u / (M : ℝ))) ^ 2 : ℝ) : ℂ) =
        ∫ u in (0 : ℝ)..40, ((P (u / (M : ℝ)) : ℂ) ^ 2) := by
      have hc := Complex.ofRealCLM.intervalIntegral_comp_comm (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 40)
        (f := fun u : ℝ => (P (u / (M : ℝ))) ^ 2)
        (Continuous.intervalIntegrable (by fun_prop) 0 40)
      simpa using hc.symm
    have hdiff_int : ‖(∫ u in (0 : ℝ)..40, ((P (u / (M : ℝ)) : ℂ) ^ 2)) - (∫ u in (0 : ℝ)..40, (fC u) ^ 2)‖ ≤
        4800000 / (M : ℝ) := by
      have hint1 : IntervalIntegrable (fun u : ℝ => ((P (u / (M : ℝ)) : ℂ) ^ 2)) MeasureTheory.volume 0 40 :=
        Continuous.intervalIntegrable (by fun_prop) 0 40
      have hint2 : IntervalIntegrable (fun u : ℝ => (fC u) ^ 2) MeasureTheory.volume 0 40 :=
        Continuous.intervalIntegrable (by fun_prop) 0 40
      rw [← intervalIntegral.integral_sub hint1 hint2]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 40)
        (C := 120000 / (M : ℝ))
        (fun u hu => hdiff_u u (by rw [Set.uIoc_of_le (by norm_num)] at hu; linarith [hu.1])
          (by rw [Set.uIoc_of_le (by norm_num)] at hu; linarith [hu.2]))
      calc ‖∫ u in (0 : ℝ)..40, ((P (u / (M : ℝ)) : ℂ) ^ 2 - (fC u) ^ 2)‖
          ≤ (120000 / (M : ℝ)) * |(40 : ℝ) - 0| := hb
        _ = 4800000 / (M : ℝ) := by norm_num; ring
    rw [← hcast, hFTC_fC] at hdiff_int
    have hre_diff : (∫ u in (0 : ℝ)..40, (P (u / (M : ℝ))) ^ 2) - (FC 40 - FC 0).re ≤ 4800000 / (M : ℝ) := by
      have h1 : (((∫ u in (0 : ℝ)..40, (P (u / (M : ℝ))) ^ 2 : ℝ) : ℂ) - (FC 40 - FC 0)).re ≤
          ‖((∫ u in (0 : ℝ)..40, (P (u / (M : ℝ))) ^ 2 : ℝ) : ℂ) - (FC 40 - FC 0)‖ := Complex.re_le_norm _
      rw [Complex.sub_re, Complex.ofReal_re] at h1
      linarith
    have hFC_re : (FC 40 - FC 0).re ≤ 815 / 3276 + 1 / 50000 := by
      rw [sub_eq_add_neg, Complex.add_re, hFC0]
      have h1 : (FC 40).re ≤ ‖FC 40‖ := Complex.re_le_norm _
      have h2 : ((815 / 3276 : ℂ)).re = 815 / 3276 := by norm_num
      linarith
    linarith
  have hhalf : (M : ℝ) * ∫ t in (0 : ℝ)..(1 / 2), (P t) ^ 2 ≤ 815 / 3276 + 2 / 50000 + 4800000 / (M : ℝ) := by
    linarith
  have h2m_eq : ((2 * m - 1 : ℕ) : ℝ) = 2 * (M : ℝ) + 1 := by
    have : 2 * m - 1 = 2 * M + 1 := by omega
    rw [this]; push_cast; ring
  rw [hsymm, h2m_eq]
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have htot : (2 * (M : ℝ) + 1) * (2 * ∫ t in (0 : ℝ)..(1 / 2), (P t) ^ 2) =
      (2 * (2 * (M : ℝ) + 1) / (M : ℝ)) * ((M : ℝ) * ∫ t in (0 : ℝ)..(1 / 2), (P t) ^ 2) := by
    field_simp [hM_ne]
  rw [htot]
  have hfac_le : 2 * (2 * (M : ℝ) + 1) / (M : ℝ) ≤ 4 + 2 / (6 * 10 ^ 10 - 1 : ℝ) := by
    rw [show 2 * (2 * (M : ℝ) + 1) / (M : ℝ) = 4 + 2 / (M : ℝ) by field_simp [hM_ne]; ring]
    have hinv : 2 / (M : ℝ) ≤ 2 / (6 * 10 ^ 10 - 1 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hM_big
    linarith
  have hinv2 : 4800000 / (M : ℝ) ≤ 4800000 / (6 * 10 ^ 10 - 1 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hM_big
  have hhalf_pos : 0 ≤ (M : ℝ) * ∫ t in (0 : ℝ)..(1 / 2), (P t) ^ 2 := by
    apply mul_nonneg hM_pos.le
    exact intervalIntegral.integral_nonneg (by norm_num) (fun t _ => sq_nonneg _)
  have hfac_pos : 0 ≤ 2 * (2 * (M : ℝ) + 1) / (M : ℝ) := by positivity
  calc (2 * (2 * (M : ℝ) + 1) / (M : ℝ)) * ((M : ℝ) * ∫ t in (0 : ℝ)..(1 / 2), (P t) ^ 2)
      ≤ (4 + 2 / (6 * 10 ^ 10 - 1 : ℝ)) * (815 / 3276 + 2 / 50000 + 4800000 / (6 * 10 ^ 10 - 1 : ℝ)) :=
        mul_le_mul hfac_le (by linarith) hhalf_pos (by norm_num)
    _ < 1 := by norm_num

lemma exists_varQuadForm_lt_alternating :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ x : Fin m → Bool,
      varQuadForm m x < varQuadForm m (alternatingDeletionOutput m) :=
  ⟨6 * 10 ^ 10, by norm_num, pat6Bool (6 * 10 ^ 10), varQuadForm_pat6_lt_alternating (10 ^ 10) le_rfl⟩

/-! Part A: Combinatorial bridge for deletionEmbeddingCount -/

def embSet (m n : ℕ) : Finset (Fin m → Fin n) :=
  Finset.univ.filter StrictMono

lemma length_filter_sublists_cons {α : Type*} (p : List α → Bool) (a : α) (t : List α) :
    ((a :: t).sublists.filter p).length =
      (t.sublists.filter p).length + (t.sublists.filter (fun w => p (a :: w))).length := by
  rw [List.sublists_cons]
  have hgen : ∀ L : List (List α),
      ((L.flatMap (fun x => [x, a :: x])).filter p).length =
      (L.filter p).length + (L.filter (fun w => p (a :: w))).length := by
    intro L
    induction L with
    | nil => simp
    | cons w ws ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.filter_cons, ih]
      cases p w <;> cases p (a :: w) <;> simp <;> omega
  exact hgen t.sublists

lemma count_nil_sublists {α : Type*} [DecidableEq α] (l : List α) :
    (l.sublists.filter (fun word => word = [])).length = 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [length_filter_sublists_cons, ih]
    have hemp : t.sublists.filter (fun w => decide (a :: w = [])) = [] := by
      rw [List.filter_eq_nil_iff]; intro w _; simp
    rw [hemp]; rfl

lemma deletionEmbeddingCount_eq_card_embSet {m n : ℕ} (x : Fin m → Bool) (y : Fin n → Bool) :
    deletionEmbeddingCount x y =
      ((embSet m n).filter (fun f => ∀ i, y (f i) = x i)).card := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero =>
      unfold deletionEmbeddingCount embSet
      simp [List.ofFn_zero]
      have hcard : (Finset.univ.filter (fun f : Fin 0 → Fin 0 => StrictMono f ∧ ∀ i, y (f i) = x i)).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨Fin.elim0, ?_⟩
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; ext i; exact Fin.elim0 i
        · rintro rfl; exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      simpa [Finset.filter_filter] using hcard.symm
    | succ m' =>
      unfold deletionEmbeddingCount embSet
      simp only [List.ofFn_zero, List.sublists_nil, List.ofFn_succ]
      have h1 : (([[]] : List (List Bool)).filter (fun word => word = x 0 :: List.ofFn (fun i => x i.succ))).length = 0 := by simp
      rw [h1]
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f _
      exact Fin.elim0 (f 0)
  | succ n' ih =>
    cases m with
    | zero =>
      unfold deletionEmbeddingCount embSet
      simp only [List.ofFn_zero]
      rw [count_nil_sublists]
      symm
      rw [Finset.card_eq_one]
      refine ⟨Fin.elim0, ?_⟩
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; ext i; exact Fin.elim0 i
      · rintro rfl; exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ m' =>
      unfold deletionEmbeddingCount
      conv_lhs => rw [List.ofFn_succ (f := y)]
      rw [length_filter_sublists_cons]
      have hfirst : (((List.ofFn (fun i : Fin n' => y i.succ)).sublists).filter
          (fun word => word = List.ofFn x)).length =
          ((embSet (m' + 1) n').filter (fun f => ∀ i, y (f i).succ = x i)).card :=
        ih x (fun i => y i.succ)
      have hsecond : (((List.ofFn (fun i : Fin n' => y i.succ)).sublists).filter
          (fun w => decide (y 0 :: w = List.ofFn x))).length =
          if y 0 = x 0 then ((embSet m' n').filter (fun f => ∀ i, y (f i).succ = x i.succ)).card else 0 := by
        rw [List.ofFn_succ (f := x)]
        by_cases h0 : y 0 = x 0
        · rw [if_pos h0]
          have hfilt : (List.ofFn (fun i : Fin n' => y i.succ)).sublists.filter
              (fun w => decide (y 0 :: w = x 0 :: List.ofFn (fun i => x i.succ))) =
              (List.ofFn (fun i : Fin n' => y i.succ)).sublists.filter
              (fun word => decide (word = List.ofFn (fun i => x i.succ))) := by
            congr 1; ext w; simp [h0]
          rw [hfilt]
          exact ih (fun i => x i.succ) (fun i => y i.succ)
        · rw [if_neg h0]
          have hemp : (List.ofFn (fun i : Fin n' => y i.succ)).sublists.filter
              (fun w => decide (y 0 :: w = x 0 :: List.ofFn (fun i => x i.succ))) = [] := by
            rw [List.filter_eq_nil_iff]
            intro w _
            simp [h0]
          rw [hemp]; rfl
      rw [hfirst, hsecond]
      -- Now split ((embSet (m'+1) (n'+1)).filter ...) by whether f 0 = 0 or f 0 ≠ 0
      let S := (embSet (m' + 1) (n' + 1)).filter (fun f => ∀ i, y (f i) = x i)
      have hsplit : S.card = (S.filter (fun f => f 0 ≠ 0)).card + (S.filter (fun f => f 0 = 0)).card := by
        have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun f => f 0 = 0)
        change (S.filter (fun f => f 0 = 0)).card + (S.filter (fun f => f 0 ≠ 0)).card = S.card at h
        omega
      rw [hsplit]
      congr 1
      · -- Bijection between embSet (m'+1) n' (matching) and S.filter (f 0 ≠ 0)
        refine Finset.card_bij (fun f _ => fun i => (f i).succ) ?_ ?_ ?_
        · intro f hf
          simp only [Finset.mem_filter, embSet, Finset.mem_univ, true_and, S] at hf ⊢
          exact ⟨⟨fun a b hab => Fin.succ_lt_succ_iff.mpr (hf.1 hab), hf.2⟩, Fin.succ_ne_zero _⟩
        · intro f1 _ f2 _ h
          ext i
          have hi := congr_fun h i
          exact congr_arg Fin.val (Fin.succ_injective _ hi)
        · intro g hg
          simp only [Finset.mem_filter, embSet, Finset.mem_univ, true_and, S] at hg
          have hpos : ∀ i : Fin (m' + 1), g i ≠ 0 := by
            intro i hi
            by_cases hi0 : i = 0
            · exact hg.2 (hi0 ▸ hi)
            · have hlt : (0 : Fin (m' + 1)) < i := Fin.pos_of_ne_zero hi0
              have hglt : g 0 < g i := hg.1.1 hlt
              rw [hi] at hglt
              exact Fin.not_lt_zero _ hglt
          refine ⟨fun i => (g i).pred (hpos i), ?_, ?_⟩
          · simp only [Finset.mem_filter, embSet, Finset.mem_univ, true_and]
            refine ⟨fun a b hab => ?_, fun i => by simpa [Fin.succ_pred] using hg.1.2 i⟩
            rw [← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred]
            exact hg.1.1 hab
          · ext i; simp [Fin.succ_pred]
      · -- Bijection for f 0 = 0
        by_cases h0 : y 0 = x 0
        · rw [if_pos h0]
          refine Finset.card_bij (fun f _ => Fin.cons 0 (fun i => (f i).succ)) ?_ ?_ ?_
          · intro f hf
            simp only [Finset.mem_filter, embSet, Finset.mem_univ, true_and, S] at hf ⊢
            refine ⟨⟨?_, ?_⟩, rfl⟩
            · intro a b
              refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b <;> intro hab
              · exact absurd hab (lt_irrefl _)
              · simp [Fin.succ_pos]
              · exact absurd hab (Fin.not_lt_zero _)
              · simp [Fin.succ_lt_succ_iff]
                exact hf.1 (Fin.succ_lt_succ_iff.mp hab)
            · intro i
              refine Fin.cases ?_ (fun i' => ?_) i
              · simpa using h0
              · simpa using hf.2 i'
          · intro f1 _ f2 _ h
            ext i
            have hi := congr_fun h i.succ
            simp only [Fin.cons_succ] at hi
            exact congr_arg Fin.val (Fin.succ_injective _ hi)
          · intro g hg
            simp only [Finset.mem_filter, embSet, Finset.mem_univ, true_and, S] at hg
            have hpos : ∀ i : Fin m', g i.succ ≠ 0 := by
              intro i hi
              have hlt : g 0 < g i.succ := hg.1.1 (Fin.succ_pos i)
              rw [hg.2, hi] at hlt
              exact lt_irrefl _ hlt
            refine ⟨fun i => (g i.succ).pred (hpos i), ?_, ?_⟩
            · simp only [Finset.mem_filter, embSet, Finset.mem_univ, true_and]
              refine ⟨fun a b hab => ?_, fun i => by simpa [Fin.succ_pred] using hg.1.2 i.succ⟩
              rw [← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred]
              exact hg.1.1 (Fin.succ_lt_succ_iff.mpr hab)
            · ext i
              refine Fin.cases ?_ (fun i' => ?_) i
              · simp [hg.2]
              · simp [Fin.succ_pred]
        · rw [if_neg h0]
          symm
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro g hg hgz
          simp only [Finset.mem_filter, S] at hg
          have hgx := hg.2 0
          rw [hgz] at hgx
          exact h0 hgx

lemma card_embSet (m n : ℕ) : (embSet m n).card = Nat.choose n m := by
  have hpow : ((Finset.univ : Finset (Fin n)).powersetCard m).card = Nat.choose n m := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hpow]
  refine Finset.card_bij (fun f _ => Finset.image f Finset.univ) ?_ ?_ ?_
  · intro f hf
    simp only [embSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]⟩
  · intro f1 hf1 f2 hf2 himg
    simp only [embSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf1 hf2
    have hc1 : (Finset.image f1 Finset.univ).card = m := by
      rw [Finset.card_image_of_injective _ hf1.injective, Finset.card_univ, Fintype.card_fin]
    have h1 : f1 = (Finset.image f1 Finset.univ).orderEmbOfFin hc1 :=
      Finset.orderEmbOfFin_unique hc1 (fun i => Finset.mem_image_of_mem f1 (Finset.mem_univ i)) hf1
    have h2 : f2 = (Finset.image f1 Finset.univ).orderEmbOfFin hc1 :=
      Finset.orderEmbOfFin_unique hc1 (fun i => himg ▸ Finset.mem_image_of_mem f2 (Finset.mem_univ i)) hf2
    exact h1.trans h2.symm
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    refine ⟨s.orderEmbOfFin hs.2, ?_, ?_⟩
    · simp only [embSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (s.orderEmbOfFin hs.2).strictMono
    · ext a
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ Finset.orderEmbOfFin_mem s hs.2 i,
        fun ha => by
          have hmem : a ∈ (s : Set (Fin n)) := ha
          rw [← Finset.range_orderEmbOfFin s hs.2] at hmem
          exact hmem⟩

/-! Part B: A_ind, independence/disjointness, and 2-point covariance -/


def A_ind {m n : ℕ} (x : Fin m → Bool) (f : Fin m → Fin n) (y : Fin n → Bool) : ℝ :=
  if ∀ i, y (f i) = x i then (2 : ℝ) ^ m - 1 else -1

noncomputable def unifAvg (n : ℕ) (F : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ y : Fin n → Bool, F y) / (2 : ℝ) ^ n

lemma sum_A_ind_mul_eq_zero_of_disjoint {m n : ℕ} (x : Fin m → Bool)
    {f : Fin m → Fin n} (hf : f ∈ embSet m n)
    {T : Finset (Fin n)} (hdisj : Disjoint (Finset.image f Finset.univ) T)
    (g : (Fin n → Bool) → ℝ)
    (hg : ∀ y1 y2 : Fin n → Bool, (∀ a ∈ T, y1 a = y2 a) → g y1 = g y2) :
    ∑ y : Fin n → Bool, A_ind x f y * g y = 0 := by
  simp only [embSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf
  let S : Finset (Fin n) := Finset.image f Finset.univ
  let e : (Fin n → Bool) ≃ ({a : Fin n // a ∈ S} → Bool) × ({a : Fin n // a ∉ S} → Bool) :=
    Equiv.piEquivPiSubtypeProd (fun a : Fin n => a ∈ S) (fun _ => Bool)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  -- Define reduced functions on each factor
  have hA_indep : ∀ (y1 : {a : Fin n // a ∈ S} → Bool) (y2 y2' : {a : Fin n // a ∉ S} → Bool),
      A_ind x f (e.symm (y1, y2)) = A_ind x f (e.symm (y1, y2')) := by
    intro y1 y2 y2'
    unfold A_ind
    congr 1; apply propext
    refine forall_congr' fun i => ?_
    have hmem : f i ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ i)
    simp [e, hmem]
  have hg_indep : ∀ (y1 y1' : {a : Fin n // a ∈ S} → Bool) (y2 : {a : Fin n // a ∉ S} → Bool),
      g (e.symm (y1, y2)) = g (e.symm (y1', y2)) := by
    intro y1 y1' y2
    apply hg
    intro a ha
    have hnotmem : a ∉ S := Finset.disjoint_right.mp hdisj ha
    simp [e, hnotmem]
  let y2_0 : {a : Fin n // a ∉ S} → Bool := fun _ => false
  let y1_0 : {a : Fin n // a ∈ S} → Bool := fun _ => false
  have hfactor : ∀ y1 y2, A_ind x f (e.symm (y1, y2)) * g (e.symm (y1, y2)) =
      A_ind x f (e.symm (y1, y2_0)) * g (e.symm (y1_0, y2)) := by
    intro y1 y2
    rw [hA_indep y1 y2 y2_0, hg_indep y1 y1_0 y2]
  simp_rw [hfactor, ← Finset.mul_sum, ← Finset.sum_mul]
  suffices hzero : ∑ y1 : {a : Fin n // a ∈ S} → Bool, A_ind x f (e.symm (y1, y2_0)) = 0 by
    rw [hzero, zero_mul]
  -- Count how many y1 match x on S: exactly 1!
  let y1_match : {a : Fin n // a ∈ S} → Bool := fun a =>
    x (Classical.choose (Finset.mem_image.mp a.2))
  have hcond : ∀ y1 : {a : Fin n // a ∈ S} → Bool,
      (∀ i : Fin m, e.symm (y1, y2_0) (f i) = x i) ↔ y1 = y1_match := by
    intro y1
    constructor
    · intro h
      ext ⟨a, ha⟩
      have hspec := Classical.choose_spec (Finset.mem_image.mp ha)
      have hfa : f (Classical.choose (Finset.mem_image.mp ha)) = a := hspec.2
      have h1 := h (Classical.choose (Finset.mem_image.mp ha))
      simp only [e, Equiv.piEquivPiSubtypeProd_symm_apply, hfa, ha, ↓reduceDIte] at h1
      exact h1
    · rintro rfl i
      have hmem : f i ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ i)
      simp only [e, Equiv.piEquivPiSubtypeProd_symm_apply, hmem, ↓reduceDIte, y1_match]
      have hspec := Classical.choose_spec (Finset.mem_image.mp hmem)
      have heq : Classical.choose (Finset.mem_image.mp hmem) = i := hf.injective hspec.2
      rw [heq]
  have hsum : ∑ y1 : {a : Fin n // a ∈ S} → Bool, A_ind x f (e.symm (y1, y2_0)) =
      ∑ y1 : {a : Fin n // a ∈ S} → Bool, (if y1 = y1_match then (2 : ℝ) ^ m - 1 else -1) := by
    refine Finset.sum_congr rfl fun y1 _ => ?_
    unfold A_ind
    by_cases h : y1 = y1_match
    · rw [if_pos ((hcond y1).mpr h), if_pos h]
    · rw [if_neg (mt (hcond y1).mp h), if_neg h]
  rw [hsum]
  have hcardS : Fintype.card {a : Fin n // a ∈ S} = m := by
    rw [Fintype.card_coe, Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
  have hcardFun : Fintype.card ({a : Fin n // a ∈ S} → Bool) = 2 ^ m := by
    rw [Fintype.card_fun, Fintype.card_bool, hcardS]
  have hrewrite : ∀ y1 : {a : Fin n // a ∈ S} → Bool,
      (if y1 = y1_match then (2 : ℝ) ^ m - 1 else -1) =
      (if y1 = y1_match then (2 : ℝ) ^ m else 0) + (-1 : ℝ) := by
    intro y1; split_ifs <;> ring
  simp_rw [hrewrite]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, hcardFun, nsmul_eq_mul]
  push_cast
  ring

lemma card_matching_pair {m n : ℕ} (x : Fin m → Bool)
    {f g : Fin m → Fin n} (hf : f ∈ embSet m n) (hg : g ∈ embSet m n)
    {k : Fin n} {i j : Fin m}
    (hinter : Finset.image f Finset.univ ∩ Finset.image g Finset.univ = {k})
    (hfi : f i = k) (hgj : g j = k) :
    unifAvg n (fun y => A_ind x f y * A_ind x g y) = bitSign (x i) * bitSign (x j) := by
  simp only [embSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf hg
  have havg_f : unifAvg n (fun y => if ∀ a, y (f a) = x a then (1 : ℝ) else 0) = 1 / (2 : ℝ) ^ m := by
    have h0 := sum_A_ind_mul_eq_zero_of_disjoint x (f := f) (by simp [embSet, hf])
      (T := ∅) (Finset.disjoint_empty_right _) (fun _ => 1) (fun _ _ _ => rfl)
    simp only [mul_one, A_ind] at h0
    have hrew : ∀ y : Fin n → Bool,
        (if ∀ a, y (f a) = x a then (2 : ℝ) ^ m - 1 else -1) =
        (2 : ℝ) ^ m * (if ∀ a, y (f a) = x a then (1 : ℝ) else 0) - 1 := by
      intro y; split_ifs <;> ring
    simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one] at h0
    unfold unifAvg
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
    push_cast at h0
    have hsum : ∑ y : Fin n → Bool, (if ∀ a, y (f a) = x a then (1 : ℝ) else 0) = (2 : ℝ) ^ n / (2 : ℝ) ^ m := by
      field_simp [h2m]; linarith
    rw [hsum]; field_simp [h2n, h2m]
  have havg_g : unifAvg n (fun y => if ∀ a, y (g a) = x a then (1 : ℝ) else 0) = 1 / (2 : ℝ) ^ m := by
    have h0 := sum_A_ind_mul_eq_zero_of_disjoint x (f := g) (by simp [embSet, hg])
      (T := ∅) (Finset.disjoint_empty_right _) (fun _ => 1) (fun _ _ _ => rfl)
    simp only [mul_one, A_ind] at h0
    have hrew : ∀ y : Fin n → Bool,
        (if ∀ a, y (g a) = x a then (2 : ℝ) ^ m - 1 else -1) =
        (2 : ℝ) ^ m * (if ∀ a, y (g a) = x a then (1 : ℝ) else 0) - 1 := by
      intro y; split_ifs <;> ring
    simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one] at h0
    unfold unifAvg
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
    push_cast at h0
    have hsum : ∑ y : Fin n → Bool, (if ∀ a, y (g a) = x a then (1 : ℝ) else 0) = (2 : ℝ) ^ n / (2 : ℝ) ^ m := by
      field_simp [h2m]; linarith
    rw [hsum]; field_simp [h2n, h2m]
  have hexpand : ∀ y : Fin n → Bool,
      A_ind x f y * A_ind x g y =
      (2 : ℝ) ^ (2 * m) * (if (∀ a, y (f a) = x a) ∧ (∀ b, y (g b) = x b) then (1 : ℝ) else 0) -
      (2 : ℝ) ^ m * (if ∀ a, y (f a) = x a then (1 : ℝ) else 0) -
      (2 : ℝ) ^ m * (if ∀ b, y (g b) = x b then (1 : ℝ) else 0) + 1 := by
    intro y
    unfold A_ind
    split_ifs <;> try tauto
    · rw [show 2 * m = m + m by omega, pow_add]; ring
    · ring
    · ring
    · ring
  have havg_fg : unifAvg n (fun y => if (∀ a, y (f a) = x a) ∧ (∀ b, y (g b) = x b) then (1 : ℝ) else 0) =
      if x i = x j then 1 / (2 : ℝ) ^ (2 * m - 1) else 0 := by
    by_cases hxeq : x i = x j
    · rw [if_pos hxeq]
      let U : Finset (Fin n) := Finset.image f Finset.univ ∪ Finset.image g Finset.univ
      have hcardU : U.card = 2 * m - 1 := by
        have h1 := Finset.card_union_add_card_inter (Finset.image f Finset.univ) (Finset.image g Finset.univ)
        rw [hinter, Finset.card_singleton, Finset.card_image_of_injective _ hf.injective,
          Finset.card_image_of_injective _ hg.injective, Finset.card_univ, Fintype.card_fin] at h1
        change U.card + 1 = m + m at h1
        omega
      let e : (Fin n → Bool) ≃ ({a : Fin n // a ∈ U} → Bool) × ({a : Fin n // a ∉ U} → Bool) :=
        Equiv.piEquivPiSubtypeProd (fun a : Fin n => a ∈ U) (fun _ => Bool)
      -- Unique matching function on U
      let y1_match : {a : Fin n // a ∈ U} → Bool := fun ⟨a, ha⟩ =>
        if hfmem : a ∈ Finset.image f Finset.univ then
          x (Classical.choose (Finset.mem_image.mp hfmem))
        else
          x (Classical.choose (Finset.mem_image.mp ((Finset.mem_union.mp ha).resolve_left hfmem)))
      have hcond : ∀ y1 y2, ((∀ a, e.symm (y1, y2) (f a) = x a) ∧ (∀ b, e.symm (y1, y2) (g b) = x b)) ↔
          y1 = y1_match := by
        intro y1 y2
        constructor
        · rintro ⟨h1, h2⟩
          ext ⟨a, ha⟩
          simp only [y1_match]
          split_ifs with hfmem
          · have hspec := Classical.choose_spec (Finset.mem_image.mp hfmem)
            have hfa := h1 (Classical.choose (Finset.mem_image.mp hfmem))
            simp only [e, Equiv.piEquivPiSubtypeProd_symm_apply, hspec.2, ha, ↓reduceDIte] at hfa
            exact hfa
          · have hgmem := (Finset.mem_union.mp ha).resolve_left hfmem
            have hspec := Classical.choose_spec (Finset.mem_image.mp hgmem)
            have hgb := h2 (Classical.choose (Finset.mem_image.mp hgmem))
            simp only [e, Equiv.piEquivPiSubtypeProd_symm_apply, hspec.2, ha, ↓reduceDIte] at hgb
            exact hgb
        · rintro rfl
          constructor
          · intro a
            have hfmem : f a ∈ Finset.image f Finset.univ := Finset.mem_image_of_mem f (Finset.mem_univ a)
            have hUmem : f a ∈ U := Finset.mem_union_left _ hfmem
            simp only [e, Equiv.piEquivPiSubtypeProd_symm_apply, hUmem, ↓reduceDIte, y1_match, hfmem]
            have hspec := Classical.choose_spec (Finset.mem_image.mp hfmem)
            rw [hf.injective hspec.2]
          · intro b
            have hgmem : g b ∈ Finset.image g Finset.univ := Finset.mem_image_of_mem g (Finset.mem_univ b)
            have hUmem : g b ∈ U := Finset.mem_union_right _ hgmem
            simp only [e, Equiv.piEquivPiSubtypeProd_symm_apply, hUmem, ↓reduceDIte, y1_match]
            split_ifs with hfmem
            · have hinter_mem : g b ∈ Finset.image f Finset.univ ∩ Finset.image g Finset.univ :=
                Finset.mem_inter.mpr ⟨hfmem, hgmem⟩
              rw [hinter, Finset.mem_singleton] at hinter_mem
              have hbj : b = j := hg.injective (hinter_mem.trans hgj.symm)
              have hspec := Classical.choose_spec (Finset.mem_image.mp hfmem)
              have hai : Classical.choose (Finset.mem_image.mp hfmem) = i :=
                hf.injective ((hspec.2.trans hinter_mem).trans hfi.symm)
              rw [hai, hbj, hxeq]
            · have hspec := Classical.choose_spec (Finset.mem_image.mp hgmem)
              rw [hg.injective hspec.2]
      unfold unifAvg
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have hsum : ∑ y1 : {a : Fin n // a ∈ U} → Bool, ∑ y2 : {a : Fin n // a ∉ U} → Bool,
            (if (∀ a, e.symm (y1, y2) (f a) = x a) ∧ (∀ b, e.symm (y1, y2) (g b) = x b) then (1 : ℝ) else 0) =
          (Fintype.card ({a : Fin n // a ∉ U} → Bool) : ℝ) := by
        have hrew : ∀ y1 y2,
            (if (∀ a, e.symm (y1, y2) (f a) = x a) ∧ (∀ b, e.symm (y1, y2) (g b) = x b) then (1 : ℝ) else 0) =
            (if y1 = y1_match then (1 : ℝ) else 0) := by
          intro y1 y2
          by_cases h : y1 = y1_match
          · rw [if_pos ((hcond y1 y2).mpr h), if_pos h]
          · rw [if_neg (mt (hcond y1 y2).mp h), if_neg h]
        simp_rw [hrew, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_ite, mul_one, mul_zero]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum]
      have hcard_compl : Fintype.card {a : Fin n // a ∉ U} = n - (2 * m - 1) := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hcardU]
      have hle : 2 * m - 1 ≤ n := by
        rw [← hcardU]
        exact (Finset.card_le_univ U).trans (by rw [Fintype.card_fin])
      rw [Fintype.card_fun, Fintype.card_bool, hcard_compl]
      push_cast
      have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - (2 * m - 1)) * (2 : ℝ) ^ (2 * m - 1) := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hpow]
      have h1 : (2 : ℝ) ^ (n - (2 * m - 1)) ≠ 0 := by positivity
      have h2 : (2 : ℝ) ^ (2 * m - 1) ≠ 0 := by positivity
      field_simp [h1, h2]
    · rw [if_neg hxeq]
      unfold unifAvg
      have h0 : ∀ y : Fin n → Bool,
          (if (∀ a, y (f a) = x a) ∧ (∀ b, y (g b) = x b) then (1 : ℝ) else 0) = 0 := by
        intro y
        rw [if_neg]
        rintro ⟨h1, h2⟩
        apply hxeq
        have hi := h1 i
        have hj := h2 j
        rw [hfi] at hi
        rw [hgj] at hj
        exact hi.symm.trans hj
      simp [h0]
  unfold unifAvg at havg_f havg_g havg_fg ⊢
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
  have h1 : ∑ y : Fin n → Bool, (if (∀ a, y (f a) = x a) ∧ (∀ b, y (g b) = x b) then (1 : ℝ) else 0) =
      (2 : ℝ) ^ n * (if x i = x j then 1 / (2 : ℝ) ^ (2 * m - 1) else 0) := by
    rw [← havg_fg]; field_simp [h2n]
  have h2 : ∑ y : Fin n → Bool, (if ∀ a, y (f a) = x a then (1 : ℝ) else 0) = (2 : ℝ) ^ n * (1 / (2 : ℝ) ^ m) := by
    rw [← havg_f]; field_simp [h2n]
  have h3 : ∑ y : Fin n → Bool, (if ∀ b, y (g b) = x b then (1 : ℝ) else 0) = (2 : ℝ) ^ n * (1 / (2 : ℝ) ^ m) := by
    rw [← havg_g]; field_simp [h2n]
  rw [h1, h2, h3]
  have hm1 : 1 ≤ m := by
    have : 0 < m := Fin.pos i
    omega
  have hpow2m : (2 : ℝ) ^ (2 * m) = 2 * (2 : ℝ) ^ (2 * m - 1) := by
    conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega]
    rw [pow_succ]; ring
  have h2m1 : (2 : ℝ) ^ (2 * m - 1) ≠ 0 := by positivity
  push_cast
  cases hxi : x i <;> cases hxj : x j <;> simp only [bitSign, Bool.false_eq_true, ↓reduceIte, hpow2m]
  · field_simp [h2n, h2m, h2m1]; ring
  · norm_num; field_simp [h2n, h2m]; ring
  · norm_num; field_simp [h2n, h2m]; ring
  · field_simp [h2n, h2m, h2m1]; ring

/-! Part C: Pair counting, tuple union bounds, 2nd & 4th moments, and entropy asymptotics -/


lemma orderEmbOfFin_apply_lt_card {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k) (i : Fin k) :
    (S.filter (fun a => a < S.orderEmbOfFin hS i)).card = i.val := by
  have heq : S.filter (fun a => a < S.orderEmbOfFin hS i) =
      Finset.image (S.orderEmbOfFin hS) (Finset.univ.filter (fun r : Fin k => r < i)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ha, hlt⟩
      have hmem : a ∈ (S : Set (Fin n)) := ha
      rw [← Finset.range_orderEmbOfFin S hS] at hmem
      rcases hmem with ⟨r, rfl⟩
      exact ⟨r, (S.orderEmbOfFin hS).lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem S hS r, (S.orderEmbOfFin hS).lt_iff_lt.mpr hr⟩
  rw [heq, Finset.card_image_of_injective _ (S.orderEmbOfFin hS).injective]
  have hfin : (Finset.univ.filter (fun r : Fin k => r < i)).card = i.val := by
    have : Finset.univ.filter (fun r : Fin k => r < i) = Finset.Iio i := by ext r; simp
    rw [this, Fin.card_Iio]
  exact hfin

lemma card_pairs_inter_one {m n : ℕ} (hm : 1 ≤ m) (i j : Fin m) :
    ((embSet m n ×ˢ embSet m n).filter (fun p =>
        (Finset.image p.1 Finset.univ ∩ Finset.image p.2 Finset.univ).card = 1 ∧ p.1 i = p.2 j)).card =
      Nat.choose n (2 * m - 1) * Nat.choose (i.val + j.val) i.val *
        Nat.choose (2 * m - 2 - i.val - j.val) (m - 1 - i.val) := by
  let T := (((Finset.univ : Finset (Fin n)).powersetCard (2 * m - 1)) ×ˢ
      ((Finset.univ : Finset (Fin (i.val + j.val))).powersetCard i.val)) ×ˢ
      ((Finset.univ : Finset (Fin (2 * m - 2 - i.val - j.val))).powersetCard (m - 1 - i.val))
  have hT : T.card = Nat.choose n (2 * m - 1) * Nat.choose (i.val + j.val) i.val *
      Nat.choose (2 * m - 2 - i.val - j.val) (m - 1 - i.val) := by
    simp only [T, Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hT]
  -- Bijection from T to the filtered pairs! (Going T -> pairs is even cleaner because U, A, B are explicit!)
  symm
  have hmid_lt : i.val + j.val < 2 * m - 1 := by omega
  have hlo_lt : ∀ r : Fin (i.val + j.val), r.val < 2 * m - 1 := fun r => by omega
  have hhi_lt : ∀ r : Fin (2 * m - 2 - i.val - j.val), i.val + j.val + 1 + r.val < 2 * m - 1 := fun r => by omega
  let mkSf : (q : (Finset (Fin n) × Finset (Fin (i.val + j.val))) × Finset (Fin (2 * m - 2 - i.val - j.val))) →
      q ∈ T → Finset (Fin n) := fun q hq =>
    have hU : q.1.1.card = 2 * m - 1 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp hq).1).1).2
    let u := q.1.1.orderEmbOfFin hU
    (q.1.2.image (fun r => u ⟨r.val, hlo_lt r⟩)) ∪ {u ⟨i.val + j.val, hmid_lt⟩} ∪
      (q.2.image (fun r => u ⟨i.val + j.val + 1 + r.val, hhi_lt r⟩))
  let mkSg : (q : (Finset (Fin n) × Finset (Fin (i.val + j.val))) × Finset (Fin (2 * m - 2 - i.val - j.val))) →
      q ∈ T → Finset (Fin n) := fun q hq =>
    have hU : q.1.1.card = 2 * m - 1 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp hq).1).1).2
    let u := q.1.1.orderEmbOfFin hU
    ((Finset.univ \ q.1.2).image (fun r => u ⟨r.val, hlo_lt r⟩)) ∪ {u ⟨i.val + j.val, hmid_lt⟩} ∪
      ((Finset.univ \ q.2).image (fun r => u ⟨i.val + j.val + 1 + r.val, hhi_lt r⟩))
  have hcard_mkSf : ∀ q hq, (mkSf q hq).card = m := by
    intro q hq
    have hU : q.1.1.card = 2 * m - 1 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp hq).1).1).2
    have hA : q.1.2.card = i.val := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp hq).1).2).2
    have hB : q.2.card = m - 1 - i.val := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hq).2).2
    let u := q.1.1.orderEmbOfFin hU
    have hinj1 : Function.Injective (fun r : Fin (i.val + j.val) => u ⟨r.val, hlo_lt r⟩) := by
      intro a b h; have := u.injective h; ext; simpa using congr_arg Fin.val this
    have hinj2 : Function.Injective (fun r : Fin (2 * m - 2 - i.val - j.val) => u ⟨i.val + j.val + 1 + r.val, hhi_lt r⟩) := by
      intro a b h; have := u.injective h; ext; have := congr_arg Fin.val this; dsimp at this; omega
    have hd1 : Disjoint (q.1.2.image (fun r => u ⟨r.val, hlo_lt r⟩)) {u ⟨i.val + j.val, hmid_lt⟩} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_image]
      rintro ⟨r, _, h⟩; have := congr_arg Fin.val (u.injective h); dsimp at this; omega
    have hd2 : Disjoint ((q.1.2.image (fun r => u ⟨r.val, hlo_lt r⟩)) ∪ {u ⟨i.val + j.val, hmid_lt⟩})
        (q.2.image (fun r => u ⟨i.val + j.val + 1 + r.val, hhi_lt r⟩)) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      rw [Finset.mem_image] at hb; rcases hb with ⟨r2, _, rfl⟩
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at ha
      rcases ha with ⟨r1, _, h⟩ | h
      · have := congr_arg Fin.val (u.injective h); dsimp at this; omega
      · have := congr_arg Fin.val (u.injective h); dsimp at this; omega
    simp only [mkSf]
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_image_of_injective _ hinj1, Finset.card_singleton,
      Finset.card_image_of_injective _ hinj2, hA, hB]
    omega
  have hcard_mkSg : ∀ q hq, (mkSg q hq).card = m := by
    intro q hq
    have hU : q.1.1.card = 2 * m - 1 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp hq).1).1).2
    have hA : q.1.2.card = i.val := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp hq).1).2).2
    have hB : q.2.card = m - 1 - i.val := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hq).2).2
    let u := q.1.1.orderEmbOfFin hU
    have hinj1 : Function.Injective (fun r : Fin (i.val + j.val) => u ⟨r.val, hlo_lt r⟩) := by
      intro a b h; have := u.injective h; ext; simpa using congr_arg Fin.val this
    have hinj2 : Function.Injective (fun r : Fin (2 * m - 2 - i.val - j.val) => u ⟨i.val + j.val + 1 + r.val, hhi_lt r⟩) := by
      intro a b h; have := u.injective h; ext; have := congr_arg Fin.val this; dsimp at this; omega
    have hd1 : Disjoint ((Finset.univ \ q.1.2).image (fun r => u ⟨r.val, hlo_lt r⟩)) {u ⟨i.val + j.val, hmid_lt⟩} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_image]
      rintro ⟨r, _, h⟩; have := congr_arg Fin.val (u.injective h); dsimp at this; omega
    have hd2 : Disjoint (((Finset.univ \ q.1.2).image (fun r => u ⟨r.val, hlo_lt r⟩)) ∪ {u ⟨i.val + j.val, hmid_lt⟩})
        ((Finset.univ \ q.2).image (fun r => u ⟨i.val + j.val + 1 + r.val, hhi_lt r⟩)) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      rw [Finset.mem_image] at hb; rcases hb with ⟨r2, _, rfl⟩
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at ha
      rcases ha with ⟨r1, _, h⟩ | h
      · have := congr_arg Fin.val (u.injective h); dsimp at this; omega
      · have := congr_arg Fin.val (u.injective h); dsimp at this; omega
    have hcA : (Finset.univ \ q.1.2).card = j.val := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hA]; omega
    have hcB : (Finset.univ \ q.2).card = m - 1 - j.val := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hB]; omega
    simp only [mkSg]
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_image_of_injective _ hinj1, Finset.card_singleton,
      Finset.card_image_of_injective _ hinj2, hcA, hcB]
    omega
  have hinter_mk : ∀ q hq, mkSf q hq ∩ mkSg q hq =
      {q.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp hq).1).1).2 ⟨i.val + j.val, hmid_lt⟩} := by
    intro q hq
    have hU : q.1.1.card = 2 * m - 1 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp hq).1).1).2
    let u := q.1.1.orderEmbOfFin hU
    ext a
    simp only [mkSf, mkSg, Finset.mem_inter, Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
      Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨(⟨r1, hr1, rfl⟩ | rfl) | ⟨r2, hr2, rfl⟩, (⟨r3, hr3, h3⟩ | h3) | ⟨r4, hr4, h4⟩⟩
      · have := congr_arg Fin.val (u.injective h3); dsimp at this
        have heq : r1 = r3 := Fin.ext this.symm; exact absurd (heq ▸ hr1) hr3
      · have := congr_arg Fin.val (u.injective h3); dsimp at this; omega
      · have := congr_arg Fin.val (u.injective h4); dsimp at this; omega
      · rfl
      · rfl
      · rfl
      · have := congr_arg Fin.val (u.injective h3); dsimp at this; omega
      · have := congr_arg Fin.val (u.injective h3); dsimp at this; omega
      · have := congr_arg Fin.val (u.injective h4); dsimp at this
        have heq : r2 = r4 := Fin.ext (by omega); exact absurd (heq ▸ hr2) hr4
    · rintro rfl
      exact ⟨Or.inl (Or.inr rfl), Or.inl (Or.inr rfl)⟩
  have hunion_mk : ∀ q hq, mkSf q hq ∪ mkSg q hq = q.1.1 := by
    intro q hq
    have hU : q.1.1.card = 2 * m - 1 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp hq).1).1).2
    let u := q.1.1.orderEmbOfFin hU
    ext a
    simp only [mkSf, mkSg, Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
      Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro (((⟨r, _, rfl⟩ | rfl) | ⟨r, _, rfl⟩) | ((⟨r, _, rfl⟩ | rfl) | ⟨r, _, rfl⟩)) <;>
        exact Finset.orderEmbOfFin_mem q.1.1 hU _
    · intro ha
      have hmem : a ∈ (q.1.1 : Set (Fin n)) := ha
      rw [← Finset.range_orderEmbOfFin q.1.1 hU] at hmem
      rcases hmem with ⟨idx, rfl⟩
      by_cases h1 : idx.val < i.val + j.val
      · let r : Fin (i.val + j.val) := ⟨idx.val, h1⟩
        by_cases hr : r ∈ q.1.2
        · exact Or.inl (Or.inl (Or.inl ⟨r, hr, by congr 1⟩))
        · exact Or.inr (Or.inl (Or.inl ⟨r, hr, by congr 1⟩))
      · by_cases h2 : idx.val = i.val + j.val
        · exact Or.inl (Or.inl (Or.inr (by congr 1; exact Fin.ext h2)))
        · let r : Fin (2 * m - 2 - i.val - j.val) := ⟨idx.val - (i.val + j.val + 1), by omega⟩
          have hidx : i.val + j.val + 1 + r.val = idx.val := by simp [r]; omega
          by_cases hr : r ∈ q.2
          · exact Or.inl (Or.inr ⟨r, hr, by congr 1; exact Fin.ext hidx⟩)
          · exact Or.inr (Or.inr ⟨r, hr, by congr 1; exact Fin.ext hidx⟩)
  refine Finset.card_bij (fun q hq => ((mkSf q hq).orderEmbOfFin (hcard_mkSf q hq), (mkSg q hq).orderEmbOfFin (hcard_mkSg q hq))) ?_ ?_ ?_
  · intro q hq
    have hU : q.1.1.card = 2 * m - 1 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp hq).1).1).2
    have hA : q.1.2.card = i.val := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp hq).1).2).2
    let u := q.1.1.orderEmbOfFin hU
    have himgF : Finset.image ((mkSf q hq).orderEmbOfFin (hcard_mkSf q hq)) Finset.univ = mkSf q hq := by
      ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨r, hr⟩ => hr ▸ Finset.orderEmbOfFin_mem _ _ r,
        fun ha => by have h : a ∈ ((mkSf q hq) : Set (Fin n)) := ha; rw [← Finset.range_orderEmbOfFin _ (hcard_mkSf q hq)] at h; exact h⟩
    have himgG : Finset.image ((mkSg q hq).orderEmbOfFin (hcard_mkSg q hq)) Finset.univ = mkSg q hq := by
      ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨r, hr⟩ => hr ▸ Finset.orderEmbOfFin_mem _ _ r,
        fun ha => by have h : a ∈ ((mkSg q hq) : Set (Fin n)) := ha; rw [← Finset.range_orderEmbOfFin _ (hcard_mkSg q hq)] at h; exact h⟩
    simp only [Finset.mem_filter, Finset.mem_product, embSet, Finset.mem_univ, true_and, himgF, himgG]
    refine ⟨⟨((mkSf q hq).orderEmbOfFin (hcard_mkSf q hq)).strictMono,
             ((mkSg q hq).orderEmbOfFin (hcard_mkSg q hq)).strictMono⟩,
            by rw [hinter_mk q hq, Finset.card_singleton], ?_⟩
    -- Prove f i = u (i + j) = g j by counting elements strictly below u (i + j) in mkSf and mkSg!
    have hmid_f : u ⟨i.val + j.val, hmid_lt⟩ ∈ mkSf q hq := by simp [mkSf, u]
    have hmid_g : u ⟨i.val + j.val, hmid_lt⟩ ∈ mkSg q hq := by simp [mkSg, u]
    have hfi : (mkSf q hq).orderEmbOfFin (hcard_mkSf q hq) i = u ⟨i.val + j.val, hmid_lt⟩ := by
      have hmem : u ⟨i.val + j.val, hmid_lt⟩ ∈ ((mkSf q hq) : Set (Fin n)) := hmid_f
      rw [← Finset.range_orderEmbOfFin _ (hcard_mkSf q hq)] at hmem
      rcases hmem with ⟨i', hi'⟩
      have hlt_eq : (mkSf q hq).filter (fun a => a < u ⟨i.val + j.val, hmid_lt⟩) =
          q.1.2.image (fun r => u ⟨r.val, hlo_lt r⟩) := by
        ext a; simp only [mkSf, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨(⟨r, hr, rfl⟩ | rfl) | ⟨r, hr, rfl⟩, hlt⟩
          · exact ⟨r, hr, rfl⟩
          · exact absurd hlt (lt_irrefl _)
          · have := u.lt_iff_lt.mp hlt; simp [Fin.lt_def] at this; omega
        · rintro ⟨r, hr, rfl⟩
          exact ⟨Or.inl (Or.inl ⟨r, hr, rfl⟩), u.lt_iff_lt.mpr (by simpa [Fin.lt_def] using r.isLt)⟩
      have hinj1 : Function.Injective (fun r : Fin (i.val + j.val) => u ⟨r.val, hlo_lt r⟩) := by
        intro a b h; have := u.injective h; ext; simpa using congr_arg Fin.val this
      have hcard_lt : ((mkSf q hq).filter (fun a => a < (mkSf q hq).orderEmbOfFin (hcard_mkSf q hq) i')).card = i.val := by
        rw [hi', hlt_eq, Finset.card_image_of_injective _ hinj1, hA]
      rw [orderEmbOfFin_apply_lt_card] at hcard_lt
      have hi_eq : i' = i := Fin.ext hcard_lt
      exact hi_eq ▸ hi'
    have hgj : (mkSg q hq).orderEmbOfFin (hcard_mkSg q hq) j = u ⟨i.val + j.val, hmid_lt⟩ := by
      have hmem : u ⟨i.val + j.val, hmid_lt⟩ ∈ ((mkSg q hq) : Set (Fin n)) := hmid_g
      rw [← Finset.range_orderEmbOfFin _ (hcard_mkSg q hq)] at hmem
      rcases hmem with ⟨j', hj'⟩
      have hlt_eq : (mkSg q hq).filter (fun a => a < u ⟨i.val + j.val, hmid_lt⟩) =
          (Finset.univ \ q.1.2).image (fun r => u ⟨r.val, hlo_lt r⟩) := by
        ext a; simp only [mkSg, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨(⟨r, hr, rfl⟩ | rfl) | ⟨r, hr, rfl⟩, hlt⟩
          · exact ⟨r, hr, rfl⟩
          · exact absurd hlt (lt_irrefl _)
          · have := u.lt_iff_lt.mp hlt; simp [Fin.lt_def] at this; omega
        · rintro ⟨r, hr, rfl⟩
          exact ⟨Or.inl (Or.inl ⟨r, hr, rfl⟩), u.lt_iff_lt.mpr (by simpa [Fin.lt_def] using r.isLt)⟩
      have hinj1 : Function.Injective (fun r : Fin (i.val + j.val) => u ⟨r.val, hlo_lt r⟩) := by
        intro a b h; have := u.injective h; ext; simpa using congr_arg Fin.val this
      have hcA : (Finset.univ \ q.1.2).card = j.val := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hA]; omega
      have hcard_lt : ((mkSg q hq).filter (fun a => a < (mkSg q hq).orderEmbOfFin (hcard_mkSg q hq) j')).card = j.val := by
        rw [hj', hlt_eq, Finset.card_image_of_injective _ hinj1, hcA]
      rw [orderEmbOfFin_apply_lt_card] at hcard_lt
      have hj_eq : j' = j := Fin.ext hcard_lt
      exact hj_eq ▸ hj'
    rw [hfi, hgj]
  · -- Injectivity
    intro q1 hq1 q2 hq2 heq
    have hf_eq : mkSf q1 hq1 = mkSf q2 hq2 := by
      have h1 : (mkSf q1 hq1).orderEmbOfFin (hcard_mkSf q1 hq1) = (mkSf q2 hq2).orderEmbOfFin (hcard_mkSf q2 hq2) :=
        RelEmbedding.ext (congr_fun (congr_arg Prod.fst heq))
      ext a
      have ha1 : a ∈ mkSf q1 hq1 ↔ a ∈ Set.range ((mkSf q1 hq1).orderEmbOfFin (hcard_mkSf q1 hq1)) := by
        rw [Finset.range_orderEmbOfFin]; rfl
      have ha2 : a ∈ mkSf q2 hq2 ↔ a ∈ Set.range ((mkSf q2 hq2).orderEmbOfFin (hcard_mkSf q2 hq2)) := by
        rw [Finset.range_orderEmbOfFin]; rfl
      rw [ha1, ha2, h1]
    have hg_eq : mkSg q1 hq1 = mkSg q2 hq2 := by
      have h2 : (mkSg q1 hq1).orderEmbOfFin (hcard_mkSg q1 hq1) = (mkSg q2 hq2).orderEmbOfFin (hcard_mkSg q2 hq2) :=
        RelEmbedding.ext (congr_fun (congr_arg Prod.snd heq))
      ext a
      have ha1 : a ∈ mkSg q1 hq1 ↔ a ∈ Set.range ((mkSg q1 hq1).orderEmbOfFin (hcard_mkSg q1 hq1)) := by
        rw [Finset.range_orderEmbOfFin]; rfl
      have ha2 : a ∈ mkSg q2 hq2 ↔ a ∈ Set.range ((mkSg q2 hq2).orderEmbOfFin (hcard_mkSg q2 hq2)) := by
        rw [Finset.range_orderEmbOfFin]; rfl
      rw [ha1, ha2, h2]
    have hU_eq : q1.1.1 = q2.1.1 := by rw [← hunion_mk q1 hq1, ← hunion_mk q2 hq2, hf_eq, hg_eq]
    have hU1 : q1.1.1.card = 2 * m - 1 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp hq1).1).1).2
    have hU2 : q2.1.1.card = 2 * m - 1 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp hq2).1).1).2
    have hu_eq : q1.1.1.orderEmbOfFin hU1 = q2.1.1.orderEmbOfFin hU2 := by
      rcases q1 with ⟨⟨u1, a1⟩, b1⟩; rcases q2 with ⟨⟨u2, a2⟩, b2⟩
      dsimp at hU_eq hU1 hU2 ⊢; subst hU_eq; rfl
    have hA_eq : q1.1.2 = q2.1.2 := by
      ext r
      have hr1 : q1.1.1.orderEmbOfFin hU1 ⟨r.val, hlo_lt r⟩ ∈ mkSf q1 hq1 ↔ r ∈ q1.1.2 := by
        simp only [mkSf, Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ((⟨r', hr', h⟩ | h) | ⟨r', _, h⟩)
          · have hval := congr_arg Fin.val ((q1.1.1.orderEmbOfFin hU1).injective h); exact (Fin.ext hval : r' = r) ▸ hr'
          · have := congr_arg Fin.val ((q1.1.1.orderEmbOfFin hU1).injective h); dsimp at this; omega
          · have := congr_arg Fin.val ((q1.1.1.orderEmbOfFin hU1).injective h); dsimp at this; omega
        · intro hr; exact Or.inl (Or.inl ⟨r, hr, rfl⟩)
      have hr2 : q2.1.1.orderEmbOfFin hU2 ⟨r.val, hlo_lt r⟩ ∈ mkSf q2 hq2 ↔ r ∈ q2.1.2 := by
        simp only [mkSf, Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ((⟨r', hr', h⟩ | h) | ⟨r', _, h⟩)
          · have hval := congr_arg Fin.val ((q2.1.1.orderEmbOfFin hU2).injective h); exact (Fin.ext hval : r' = r) ▸ hr'
          · have := congr_arg Fin.val ((q2.1.1.orderEmbOfFin hU2).injective h); dsimp at this; omega
          · have := congr_arg Fin.val ((q2.1.1.orderEmbOfFin hU2).injective h); dsimp at this; omega
        · intro hr; exact Or.inl (Or.inl ⟨r, hr, rfl⟩)
      rw [← hr1, ← hr2, hu_eq, hf_eq]
    have hB_eq : q1.2 = q2.2 := by
      ext r
      have hr1 : q1.1.1.orderEmbOfFin hU1 ⟨i.val + j.val + 1 + r.val, hhi_lt r⟩ ∈ mkSf q1 hq1 ↔ r ∈ q1.2 := by
        simp only [mkSf, Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ((⟨r', _, h⟩ | h) | ⟨r', hr', h⟩)
          · have := congr_arg Fin.val ((q1.1.1.orderEmbOfFin hU1).injective h); dsimp at this; omega
          · have := congr_arg Fin.val ((q1.1.1.orderEmbOfFin hU1).injective h); dsimp at this; omega
          · have hval := congr_arg Fin.val ((q1.1.1.orderEmbOfFin hU1).injective h); dsimp at hval
            exact (Fin.ext (by omega) : r' = r) ▸ hr'
        · intro hr; exact Or.inr ⟨r, hr, rfl⟩
      have hr2 : q2.1.1.orderEmbOfFin hU2 ⟨i.val + j.val + 1 + r.val, hhi_lt r⟩ ∈ mkSf q2 hq2 ↔ r ∈ q2.2 := by
        simp only [mkSf, Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ((⟨r', _, h⟩ | h) | ⟨r', hr', h⟩)
          · have := congr_arg Fin.val ((q2.1.1.orderEmbOfFin hU2).injective h); dsimp at this; omega
          · have := congr_arg Fin.val ((q2.1.1.orderEmbOfFin hU2).injective h); dsimp at this; omega
          · have hval := congr_arg Fin.val ((q2.1.1.orderEmbOfFin hU2).injective h); dsimp at hval
            exact (Fin.ext (by omega) : r' = r) ▸ hr'
        · intro hr; exact Or.inr ⟨r, hr, rfl⟩
      rw [← hr1, ← hr2, hu_eq, hf_eq]
    rcases q1 with ⟨⟨u1, a1⟩, b1⟩; rcases q2 with ⟨⟨u2, a2⟩, b2⟩
    dsimp at hU_eq hA_eq hB_eq; rw [hU_eq, hA_eq, hB_eq]
  · -- Surjectivity
    rintro ⟨f, g⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, embSet, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨⟨hf, hg⟩, hcard_int, hfg⟩
    let Sf := Finset.image f Finset.univ
    let Sg := Finset.image g Finset.univ
    have hSf_card : Sf.card = m := by rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
    have hSg_card : Sg.card = m := by rw [Finset.card_image_of_injective _ hg.injective, Finset.card_univ, Fintype.card_fin]
    have hinter_eq : Sf ∩ Sg = {f i} := by
      have hmem : f i ∈ Sf ∩ Sg := Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ i),
        hfg ▸ Finset.mem_image_of_mem g (Finset.mem_univ j)⟩
      rcases Finset.card_eq_one.mp hcard_int with ⟨k, hk⟩
      rw [hk, Finset.mem_singleton] at hmem
      rw [hk, hmem]
    let U := Sf ∪ Sg
    have hU_card : U.card = 2 * m - 1 := by
      have h := Finset.card_union_add_card_inter Sf Sg
      rw [hSf_card, hSg_card, hcard_int] at h
      change U.card + 1 = m + m at h; omega
    let u := U.orderEmbOfFin hU_card
    have hu_mid : u ⟨i.val + j.val, hmid_lt⟩ = f i := by
      have hmem : f i ∈ (U : Set (Fin n)) := Finset.mem_union_left _ (Finset.mem_image_of_mem f (Finset.mem_univ i))
      rw [← Finset.range_orderEmbOfFin U hU_card] at hmem
      rcases hmem with ⟨idx, hidx⟩
      have hfilt_eq : U.filter (fun a => a < f i) =
          (Sf.filter (fun a => a < f i)) ∪ (Sg.filter (fun a => a < g j)) := by
        ext a; simp only [U, Finset.mem_filter, Finset.mem_union, hfg]; tauto
      have hdisj : Disjoint (Sf.filter (fun a => a < f i)) (Sg.filter (fun a => a < g j)) := by
        rw [Finset.disjoint_left]
        intro a ha hb
        simp only [Finset.mem_filter] at ha hb
        have hint : a ∈ Sf ∩ Sg := Finset.mem_inter.mpr ⟨ha.1, hb.1⟩
        rw [hinter_eq, Finset.mem_singleton] at hint
        exact lt_irrefl _ (hint ▸ ha.2)
      have hf_eq_ord : f = Sf.orderEmbOfFin hSf_card :=
        Finset.orderEmbOfFin_unique hSf_card (fun r => Finset.mem_image_of_mem f (Finset.mem_univ r)) hf
      have hg_eq_ord : g = Sg.orderEmbOfFin hSg_card :=
        Finset.orderEmbOfFin_unique hSg_card (fun r => Finset.mem_image_of_mem g (Finset.mem_univ r)) hg
      have hc1 : (Sf.filter (fun a => a < f i)).card = i.val := by
        rw [hf_eq_ord]; exact orderEmbOfFin_apply_lt_card Sf hSf_card i
      have hc2 : (Sg.filter (fun a => a < g j)).card = j.val := by
        rw [hg_eq_ord]; exact orderEmbOfFin_apply_lt_card Sg hSg_card j
      have hcard_idx : (U.filter (fun a => a < u idx)).card = i.val + j.val := by
        rw [hidx, hfilt_eq, Finset.card_union_of_disjoint hdisj, hc1, hc2]
      rw [orderEmbOfFin_apply_lt_card] at hcard_idx
      have : idx = ⟨i.val + j.val, hmid_lt⟩ := Fin.ext hcard_idx
      rw [← this, hidx]
    let A : Finset (Fin (i.val + j.val)) := Finset.univ.filter (fun r => u ⟨r.val, hlo_lt r⟩ ∈ Sf)
    let B : Finset (Fin (2 * m - 2 - i.val - j.val)) := Finset.univ.filter (fun r => u ⟨i.val + j.val + 1 + r.val, hhi_lt r⟩ ∈ Sf)
    have hA_card : A.card = i.val := by
      have hf_eq_ord : f = Sf.orderEmbOfFin hSf_card :=
        Finset.orderEmbOfFin_unique hSf_card (fun r => Finset.mem_image_of_mem f (Finset.mem_univ r)) hf
      have hc1 : (Sf.filter (fun a => a < f i)).card = i.val := by
        rw [hf_eq_ord]; exact orderEmbOfFin_apply_lt_card Sf hSf_card i
      trans (Sf.filter (fun a => a < f i)).card
      swap; exact hc1
      refine Finset.card_bij (fun r _ => u ⟨r.val, hlo_lt r⟩) ?_ ?_ ?_
      · intro r hr
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        exact ⟨hr, hu_mid ▸ u.lt_iff_lt.mpr (by simp only [Fin.lt_def]; omega)⟩
      · intro r1 _ r2 _ h; exact Fin.ext (by simpa using congr_arg Fin.val (u.injective h))
      · intro a ha
        simp only [Finset.mem_filter] at ha
        have hmem : a ∈ (U : Set (Fin n)) := Finset.mem_union_left _ ha.1
        rw [← Finset.range_orderEmbOfFin U hU_card] at hmem
        rcases hmem with ⟨idx, rfl⟩
        have hlt : idx.val < i.val + j.val := by
          have := u.lt_iff_lt.mp (hu_mid.symm ▸ ha.2); simpa [Fin.lt_def] using this
        refine ⟨⟨idx.val, hlt⟩, ?_, by congr 1⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ha.1
    have hB_card : B.card = m - 1 - i.val := by
      have hf_eq_ord : f = Sf.orderEmbOfFin hSf_card :=
        Finset.orderEmbOfFin_unique hSf_card (fun r => Finset.mem_image_of_mem f (Finset.mem_univ r)) hf
      have hc1 : (Sf.filter (fun a => a < f i)).card = i.val := by
        rw [hf_eq_ord]; exact orderEmbOfFin_apply_lt_card Sf hSf_card i
      have hgt : (Sf.filter (fun a => f i < a)).card = m - 1 - i.val := by
        have hsplit : Sf = (Sf.filter (fun a => a < f i)) ∪ {f i} ∪ (Sf.filter (fun a => f i < a)) := by
          ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · intro ha; rcases lt_trichotomy a (f i) with h | rfl | h
            · exact Or.inl (Or.inl ⟨ha, h⟩)
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr ⟨ha, h⟩
          · rintro ((⟨ha, _⟩ | rfl) | ⟨ha, _⟩)
            · exact ha
            · exact Finset.mem_image_of_mem f (Finset.mem_univ i)
            · exact ha
        have hd1 : Disjoint (Sf.filter (fun a => a < f i)) {f i} := by
          rw [Finset.disjoint_singleton_right, Finset.mem_filter]; rintro ⟨_, h⟩; exact lt_irrefl _ h
        have hd2 : Disjoint ((Sf.filter (fun a => a < f i)) ∪ {f i}) (Sf.filter (fun a => f i < a)) := by
          rw [Finset.disjoint_left]; intro a ha hb
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at ha hb
          rcases ha with ⟨_, h⟩ | rfl
          · exact lt_asymm h hb.2
          · exact lt_irrefl _ hb.2
        have hc := congr_arg Finset.card hsplit
        rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hc1, Finset.card_singleton, hSf_card] at hc
        omega
      trans (Sf.filter (fun a => f i < a)).card
      swap; exact hgt
      refine Finset.card_bij (fun r _ => u ⟨i.val + j.val + 1 + r.val, hhi_lt r⟩) ?_ ?_ ?_
      · intro r hr
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        exact ⟨hr, hu_mid ▸ u.lt_iff_lt.mpr (by simp only [Fin.lt_def]; omega)⟩
      · intro r1 _ r2 _ h; have := congr_arg Fin.val (u.injective h); dsimp at this; exact Fin.ext (by omega)
      · intro a ha
        simp only [Finset.mem_filter] at ha
        have hmem : a ∈ (U : Set (Fin n)) := Finset.mem_union_left _ ha.1
        rw [← Finset.range_orderEmbOfFin U hU_card] at hmem
        rcases hmem with ⟨idx, rfl⟩
        have hgt_idx : i.val + j.val < idx.val := by
          have := u.lt_iff_lt.mp (hu_mid.symm ▸ ha.2); simpa [Fin.lt_def] using this
        refine ⟨⟨idx.val - (i.val + j.val + 1), by omega⟩, ?_, by congr 1; exact Fin.ext (by dsimp; omega)⟩
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        have heq_idx : (⟨i.val + j.val + 1 + (idx.val - (i.val + j.val + 1)), hhi_lt ⟨idx.val - (i.val + j.val + 1), by omega⟩⟩ : Fin (2 * m - 1)) = idx :=
          Fin.ext (by dsimp; omega)
        rw [heq_idx]; exact ha.1
    have hq_mem : ((U, A), B) ∈ T := by
      simp only [T, Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨⟨hU_card, hA_card⟩, hB_card⟩
    refine ⟨((U, A), B), hq_mem, ?_⟩
    have hmkF : mkSf ((U, A), B) hq_mem = Sf := by
      ext a
      simp only [mkSf, A, B, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ((⟨r, hr, rfl⟩ | rfl) | ⟨r, hr, rfl⟩)
        · exact hr
        · exact hu_mid.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
        · exact hr
      · intro ha
        have hmem : a ∈ (U : Set (Fin n)) := Finset.mem_union_left _ ha
        rw [← Finset.range_orderEmbOfFin U hU_card] at hmem
        rcases hmem with ⟨idx, rfl⟩
        by_cases h1 : idx.val < i.val + j.val
        · exact Or.inl (Or.inl ⟨⟨idx.val, h1⟩, ha, rfl⟩)
        · by_cases h2 : idx.val = i.val + j.val
          · exact Or.inl (Or.inr (by congr 1; exact Fin.ext h2))
          · refine Or.inr ⟨⟨idx.val - (i.val + j.val + 1), by omega⟩, ?_, by congr 1; exact Fin.ext (by dsimp; omega)⟩
            have heq_idx : (⟨i.val + j.val + 1 + (idx.val - (i.val + j.val + 1)), hhi_lt ⟨idx.val - (i.val + j.val + 1), by omega⟩⟩ : Fin (2 * m - 1)) = idx :=
              Fin.ext (by dsimp; omega)
            rw [heq_idx]; exact ha
    have hmkG : mkSg ((U, A), B) hq_mem = Sg := by
      ext a
      simp only [mkSg, A, B, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ((⟨r, hr, rfl⟩ | rfl) | ⟨r, hr, rfl⟩)
        · have hu_mem := Finset.orderEmbOfFin_mem U hU_card ⟨r.val, hlo_lt r⟩
          exact (Finset.mem_union.mp hu_mem).resolve_left hr
        · exact hu_mid.symm ▸ hfg ▸ Finset.mem_image_of_mem g (Finset.mem_univ j)
        · have hu_mem := Finset.orderEmbOfFin_mem U hU_card ⟨i.val + j.val + 1 + r.val, hhi_lt r⟩
          exact (Finset.mem_union.mp hu_mem).resolve_left hr
      · intro ha
        have hmem : a ∈ (U : Set (Fin n)) := Finset.mem_union_right _ ha
        rw [← Finset.range_orderEmbOfFin U hU_card] at hmem
        rcases hmem with ⟨idx, rfl⟩
        by_cases h1 : idx.val < i.val + j.val
        · refine Or.inl (Or.inl ⟨⟨idx.val, h1⟩, ?_, rfl⟩)
          intro hsf
          have hint : u idx ∈ Sf ∩ Sg := Finset.mem_inter.mpr ⟨hsf, ha⟩
          rw [hinter_eq, Finset.mem_singleton, ← hu_mid] at hint
          have := congr_arg Fin.val (u.injective hint); dsimp at this; omega
        · by_cases h2 : idx.val = i.val + j.val
          · exact Or.inl (Or.inr (by congr 1; exact Fin.ext h2))
          · refine Or.inr ⟨⟨idx.val - (i.val + j.val + 1), by omega⟩, ?_, by congr 1; exact Fin.ext (by dsimp; omega)⟩
            have heq_idx : (⟨i.val + j.val + 1 + (idx.val - (i.val + j.val + 1)), hhi_lt ⟨idx.val - (i.val + j.val + 1), by omega⟩⟩ : Fin (2 * m - 1)) = idx :=
              Fin.ext (by dsimp; omega)
            rw [heq_idx]
            intro hsf
            have hint : u idx ∈ Sf ∩ Sg := Finset.mem_inter.mpr ⟨hsf, ha⟩
            rw [hinter_eq, Finset.mem_singleton, ← hu_mid] at hint
            have := congr_arg Fin.val (u.injective hint); dsimp at this; omega
    apply Prod.ext
    · have hf_eq_ord : f = Sf.orderEmbOfFin hSf_card :=
        Finset.orderEmbOfFin_unique hSf_card (fun r => Finset.mem_image_of_mem f (Finset.mem_univ r)) hf
      rw [hf_eq_ord]; simp_rw [hmkF]
    · have hg_eq_ord : g = Sg.orderEmbOfFin hSg_card :=
        Finset.orderEmbOfFin_unique hSg_card (fun r => Finset.mem_image_of_mem g (Finset.mem_univ r)) hg
      rw [hg_eq_ord]; simp_rw [hmkG]

/-! Tuple union bounds, 2nd & 4th moments, and asymptotic entropy limit -/

lemma choose_le_pow_nat (n k : ℕ) : Nat.choose n k ≤ n ^ k := by
  calc Nat.choose n k
      ≤ k.factorial * Nat.choose n k := Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
    _ = n.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose n k).symm
    _ ≤ n ^ k := Nat.descFactorial_le_pow n k

lemma card_powerset_card_le (n r : ℕ) (hn : 1 ≤ n) :
    ((Finset.univ : Finset (Fin n)).powerset.filter (fun U => U.card ≤ r)).card ≤ (r + 1) * n ^ r := by
  have hsub : (Finset.univ : Finset (Fin n)).powerset.filter (fun U => U.card ≤ r) ⊆
      (Finset.range (r + 1)).biUnion (fun t => (Finset.univ : Finset (Fin n)).powersetCard t) := by
    intro U hU
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard] at hU ⊢
    exact ⟨U.card, Nat.lt_succ_of_le hU.2, hU.1, rfl⟩
  calc ((Finset.univ : Finset (Fin n)).powerset.filter (fun U => U.card ≤ r)).card
      ≤ ((Finset.range (r + 1)).biUnion (fun t => (Finset.univ : Finset (Fin n)).powersetCard t)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ t ∈ Finset.range (r + 1), ((Finset.univ : Finset (Fin n)).powersetCard t).card :=
        Finset.card_biUnion_le
    _ = ∑ t ∈ Finset.range (r + 1), Nat.choose n t := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∑ _t ∈ Finset.range (r + 1), n ^ r := by
        refine Finset.sum_le_sum fun t ht => ?_
        have htr : t ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        exact (choose_le_pow_nat n t).trans (Nat.pow_le_pow_right hn htr)
    _ = (r + 1) * n ^ r := by simp

lemma embSet_image_inj {m n : ℕ} {f1 f2 : Fin m → Fin n}
    (hf1 : f1 ∈ embSet m n) (hf2 : f2 ∈ embSet m n)
    (h : Finset.image f1 Finset.univ = Finset.image f2 Finset.univ) : f1 = f2 := by
  simp only [embSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf1 hf2
  have hc1 : (Finset.image f1 Finset.univ).card = m := by
    rw [Finset.card_image_of_injective _ hf1.injective, Finset.card_univ, Fintype.card_fin]
  have h1 : f1 = (Finset.image f1 Finset.univ).orderEmbOfFin hc1 :=
    Finset.orderEmbOfFin_unique hc1 (fun i => Finset.mem_image_of_mem f1 (Finset.mem_univ i)) hf1
  have h2 : f2 = (Finset.image f1 Finset.univ).orderEmbOfFin hc1 :=
    Finset.orderEmbOfFin_unique hc1 (fun i => h ▸ Finset.mem_image_of_mem f2 (Finset.mem_univ i)) hf2
  exact h1.trans h2.symm

lemma card_pairs_union_le (m n r : ℕ) (hn : 1 ≤ n) :
    ((embSet m n ×ˢ embSet m n).filter (fun p =>
      (Finset.image p.1 Finset.univ ∪ Finset.image p.2 Finset.univ).card ≤ r)).card ≤
    (r + 1) * 4 ^ r * n ^ r := by
  let S := (embSet m n ×ˢ embSet m n).filter (fun p =>
    (Finset.image p.1 Finset.univ ∪ Finset.image p.2 Finset.univ).card ≤ r)
  let Uset := (Finset.univ : Finset (Fin n)).powerset.filter (fun U => U.card ≤ r)
  have hmap : ∀ p ∈ S, Finset.image p.1 Finset.univ ∪ Finset.image p.2 Finset.univ ∈ Uset := by
    intro p hp
    simp only [S, Uset, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hp ⊢
    exact hp.2
  have hfiber : ∀ U ∈ Uset,
      (S.filter (fun p => Finset.image p.1 Finset.univ ∪ Finset.image p.2 Finset.univ = U)).card ≤ 4 ^ r := by
    intro U hU
    have hUr : U.card ≤ r := (Finset.mem_filter.mp hU).2
    have hcard_inj : (S.filter (fun p => Finset.image p.1 Finset.univ ∪ Finset.image p.2 Finset.univ = U)).card ≤
        (U.powerset ×ˢ U.powerset).card := by
      refine Finset.card_le_card_of_injOn (fun p => (Finset.image p.1 Finset.univ, Finset.image p.2 Finset.univ)) ?_ ?_
      · intro p hp
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp ⊢
        rw [← hp.2]
        exact ⟨Finset.subset_union_left, Finset.subset_union_right⟩
      · intro p1 hp1 p2 hp2 heq
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp1 hp2
        apply Prod.ext
        · exact embSet_image_inj hp1.1.1.1 hp2.1.1.1 (congr_arg Prod.fst heq)
        · exact embSet_image_inj hp1.1.1.2 hp2.1.1.2 (congr_arg Prod.snd heq)
    calc (S.filter (fun p => Finset.image p.1 Finset.univ ∪ Finset.image p.2 Finset.univ = U)).card
        ≤ (U.powerset ×ˢ U.powerset).card := hcard_inj
      _ = 2 ^ U.card * 2 ^ U.card := by simp [Finset.card_product, Finset.card_powerset]
      _ = 4 ^ U.card := by rw [← mul_pow]; norm_num
      _ ≤ 4 ^ r := Nat.pow_le_pow_right (by norm_num) hUr
  calc S.card
      = ∑ U ∈ Uset, (S.filter (fun p => Finset.image p.1 Finset.univ ∪ Finset.image p.2 Finset.univ = U)).card :=
        Finset.card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _U ∈ Uset, 4 ^ r := Finset.sum_le_sum hfiber
    _ = Uset.card * 4 ^ r := by simp
    _ ≤ ((r + 1) * n ^ r) * 4 ^ r := Nat.mul_le_mul_right _ (card_powerset_card_le n r hn)
    _ = (r + 1) * 4 ^ r * n ^ r := by ring

lemma card_quads_union_le (m n r : ℕ) (hn : 1 ≤ n) :
    (((embSet m n ×ˢ embSet m n) ×ˢ (embSet m n ×ˢ embSet m n)).filter (fun q =>
      (Finset.image q.1.1 Finset.univ ∪ Finset.image q.1.2 Finset.univ ∪
       Finset.image q.2.1 Finset.univ ∪ Finset.image q.2.2 Finset.univ).card ≤ r)).card ≤
    (r + 1) * 16 ^ r * n ^ r := by
  let S := ((embSet m n ×ˢ embSet m n) ×ˢ (embSet m n ×ˢ embSet m n)).filter (fun q =>
    (Finset.image q.1.1 Finset.univ ∪ Finset.image q.1.2 Finset.univ ∪
     Finset.image q.2.1 Finset.univ ∪ Finset.image q.2.2 Finset.univ).card ≤ r)
  let Uset := (Finset.univ : Finset (Fin n)).powerset.filter (fun U => U.card ≤ r)
  let union4 := fun q : ((Fin m → Fin n) × (Fin m → Fin n)) × ((Fin m → Fin n) × (Fin m → Fin n)) =>
    Finset.image q.1.1 Finset.univ ∪ Finset.image q.1.2 Finset.univ ∪
    Finset.image q.2.1 Finset.univ ∪ Finset.image q.2.2 Finset.univ
  have hmap : ∀ q ∈ S, union4 q ∈ Uset := by
    intro q hq
    simp only [S, Uset, union4, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hq ⊢
    exact hq.2
  have hfiber : ∀ U ∈ Uset, (S.filter (fun q => union4 q = U)).card ≤ 16 ^ r := by
    intro U hU
    have hUr : U.card ≤ r := (Finset.mem_filter.mp hU).2
    have hcard_inj : (S.filter (fun q => union4 q = U)).card ≤
        ((U.powerset ×ˢ U.powerset) ×ˢ (U.powerset ×ˢ U.powerset)).card := by
      refine Finset.card_le_card_of_injOn (fun q =>
        ((Finset.image q.1.1 Finset.univ, Finset.image q.1.2 Finset.univ),
         (Finset.image q.2.1 Finset.univ, Finset.image q.2.2 Finset.univ))) ?_ ?_
      · intro q hq
        simp only [S, union4, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hq ⊢
        rw [← hq.2]
        exact ⟨⟨Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left),
                Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)⟩,
               ⟨Finset.subset_union_right.trans Finset.subset_union_left,
                Finset.subset_union_right⟩⟩
      · intro q1 hq1 q2 hq2 heq
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq1 hq2
        apply Prod.ext
        · apply Prod.ext
          · exact embSet_image_inj hq1.1.1.1.1 hq2.1.1.1.1 (congr_arg (fun t => t.1.1) heq)
          · exact embSet_image_inj hq1.1.1.1.2 hq2.1.1.1.2 (congr_arg (fun t => t.1.2) heq)
        · apply Prod.ext
          · exact embSet_image_inj hq1.1.1.2.1 hq2.1.1.2.1 (congr_arg (fun t => t.2.1) heq)
          · exact embSet_image_inj hq1.1.1.2.2 hq2.1.1.2.2 (congr_arg (fun t => t.2.2) heq)
    calc (S.filter (fun q => union4 q = U)).card
        ≤ ((U.powerset ×ˢ U.powerset) ×ˢ (U.powerset ×ˢ U.powerset)).card := hcard_inj
      _ = (2 ^ U.card * 2 ^ U.card) * (2 ^ U.card * 2 ^ U.card) := by simp [Finset.card_product, Finset.card_powerset]
      _ = 16 ^ U.card := by rw [← mul_pow, ← mul_pow]; norm_num
      _ ≤ 16 ^ r := Nat.pow_le_pow_right (by norm_num) hUr
  calc S.card
      = ∑ U ∈ Uset, (S.filter (fun q => union4 q = U)).card :=
        Finset.card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _U ∈ Uset, 16 ^ r := Finset.sum_le_sum hfiber
    _ = Uset.card * 16 ^ r := by simp
    _ ≤ ((r + 1) * n ^ r) * 16 ^ r := Nat.mul_le_mul_right _ (card_powerset_card_le n r hn)
    _ = (r + 1) * 16 ^ r * n ^ r := by ring

lemma four_sets_union_card_le {α : Type*} [DecidableEq α] {m : ℕ}
    {S1 S2 S3 S4 : Finset α}
    (h1 : S1.card = m) (h2 : S2.card = m) (h3 : S3.card = m) (h4 : S4.card = m)
    (hd1 : ¬ Disjoint S1 (S2 ∪ S3 ∪ S4))
    (hd2 : ¬ Disjoint S2 (S1 ∪ S3 ∪ S4))
    (hd3 : ¬ Disjoint S3 (S1 ∪ S2 ∪ S4))
    (hd4 : ¬ Disjoint S4 (S1 ∪ S2 ∪ S3)) :
    (S1 ∪ S2 ∪ S3 ∪ S4).card ≤ 4 * m - 2 := by
  let U := S1 ∪ S2 ∪ S3 ∪ S4
  let deg : α → ℕ := fun a =>
    (if a ∈ S1 then 1 else 0) + (if a ∈ S2 then 1 else 0) +
    (if a ∈ S3 then 1 else 0) + (if a ∈ S4 then 1 else 0)
  have hsum_deg : ∑ a ∈ U, deg a = 4 * m := by
    have hpart : ∀ S : Finset α, S ⊆ U → ∑ a ∈ U, (if a ∈ S then 1 else 0) = S.card := by
      intro S hSU
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hSU, Finset.sum_const, smul_eq_mul, mul_one]
    simp only [deg, Finset.sum_add_distrib]
    rw [hpart S1 (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)),
        hpart S2 (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)),
        hpart S3 (Finset.subset_union_right.trans Finset.subset_union_left),
        hpart S4 Finset.subset_union_right, h1, h2, h3, h4]
    omega
  have hdeg_pos : ∀ a ∈ U, 1 ≤ deg a := by
    intro a ha
    simp only [U, Finset.mem_union] at ha
    simp only [deg]
    rcases ha with ((h | h) | h) | h <;> simp [h] <;> omega
  have hsum_ex : ∑ a ∈ U, (deg a - 1) = 4 * m - U.card := by
    have h1' : ∑ a ∈ U, (deg a - 1) + U.card = ∑ a ∈ U, deg a := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => Nat.sub_add_cancel (hdeg_pos a ha)
    omega
  -- Show ∑ a ∈ U, (deg a - 1) ≥ 2!
  suffices hex2 : 2 ≤ ∑ a ∈ U, (deg a - 1) by
    change U.card ≤ 4 * m - 2
    omega
  rw [Finset.not_disjoint_iff] at hd1 hd2 hd3 hd4
  rcases hd1 with ⟨a1, ha1, ha1'⟩
  have ha1U : a1 ∈ U := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ha1))
  have ha1_deg : 2 ≤ deg a1 := by
    simp only [Finset.mem_union] at ha1'
    simp only [deg, ha1, ↓reduceIte]
    rcases ha1' with (h | h) | h <;> simp [h] <;> omega
  -- Pick a set among S2, S3, S4 that does not contain a1? If all contain a1, deg a1 = 4 >= 3!
  by_cases hdeg3 : 3 ≤ deg a1
  · calc 2 ≤ deg a1 - 1 := by omega
      _ ≤ ∑ a ∈ U, (deg a - 1) := Finset.single_le_sum (f := fun a => deg a - 1) (fun _ _ => Nat.zero_le _) ha1U
  · -- deg a1 = 2, so a1 is in S1 and EXACTLY ONE of S2, S3, S4.
    -- Thus at least one of S2, S3, S4 does not contain a1; pick its witness b ≠ a1!
    have hex_b : ∃ b ∈ U, b ≠ a1 ∧ 2 ≤ deg b := by
      by_cases hb2 : a1 ∉ S2
      · rcases hd2 with ⟨b, hb, hb'⟩
        refine ⟨b, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hb)),
          fun h => hb2 (h ▸ hb), ?_⟩
        simp only [Finset.mem_union] at hb'; simp only [deg, hb, ↓reduceIte]
        rcases hb' with (h | h) | h <;> simp [h] <;> omega
      · push Not at hb2
        by_cases hb3 : a1 ∉ S3
        · rcases hd3 with ⟨b, hb, hb'⟩
          refine ⟨b, Finset.mem_union_left _ (Finset.mem_union_right _ hb),
            fun h => hb3 (h ▸ hb), ?_⟩
          simp only [Finset.mem_union] at hb'; simp only [deg, hb, ↓reduceIte]
          rcases hb' with (h | h) | h <;> simp [h] <;> omega
        · push Not at hb3
          exfalso; apply hdeg3
          simp only [deg, ha1, hb2, hb3, ↓reduceIte]; omega
    rcases hex_b with ⟨b, hbU, hba, hb_deg⟩
    have hsub : ({a1, b} : Finset α) ⊆ U := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    calc 2 ≤ (deg a1 - 1) + (deg b - 1) := by omega
      _ = ∑ a ∈ ({a1, b} : Finset α), (deg a - 1) := by rw [Finset.sum_pair hba.symm]
      _ ≤ ∑ a ∈ U, (deg a - 1) := Finset.sum_le_sum_of_subset hsub

/-! Asymptotic moments and entropy limit -/

lemma tendsto_descFactorial_div_pow (k : ℕ) :
    Filter.Tendsto (fun n : ℕ => (n.descFactorial k : ℝ) / (n : ℝ) ^ k) Filter.atTop (nhds 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) - (k : ℝ)) / (n : ℝ)) Filter.atTop (nhds 1) := by
      have hsub : ∀ᶠ n : ℕ in Filter.atTop, ((n : ℝ) - (k : ℝ)) / (n : ℝ) = 1 - (k : ℝ) / (n : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn0]
      rw [Filter.tendsto_congr' hsub]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hprod := ih.mul h1
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop k] with n hn
    rw [Nat.descFactorial_succ, pow_succ, Nat.cast_mul, Nat.cast_sub hn]
    ring

lemma tendsto_choose_ratio (m : ℕ) (hm : 1 ≤ m) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) * (Nat.choose n (2 * m - 1) : ℝ) / (Nat.choose n m : ℝ) ^ 2)
      Filter.atTop (nhds ((Nat.factorial m : ℝ) ^ 2 / (Nat.factorial (2 * m - 1) : ℝ))) := by
  have h1 := tendsto_descFactorial_div_pow (2 * m - 1)
  have h2 := (tendsto_descFactorial_div_pow m).pow 2
  have hratio : Filter.Tendsto (fun n : ℕ =>
      ((n.descFactorial (2 * m - 1) : ℝ) / (n : ℝ) ^ (2 * m - 1)) /
      (((n.descFactorial m : ℝ) / (n : ℝ) ^ m) ^ 2)) Filter.atTop (nhds 1) := by
    have hd := h1.div h2 (by norm_num : ((1 : ℝ) ^ 2) ≠ 0)
    rw [one_pow, div_one] at hd
    exact hd
  have hmul := hratio.const_mul ((Nat.factorial m : ℝ) ^ 2 / (Nat.factorial (2 * m - 1) : ℝ))
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (2 * m)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfm : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hf2m : (Nat.factorial (2 * m - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m - 1))
  have hcm : (Nat.choose n m : ℝ) = (n.descFactorial m : ℝ) / (Nat.factorial m : ℝ) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose n m
    have hr : (n.descFactorial m : ℝ) = (Nat.factorial m : ℝ) * (Nat.choose n m : ℝ) := by exact_mod_cast h
    field_simp [hfm]; linarith
  have hc2m : (Nat.choose n (2 * m - 1) : ℝ) = (n.descFactorial (2 * m - 1) : ℝ) / (Nat.factorial (2 * m - 1) : ℝ) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose n (2 * m - 1)
    have hr : (n.descFactorial (2 * m - 1) : ℝ) = (Nat.factorial (2 * m - 1) : ℝ) * (Nat.choose n (2 * m - 1) : ℝ) := by exact_mod_cast h
    field_simp [hf2m]; linarith
  have hdm : (n.descFactorial m : ℝ) ≠ 0 := by
    have : 0 < n.descFactorial m := Nat.descFactorial_pos.mpr (by omega)
    exact Nat.cast_ne_zero.mpr this.ne'
  have hpow : (n : ℝ) * (n : ℝ) ^ (2 * m - 1) = ((n : ℝ) ^ m) ^ 2 := by
    rw [← pow_succ', show 2 * m - 1 + 1 = m + m by omega, pow_add, sq]
  rw [hcm, hc2m]
  field_simp [hn0, hfm, hf2m, hdm]
  rw [← hpow]
  ring

lemma choose_ge_pow_eventually (m : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, (1 / 2 : ℝ) * (n : ℝ) ^ m / (Nat.factorial m : ℝ) ≤ (Nat.choose n m : ℝ) := by
  have h := tendsto_descFactorial_div_pow m
  have hev := h.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with n hn hn1
  have hfm : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hnp : (0 : ℝ) < (n : ℝ) ^ m := by positivity
  have hcm : (Nat.choose n m : ℝ) = (n.descFactorial m : ℝ) / (Nat.factorial m : ℝ) := by
    have h0 := Nat.descFactorial_eq_factorial_mul_choose n m
    have hr : (n.descFactorial m : ℝ) = (Nat.factorial m : ℝ) * (Nat.choose n m : ℝ) := by exact_mod_cast h0
    field_simp [hfm.ne']; linarith
  rw [hcm]
  have hdesc : (1 / 2 : ℝ) * (n : ℝ) ^ m ≤ (n.descFactorial m : ℝ) := by
    have := (lt_div_iff₀ hnp).mp hn
    linarith
  exact div_le_div_of_nonneg_right hdesc hfm.le

noncomputable def Z_rv (m n : ℕ) (x : Fin m → Bool) (y : Fin n → Bool) : ℝ :=
  (deletionEmbeddingCount x y : ℝ) * (2 : ℝ) ^ m / (Nat.choose n m : ℝ)

lemma Z_rv_sub_one_eq {m n : ℕ} (hmn : m ≤ n) (x : Fin m → Bool) (y : Fin n → Bool) :
    Z_rv m n x y - 1 = (∑ f ∈ embSet m n, A_ind x f y) / (Nat.choose n m : ℝ) := by
  have hch_ne : (Nat.choose n m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hmn).ne'
  have hcnt : (deletionEmbeddingCount x y : ℝ) =
      ∑ f ∈ embSet m n, (if ∀ i, y (f i) = x i then (1 : ℝ) else 0) := by
    rw [deletionEmbeddingCount_eq_card_embSet, Finset.sum_boole]
  have hsumA : ∑ f ∈ embSet m n, A_ind x f y =
      (2 : ℝ) ^ m * (deletionEmbeddingCount x y : ℝ) - (Nat.choose n m : ℝ) := by
    have hrew : ∀ f ∈ embSet m n, A_ind x f y =
        (2 : ℝ) ^ m * (if ∀ i, y (f i) = x i then (1 : ℝ) else 0) - 1 := by
      intro f _; unfold A_ind; split_ifs <;> ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hcnt,
      Finset.sum_const, card_embSet, nsmul_eq_mul, mul_one]
  unfold Z_rv
  rw [hsumA]
  field_simp [hch_ne]

lemma unifAvg_Z_rv {m n : ℕ} (hmn : m ≤ n) (x : Fin m → Bool) :
    unifAvg n (Z_rv m n x) = 1 := by
  have havg0 : unifAvg n (fun y => Z_rv m n x y - 1) = 0 := by
    unfold unifAvg
    simp_rw [Z_rv_sub_one_eq hmn, ← Finset.sum_div]
    rw [Finset.sum_comm]
    have h0 : ∀ f ∈ embSet m n, ∑ y : Fin n → Bool, A_ind x f y = 0 := by
      intro f hf
      simpa using sum_A_ind_mul_eq_zero_of_disjoint x hf (T := ∅) (Finset.disjoint_empty_right _)
        (fun _ => 1) (fun _ _ _ => rfl)
    rw [Finset.sum_eq_zero h0, zero_div, zero_div]
  unfold unifAvg at havg0 ⊢
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one] at havg0
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  push_cast at havg0
  rw [sub_div, div_self h2n] at havg0
  linarith

lemma deletionEntropyBits_eq_sub_avg {m n : ℕ} (hmn : m ≤ n) (x : Fin m → Bool) :
    deletionEntropyBits n x * Real.log 2 =
      (n : ℝ) * Real.log 2 - unifAvg n (fun y => Z_rv m n x y * Real.log (Z_rv m n x y)) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hch_pos : (0 : ℝ) < (Nat.choose n m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hmn)
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2nm : (2 : ℝ) ^ (n - m) * (2 : ℝ) ^ m = (2 : ℝ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hmn]
  unfold deletionEntropyBits
  rw [div_mul_cancel₀ _ hlog2]
  have hterm : ∀ y : Fin n → Bool,
      Real.negMulLog ((deletionEmbeddingCount x y : ℝ) / ((Nat.choose n m * 2 ^ (n - m) : ℕ) : ℝ)) =
      ((n : ℝ) * Real.log 2 * Z_rv m n x y - Z_rv m n x y * Real.log (Z_rv m n x y)) / (2 : ℝ) ^ n := by
    intro y
    have hp : (deletionEmbeddingCount x y : ℝ) / ((Nat.choose n m * 2 ^ (n - m) : ℕ) : ℝ) =
        Z_rv m n x y / (2 : ℝ) ^ n := by
      unfold Z_rv
      push_cast
      have h1 : (2 : ℝ) ^ (n - m) ≠ 0 := by positivity
      have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [hch_pos.ne', h1, h2, h2n.ne']
      rw [← h2nm]; ring
    rw [hp, Real.negMulLog]
    by_cases hz : Z_rv m n x y = 0
    · simp [hz]
    · rw [Real.log_div hz h2n.ne', Real.log_pow]
      ring
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div, mul_div_assoc]
  have havgZ := unifAvg_Z_rv hmn x
  unfold unifAvg at havgZ ⊢
  rw [havgZ, mul_one]

lemma abs_A_ind_le {m n : ℕ} (x : Fin m → Bool) (f : Fin m → Fin n) (y : Fin n → Bool) :
    |A_ind x f y| ≤ (2 : ℝ) ^ m := by
  unfold A_ind
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  split_ifs
  · rw [abs_of_nonneg (by linarith)]; linarith
  · norm_num; linarith

lemma tendsto_n_mul_second_moment (m : ℕ) (hm : 1 ≤ m) (x : Fin m → Bool) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) * unifAvg n (fun y => (Z_rv m n x y - 1) ^ 2))
      Filter.atTop (nhds (((Nat.factorial m : ℝ) ^ 2 / (Nat.factorial (2 * m - 1) : ℝ)) * varQuadForm m x)) := by
  -- Decompose ∑_{f, g} unifAvg (A_f * A_g) into |S_f ∩ S_g| = 0 (0), = 1 (exact), ≥ 2 (O(n^(2m-2)))
  have hmain_lim := (tendsto_choose_ratio m hm).mul_const (varQuadForm m x)
  -- Show the difference tends to 0!
  suffices hdiff : Filter.Tendsto (fun n : ℕ =>
      (n : ℝ) * unifAvg n (fun y => (Z_rv m n x y - 1) ^ 2) -
      ((n : ℝ) * (Nat.choose n (2 * m - 1) : ℝ) / (Nat.choose n m : ℝ) ^ 2) * varQuadForm m x)
      Filter.atTop (nhds 0) by
    have hsum := hdiff.add hmain_lim
    rw [zero_add] at hsum
    exact hsum.congr (fun n => by ring)
  -- Bound the difference by C / n for large n!
  let C : ℝ := (2 * m - 1 : ℝ) * 4 ^ (2 * m - 2) * (2 : ℝ) ^ (2 * m) * (2 * (Nat.factorial m : ℝ)) ^ 2
  have hC_lim : Filter.Tendsto (fun n : ℕ => C / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm' ?_ hC_lim
  filter_upwards [choose_ge_pow_eventually m, Filter.eventually_ge_atTop (2 * m)] with n hch_ge hn
  have hmn : m ≤ n := by omega
  have hch_pos : (0 : ℝ) < (Nat.choose n m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hmn)
  -- Expand unifAvg ((Z - 1)^2) = (1 / choose n m ^ 2) * ∑ p ∈ embSet ×ˢ embSet, unifAvg (A_p1 * A_p2)
  have hexp : unifAvg n (fun y => (Z_rv m n x y - 1) ^ 2) =
      (∑ p ∈ embSet m n ×ˢ embSet m n, unifAvg n (fun y => A_ind x p.1 y * A_ind x p.2 y)) /
        (Nat.choose n m : ℝ) ^ 2 := by
    unfold unifAvg
    simp_rw [Z_rv_sub_one_eq hmn, div_pow, ← Finset.sum_div, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_product, Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ)]
    rw [div_div, div_div, mul_comm ((Nat.choose n m : ℝ) * (Nat.choose n m : ℝ)) ((2 : ℝ) ^ n)]
  -- Split embSet ×ˢ embSet into card_inter = 0, = 1, ≥ 2
  let P := embSet m n ×ˢ embSet m n
  let P0 := P.filter (fun p => (Finset.image p.1 Finset.univ ∩ Finset.image p.2 Finset.univ).card = 0)
  let P1 := P.filter (fun p => (Finset.image p.1 Finset.univ ∩ Finset.image p.2 Finset.univ).card = 1)
  let P2 := P.filter (fun p => 2 ≤ (Finset.image p.1 Finset.univ ∩ Finset.image p.2 Finset.univ).card)
  have hP_split : ∑ p ∈ P, unifAvg n (fun y => A_ind x p.1 y * A_ind x p.2 y) =
      (∑ p ∈ P0, unifAvg n (fun y => A_ind x p.1 y * A_ind x p.2 y)) +
      (∑ p ∈ P1, unifAvg n (fun y => A_ind x p.1 y * A_ind x p.2 y)) +
      (∑ p ∈ P2, unifAvg n (fun y => A_ind x p.1 y * A_ind x p.2 y)) := by
    have hdisj01 : Disjoint P0 P1 := Finset.disjoint_filter.mpr (fun _ _ h0 h1 => by omega)
    have hdisj012 : Disjoint (P0 ∪ P1) P2 := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [P0, P1, P2, Finset.mem_union, Finset.mem_filter] at hp1 hp2
      omega
    have hunion : P = (P0 ∪ P1) ∪ P2 := by
      ext p; simp only [P0, P1, P2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        by_cases h0 : (Finset.image p.1 Finset.univ ∩ Finset.image p.2 Finset.univ).card = 0
        · exact Or.inl (Or.inl ⟨hp, h0⟩)
        · by_cases h1 : (Finset.image p.1 Finset.univ ∩ Finset.image p.2 Finset.univ).card = 1
          · exact Or.inl (Or.inr ⟨hp, h1⟩)
          · exact Or.inr ⟨hp, by omega⟩
      · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj012, Finset.sum_union hdisj01]
  -- P0 sum is 0
  have hP0 : ∑ p ∈ P0, unifAvg n (fun y => A_ind x p.1 y * A_ind x p.2 y) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [P0, P, Finset.mem_filter, Finset.mem_product] at hp
    unfold unifAvg
    have hdisj : Disjoint (Finset.image p.1 Finset.univ) (Finset.image p.2 Finset.univ) :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hp.2)
    have h0 := sum_A_ind_mul_eq_zero_of_disjoint x hp.1.1 hdisj (A_ind x p.2) (by
      intro y1 y2 hy; unfold A_ind; congr 1; apply propext
      refine forall_congr' fun a => ?_
      rw [hy (p.2 a) (Finset.mem_image_of_mem p.2 (Finset.mem_univ a))])
    rw [h0, zero_div]
  -- P1 sum is exactly choose n (2m - 1) * varQuadForm m x
  have hP1 : ∑ p ∈ P1, unifAvg n (fun y => A_ind x p.1 y * A_ind x p.2 y) =
      (Nat.choose n (2 * m - 1) : ℝ) * varQuadForm m x := by
    -- Partition P1 by (i, j) : Fin m × Fin m where p.1 i = p.2 j
    have hpart : P1 = (Finset.univ : Finset (Fin m × Fin m)).biUnion
        (fun ij => P.filter (fun p => (Finset.image p.1 Finset.univ ∩ Finset.image p.2 Finset.univ).card = 1 ∧ p.1 ij.1 = p.2 ij.2)) := by
      ext p
      simp only [P1, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨hp, hc⟩
        rcases Finset.card_eq_one.mp hc with ⟨k, hk⟩
        have hk_mem : k ∈ Finset.image p.1 Finset.univ ∩ Finset.image p.2 Finset.univ := by rw [hk]; exact Finset.mem_singleton_self k
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hk_mem).1 with ⟨i, _, hi⟩
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hk_mem).2 with ⟨j, _, hj⟩
        exact ⟨(i, j), hp, hc, hi.trans hj.symm⟩
      · rintro ⟨_, hp, hc, _⟩; exact ⟨hp, hc⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m × Fin m)))
        (fun ij : Fin m × Fin m => P.filter (fun p => (Finset.image p.1 Finset.univ ∩ Finset.image p.2 Finset.univ).card = 1 ∧ p.1 ij.1 = p.2 ij.2)) := by
      intro ij1 _ ij2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [P, Finset.mem_filter, Finset.mem_product, embSet, Finset.mem_univ, true_and] at hp1 hp2
      rcases Finset.card_eq_one.mp hp1.2.1 with ⟨k, hk⟩
      have h1k : p.1 ij1.1 = k := Finset.mem_singleton.mp (hk ▸ Finset.mem_inter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hp1.2.2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
      have h2k : p.1 ij2.1 = k := Finset.mem_singleton.mp (hk ▸ Finset.mem_inter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hp2.2.2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
      have hi : ij1.1 = ij2.1 := hp1.1.1.injective (h1k.trans h2k.symm)
      have hj : ij1.2 = ij2.2 := hp1.1.2.injective ((hp1.2.2.symm.trans h1k).trans (h2k.symm.trans hp2.2.2))
      exact hne (Prod.ext hi hj)
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion hdisj]
    have hterm : ∀ ij : Fin m × Fin m,
        ∑ p ∈ P.filter (fun p => (Finset.image p.1 Finset.univ ∩ Finset.image p.2 Finset.univ).card = 1 ∧ p.1 ij.1 = p.2 ij.2),
          unifAvg n (fun y => A_ind x p.1 y * A_ind x p.2 y) =
        (Nat.choose n (2 * m - 1) : ℝ) *
          (bitSign (x ij.1) * bitSign (x ij.2) *
            (Nat.choose (ij.1.val + ij.2.val) ij.1.val : ℝ) *
            (Nat.choose (2 * m - 2 - ij.1.val - ij.2.val) (m - 1 - ij.1.val) : ℝ)) := by
      intro ⟨i, j⟩
      have hconst : ∀ p ∈ P.filter (fun p => (Finset.image p.1 Finset.univ ∩ Finset.image p.2 Finset.univ).card = 1 ∧ p.1 i = p.2 j),
          unifAvg n (fun y => A_ind x p.1 y * A_ind x p.2 y) = bitSign (x i) * bitSign (x j) := by
        intro p hp
        simp only [P, Finset.mem_filter, Finset.mem_product] at hp
        rcases Finset.card_eq_one.mp hp.2.1 with ⟨k, hk⟩
        have h1k : p.1 i = k := Finset.mem_singleton.mp (hk ▸ Finset.mem_inter.mpr
          ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hp.2.2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
        exact card_matching_pair x hp.1.1 hp.1.2 hk h1k (hp.2.2.symm.trans h1k)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_pairs_inter_one hm i j]
      push_cast; ring
    simp_rw [hterm]
    rw [Fintype.sum_prod_type]
    unfold varQuadForm
    simp_rw [← Finset.mul_sum]
  -- P2 sum bound
  have hP2_sub : P2 ⊆ P.filter (fun p => (Finset.image p.1 Finset.univ ∪ Finset.image p.2 Finset.univ).card ≤ 2 * m - 2) := by
    intro p hp
    simp only [P2, P, Finset.mem_filter, Finset.mem_product, embSet, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨hp.1, ?_⟩
    have h := Finset.card_union_add_card_inter (Finset.image p.1 Finset.univ) (Finset.image p.2 Finset.univ)
    rw [Finset.card_image_of_injective _ hp.1.1.injective, Finset.card_image_of_injective _ hp.1.2.injective,
      Finset.card_univ, Fintype.card_fin] at h
    omega
  have hP2_card : P2.card ≤ (2 * m - 1) * 4 ^ (2 * m - 2) * n ^ (2 * m - 2) := by
    have h1 := (Finset.card_le_card hP2_sub).trans (card_pairs_union_le m n (2 * m - 2) (by omega))
    have h2 : 2 * m - 2 + 1 = 2 * m - 1 := by omega
    rw [h2] at h1; exact h1
  have hP2_abs : |∑ p ∈ P2, unifAvg n (fun y => A_ind x p.1 y * A_ind x p.2 y)| ≤
      (2 * m - 1 : ℝ) * 4 ^ (2 * m - 2) * (n : ℝ) ^ (2 * m - 2) * (2 : ℝ) ^ (2 * m) := by
    have hterm_le : ∀ p ∈ P2, |unifAvg n (fun y => A_ind x p.1 y * A_ind x p.2 y)| ≤ (2 : ℝ) ^ (2 * m) := by
      intro p _
      unfold unifAvg
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
      refine (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mpr ?_
      calc |∑ y : Fin n → Bool, A_ind x p.1 y * A_ind x p.2 y|
          ≤ ∑ y : Fin n → Bool, |A_ind x p.1 y * A_ind x p.2 y| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _y : Fin n → Bool, (2 : ℝ) ^ (2 * m) := by
            refine Finset.sum_le_sum fun y _ => ?_
            rw [abs_mul, show 2 * m = m + m by omega, pow_add]
            exact mul_le_mul (abs_A_ind_le x p.1 y) (abs_A_ind_le x p.2 y) (abs_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ n := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    calc |∑ p ∈ P2, unifAvg n (fun y => A_ind x p.1 y * A_ind x p.2 y)|
        ≤ ∑ p ∈ P2, |unifAvg n (fun y => A_ind x p.1 y * A_ind x p.2 y)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ P2, (2 : ℝ) ^ (2 * m) := Finset.sum_le_sum hterm_le
      _ = (P2.card : ℝ) * (2 : ℝ) ^ (2 * m) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * m - 1 : ℕ) * 4 ^ (2 * m - 2) * n ^ (2 * m - 2) : ℕ) * (2 : ℝ) ^ (2 * m) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hP2_card) (by positivity)
      _ = (2 * m - 1 : ℝ) * 4 ^ (2 * m - 2) * (n : ℝ) ^ (2 * m - 2) * (2 : ℝ) ^ (2 * m) := by
          push_cast [Nat.cast_sub (show 1 ≤ 2 * m by omega)]; ring
  -- Combine into the difference bound!
  rw [hexp, hP_split, hP0, hP1, zero_add]
  have hcancel : (n : ℝ) * (((Nat.choose n (2 * m - 1) : ℝ) * varQuadForm m x +
      ∑ p ∈ P2, unifAvg n (fun y => A_ind x p.1 y * A_ind x p.2 y)) / (Nat.choose n m : ℝ) ^ 2) -
      (n : ℝ) * (Nat.choose n (2 * m - 1) : ℝ) / (Nat.choose n m : ℝ) ^ 2 * varQuadForm m x =
      (n : ℝ) * (∑ p ∈ P2, unifAvg n (fun y => A_ind x p.1 y * A_ind x p.2 y)) / (Nat.choose n m : ℝ) ^ 2 := by
    ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2m1_nn : (0 : ℝ) ≤ 2 * (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (show 1 ≤ 2 * m by omega)
    linarith
  rw [hcancel, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hn_pos,
    abs_of_pos (sq_pos_of_pos hch_pos)]
  have hch_sq : ((n : ℝ) ^ m / (2 * (Nat.factorial m : ℝ))) ^ 2 ≤ (Nat.choose n m : ℝ) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    linarith [show (n : ℝ) ^ m / (2 * (Nat.factorial m : ℝ)) = (1 / 2 : ℝ) * (n : ℝ) ^ m / (Nat.factorial m : ℝ) by ring]
  have hpow_simp : (n : ℝ) * (n : ℝ) ^ (2 * m - 2) / ((n : ℝ) ^ m) ^ 2 = 1 / (n : ℝ) := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow2 : (n : ℝ) * (n : ℝ) * (n : ℝ) ^ (2 * m - 2) = ((n : ℝ) ^ m) ^ 2 := by
      rw [mul_assoc, ← pow_succ', ← pow_succ', show 2 * m - 2 + 1 + 1 = m + m by omega, pow_add, sq]
    field_simp [hn0]
    linarith
  have hnum_nn : 0 ≤ (n : ℝ) * ((2 * m - 1 : ℝ) * 4 ^ (2 * m - 2) * (n : ℝ) ^ (2 * m - 2) * (2 : ℝ) ^ (2 * m)) := by positivity
  have hden_pos : 0 < ((n : ℝ) ^ m / (2 * (Nat.factorial m : ℝ))) ^ 2 := by positivity
  calc (n : ℝ) * |∑ p ∈ P2, unifAvg n (fun y => A_ind x p.1 y * A_ind x p.2 y)| / (Nat.choose n m : ℝ) ^ 2
      ≤ (n : ℝ) * ((2 * m - 1 : ℝ) * 4 ^ (2 * m - 2) * (n : ℝ) ^ (2 * m - 2) * (2 : ℝ) ^ (2 * m)) /
          (((n : ℝ) ^ m / (2 * (Nat.factorial m : ℝ))) ^ 2) :=
        div_le_div₀ hnum_nn (mul_le_mul_of_nonneg_left hP2_abs hn_pos.le) hden_pos hch_sq
    _ = ((2 * m - 1 : ℝ) * 4 ^ (2 * m - 2) * (2 : ℝ) ^ (2 * m) * (2 * (Nat.factorial m : ℝ)) ^ 2) *
          ((n : ℝ) * (n : ℝ) ^ (2 * m - 2) / ((n : ℝ) ^ m) ^ 2) := by
        rw [div_pow]; field_simp [show (n : ℝ) ^ m ≠ 0 by positivity, show (2 * (Nat.factorial m : ℝ)) ≠ 0 by positivity]
    _ = C / (n : ℝ) := by rw [hpow_simp]; simp only [C]; ring

lemma fourth_moment_bound (m : ℕ) (hm : 1 ≤ m) (x : Fin m → Bool) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in Filter.atTop,
      unifAvg n (fun y => (Z_rv m n x y - 1) ^ 4) ≤ K / (n : ℝ) ^ 2 := by
  let K : ℝ := (4 * m - 1 : ℝ) * 16 ^ (4 * m - 2) * (2 : ℝ) ^ (4 * m) * (2 * (Nat.factorial m : ℝ)) ^ 4
  have h4m1_nn : (0 : ℝ) ≤ 4 * (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast (show 1 ≤ 4 * m by omega)
    linarith
  refine ⟨K, by positivity, ?_⟩
  filter_upwards [choose_ge_pow_eventually m, Filter.eventually_ge_atTop (2 * m)] with n hch_ge hn
  have hmn : m ≤ n := by omega
  have hch_pos : (0 : ℝ) < (Nat.choose n m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hmn)
  let Q := (embSet m n ×ˢ embSet m n) ×ˢ (embSet m n ×ˢ embSet m n)
  have hexp : unifAvg n (fun y => (Z_rv m n x y - 1) ^ 4) =
      (∑ q ∈ Q, unifAvg n (fun y => A_ind x q.1.1 y * A_ind x q.1.2 y * A_ind x q.2.1 y * A_ind x q.2.2 y)) /
        (Nat.choose n m : ℝ) ^ 4 := by
    unfold unifAvg
    simp_rw [Z_rv_sub_one_eq hmn, div_pow, ← Finset.sum_div]
    have h4 : ∀ a : (Fin m → Fin n) → ℝ,
        (∑ f ∈ embSet m n, a f) ^ 4 =
        ∑ q ∈ Q, a q.1.1 * a q.1.2 * a q.2.1 * a q.2.2 := by
      intro a
      have hsq : (∑ f ∈ embSet m n, a f) ^ 2 = ∑ p ∈ embSet m n ×ˢ embSet m n, a p.1 * a p.2 := by
        rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, hsq, Finset.sum_mul_sum, ← Finset.sum_product']
      exact Finset.sum_congr rfl fun q _ => by ring
    simp_rw [h4]
    rw [Finset.sum_comm, div_div, div_div, mul_comm ((Nat.choose n m : ℝ) ^ 4) ((2 : ℝ) ^ n)]
  let Q_good := Q.filter (fun q =>
    (Finset.image q.1.1 Finset.univ ∪ Finset.image q.1.2 Finset.univ ∪
     Finset.image q.2.1 Finset.univ ∪ Finset.image q.2.2 Finset.univ).card ≤ 4 * m - 2)
  have hvanish : ∀ q ∈ Q, q ∉ Q_good →
      unifAvg n (fun y => A_ind x q.1.1 y * A_ind x q.1.2 y * A_ind x q.2.1 y * A_ind x q.2.2 y) = 0 := by
    intro q hq hnot
    simp only [Q_good, Finset.mem_filter, hq, true_and, not_le] at hnot
    simp only [Q, Finset.mem_product] at hq
    have hc : ∀ f ∈ embSet m n, (Finset.image f Finset.univ).card = m := by
      intro f hf
      simp only [embSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
    have hdisj_or : Disjoint (Finset.image q.1.1 Finset.univ) (Finset.image q.1.2 Finset.univ ∪ Finset.image q.2.1 Finset.univ ∪ Finset.image q.2.2 Finset.univ) ∨
        Disjoint (Finset.image q.1.2 Finset.univ) (Finset.image q.1.1 Finset.univ ∪ Finset.image q.2.1 Finset.univ ∪ Finset.image q.2.2 Finset.univ) ∨
        Disjoint (Finset.image q.2.1 Finset.univ) (Finset.image q.1.1 Finset.univ ∪ Finset.image q.1.2 Finset.univ ∪ Finset.image q.2.2 Finset.univ) ∨
        Disjoint (Finset.image q.2.2 Finset.univ) (Finset.image q.1.1 Finset.univ ∪ Finset.image q.1.2 Finset.univ ∪ Finset.image q.2.1 Finset.univ) := by
      by_contra hall
      push Not at hall
      have hle := four_sets_union_card_le (hc _ hq.1.1) (hc _ hq.1.2) (hc _ hq.2.1) (hc _ hq.2.2)
        hall.1 hall.2.1 hall.2.2.1 hall.2.2.2
      omega
    unfold unifAvg
    have hdep : ∀ (f1 f2 f3 : Fin m → Fin n) (y1 y2 : Fin n → Bool),
        (∀ a ∈ Finset.image f1 Finset.univ ∪ Finset.image f2 Finset.univ ∪ Finset.image f3 Finset.univ, y1 a = y2 a) →
        A_ind x f1 y1 * A_ind x f2 y1 * A_ind x f3 y1 = A_ind x f1 y2 * A_ind x f2 y2 * A_ind x f3 y2 := by
      intro f1 f2 f3 y1 y2 hy
      have heq : ∀ (f : Fin m → Fin n), Finset.image f Finset.univ ⊆
          Finset.image f1 Finset.univ ∪ Finset.image f2 Finset.univ ∪ Finset.image f3 Finset.univ →
          A_ind x f y1 = A_ind x f y2 := by
        intro f hsub; unfold A_ind; congr 1; apply propext
        refine forall_congr' fun a => ?_
        rw [hy (f a) (hsub (Finset.mem_image_of_mem f (Finset.mem_univ a)))]
      rw [heq f1 (Finset.subset_union_left.trans Finset.subset_union_left),
          heq f2 (Finset.subset_union_right.trans Finset.subset_union_left),
          heq f3 Finset.subset_union_right]
    rcases hdisj_or with hd | hd | hd | hd
    · have h0 := sum_A_ind_mul_eq_zero_of_disjoint x hq.1.1 hd
        (fun y => A_ind x q.1.2 y * A_ind x q.2.1 y * A_ind x q.2.2 y) (hdep q.1.2 q.2.1 q.2.2)
      have hrew : (∑ y : Fin n → Bool, A_ind x q.1.1 y * A_ind x q.1.2 y * A_ind x q.2.1 y * A_ind x q.2.2 y) = 0 := by
        convert h0 using 1; refine Finset.sum_congr rfl fun y _ => by ring
      rw [hrew, zero_div]
    · have h0 := sum_A_ind_mul_eq_zero_of_disjoint x hq.1.2 hd
        (fun y => A_ind x q.1.1 y * A_ind x q.2.1 y * A_ind x q.2.2 y) (hdep q.1.1 q.2.1 q.2.2)
      have hrew : (∑ y : Fin n → Bool, A_ind x q.1.1 y * A_ind x q.1.2 y * A_ind x q.2.1 y * A_ind x q.2.2 y) = 0 := by
        convert h0 using 1; refine Finset.sum_congr rfl fun y _ => by ring
      rw [hrew, zero_div]
    · have h0 := sum_A_ind_mul_eq_zero_of_disjoint x hq.2.1 hd
        (fun y => A_ind x q.1.1 y * A_ind x q.1.2 y * A_ind x q.2.2 y) (hdep q.1.1 q.1.2 q.2.2)
      have hrew : (∑ y : Fin n → Bool, A_ind x q.1.1 y * A_ind x q.1.2 y * A_ind x q.2.1 y * A_ind x q.2.2 y) = 0 := by
        convert h0 using 1; refine Finset.sum_congr rfl fun y _ => by ring
      rw [hrew, zero_div]
    · have h0 := sum_A_ind_mul_eq_zero_of_disjoint x hq.2.2 hd
        (fun y => A_ind x q.1.1 y * A_ind x q.1.2 y * A_ind x q.2.1 y) (hdep q.1.1 q.1.2 q.2.1)
      have hrew : (∑ y : Fin n → Bool, A_ind x q.1.1 y * A_ind x q.1.2 y * A_ind x q.2.1 y * A_ind x q.2.2 y) = 0 := by
        convert h0 using 1; refine Finset.sum_congr rfl fun y _ => by ring
      rw [hrew, zero_div]
  have hsum_eq : ∑ q ∈ Q, unifAvg n (fun y => A_ind x q.1.1 y * A_ind x q.1.2 y * A_ind x q.2.1 y * A_ind x q.2.2 y) =
      ∑ q ∈ Q_good, unifAvg n (fun y => A_ind x q.1.1 y * A_ind x q.1.2 y * A_ind x q.2.1 y * A_ind x q.2.2 y) :=
    (Finset.sum_subset (Finset.filter_subset _ Q) hvanish).symm
  have hQ_card : Q_good.card ≤ (4 * m - 1) * 16 ^ (4 * m - 2) * n ^ (4 * m - 2) := by
    have h := card_quads_union_le m n (4 * m - 2) (by omega)
    have h2 : 4 * m - 2 + 1 = 4 * m - 1 := by omega
    rw [h2] at h; exact h
  have hQ_le : ∑ q ∈ Q_good, unifAvg n (fun y => A_ind x q.1.1 y * A_ind x q.1.2 y * A_ind x q.2.1 y * A_ind x q.2.2 y) ≤
      (4 * m - 1 : ℝ) * 16 ^ (4 * m - 2) * (n : ℝ) ^ (4 * m - 2) * (2 : ℝ) ^ (4 * m) := by
    have hterm_le : ∀ q ∈ Q_good,
        unifAvg n (fun y => A_ind x q.1.1 y * A_ind x q.1.2 y * A_ind x q.2.1 y * A_ind x q.2.2 y) ≤ (2 : ℝ) ^ (4 * m) := by
      intro q _
      refine (le_abs_self _).trans ?_
      unfold unifAvg
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
      refine (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mpr ?_
      calc |∑ y : Fin n → Bool, A_ind x q.1.1 y * A_ind x q.1.2 y * A_ind x q.2.1 y * A_ind x q.2.2 y|
          ≤ ∑ y : Fin n → Bool, |A_ind x q.1.1 y * A_ind x q.1.2 y * A_ind x q.2.1 y * A_ind x q.2.2 y| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _y : Fin n → Bool, (2 : ℝ) ^ (4 * m) := by
            refine Finset.sum_le_sum fun y _ => ?_
            simp only [abs_mul]
            have h4m : (2 : ℝ) ^ (4 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m * (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
              rw [show 4 * m = m + m + m + m by omega, pow_add, pow_add, pow_add]
            rw [h4m]
            exact mul_le_mul (mul_le_mul (mul_le_mul (abs_A_ind_le x q.1.1 y) (abs_A_ind_le x q.1.2 y) (abs_nonneg _) (by positivity))
              (abs_A_ind_le x q.2.1 y) (abs_nonneg _) (by positivity)) (abs_A_ind_le x q.2.2 y) (abs_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (4 * m) * (2 : ℝ) ^ n := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    calc ∑ q ∈ Q_good, unifAvg n (fun y => A_ind x q.1.1 y * A_ind x q.1.2 y * A_ind x q.2.1 y * A_ind x q.2.2 y)
        ≤ ∑ _q ∈ Q_good, (2 : ℝ) ^ (4 * m) := Finset.sum_le_sum hterm_le
      _ = (Q_good.card : ℝ) * (2 : ℝ) ^ (4 * m) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((4 * m - 1 : ℕ) * 16 ^ (4 * m - 2) * n ^ (4 * m - 2) : ℕ) * (2 : ℝ) ^ (4 * m) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hQ_card) (by positivity)
      _ = (4 * m - 1 : ℝ) * 16 ^ (4 * m - 2) * (n : ℝ) ^ (4 * m - 2) * (2 : ℝ) ^ (4 * m) := by
          push_cast [Nat.cast_sub (show 1 ≤ 4 * m by omega)]; ring
  have hch_4 : ((n : ℝ) ^ m / (2 * (Nat.factorial m : ℝ))) ^ 4 ≤ (Nat.choose n m : ℝ) ^ 4 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 4
    linarith [show (n : ℝ) ^ m / (2 * (Nat.factorial m : ℝ)) = (1 / 2 : ℝ) * (n : ℝ) ^ m / (Nat.factorial m : ℝ) by ring]
  have hpow_simp : (n : ℝ) ^ (4 * m - 2) / ((n : ℝ) ^ m) ^ 4 = 1 / (n : ℝ) ^ 2 := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow2 : (n : ℝ) ^ 2 * (n : ℝ) ^ (4 * m - 2) = ((n : ℝ) ^ m) ^ 4 := by
      rw [← pow_add, show 2 + (4 * m - 2) = m * 4 by omega, pow_mul]
    field_simp [hn0]
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnum_nn : 0 ≤ (4 * m - 1 : ℝ) * 16 ^ (4 * m - 2) * (n : ℝ) ^ (4 * m - 2) * (2 : ℝ) ^ (4 * m) := by positivity
  have hden_pos : 0 < ((n : ℝ) ^ m / (2 * (Nat.factorial m : ℝ))) ^ 4 := by positivity
  rw [hexp, hsum_eq]
  calc (∑ q ∈ Q_good, unifAvg n (fun y => A_ind x q.1.1 y * A_ind x q.1.2 y * A_ind x q.2.1 y * A_ind x q.2.2 y)) / (Nat.choose n m : ℝ) ^ 4
      ≤ ((4 * m - 1 : ℝ) * 16 ^ (4 * m - 2) * (n : ℝ) ^ (4 * m - 2) * (2 : ℝ) ^ (4 * m)) /
          (((n : ℝ) ^ m / (2 * (Nat.factorial m : ℝ))) ^ 4) :=
        div_le_div₀ hnum_nn hQ_le hden_pos hch_4
    _ = K * ((n : ℝ) ^ (4 * m - 2) / ((n : ℝ) ^ m) ^ 4) := by
        rw [div_pow]; simp only [K]
        field_simp [show (n : ℝ) ^ m ≠ 0 by positivity, show (2 * (Nat.factorial m : ℝ)) ≠ 0 by positivity]
    _ = K / (n : ℝ) ^ 2 := by rw [hpow_simp]; ring


/-! Final assembly: asymptotic entropy limit and wishpool_disproof -/

lemma unifAvg_abs_cube_le_sqrt {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    unifAvg n (fun y => |f y| ^ 3) ≤
      Real.sqrt (unifAvg n (fun y => (f y) ^ 2) * unifAvg n (fun y => (f y) ^ 4)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Bool))
    (fun y => |f y|) (fun y => (f y) ^ 2)
  have h1 : ∀ y : Fin n → Bool, |f y| * (f y) ^ 2 = |f y| ^ 3 := by
    intro y; rw [← sq_abs (f y)]; ring
  have h2 : ∀ y : Fin n → Bool, |f y| ^ 2 = (f y) ^ 2 := fun y => sq_abs (f y)
  have h3 : ∀ y : Fin n → Bool, ((f y) ^ 2) ^ 2 = (f y) ^ 4 := fun y => by ring
  simp_rw [h1, h2, h3] at hcs
  unfold unifAvg
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hnn : 0 ≤ (∑ y : Fin n → Bool, |f y| ^ 3) / (2 : ℝ) ^ n :=
    div_nonneg (Finset.sum_nonneg fun y _ => by positivity) h2n.le
  rw [← Real.sqrt_sq hnn]
  refine Real.sqrt_le_sqrt ?_
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right hcs (by positivity)

lemma tendsto_n_mul_entropy_gap (m : ℕ) (hm : 1 ≤ m) (x : Fin m → Bool) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) * ((n : ℝ) * Real.log 2 - deletionEntropyBits n x * Real.log 2))
      Filter.atTop
      (nhds ((1 / 2 : ℝ) * ((Nat.factorial m : ℝ) ^ 2 / (Nat.factorial (2 * m - 1) : ℝ)) * varQuadForm m x)) := by
  have h2nd := (tendsto_n_mul_second_moment m hm x).const_mul (1 / 2 : ℝ)
  have hlim_eq : (1 / 2 : ℝ) * (((Nat.factorial m : ℝ) ^ 2 / (Nat.factorial (2 * m - 1) : ℝ)) * varQuadForm m x) =
      (1 / 2 : ℝ) * ((Nat.factorial m : ℝ) ^ 2 / (Nat.factorial (2 * m - 1) : ℝ)) * varQuadForm m x := by ring
  rw [hlim_eq] at h2nd
  suffices hdiff : Filter.Tendsto (fun n : ℕ =>
      (n : ℝ) * ((n : ℝ) * Real.log 2 - deletionEntropyBits n x * Real.log 2) -
      (1 / 2 : ℝ) * ((n : ℝ) * unifAvg n (fun y => (Z_rv m n x y - 1) ^ 2)))
      Filter.atTop (nhds 0) by
    have hsum := hdiff.add h2nd
    rw [zero_add] at hsum
    exact hsum.congr (fun n => by ring)
  rcases fourth_moment_bound m hm x with ⟨K, hK_nn, h4ev⟩
  -- Since n * unifAvg((Z-1)^2) converges, it is eventually bounded by some M2 > 0
  let L2 : ℝ := ((Nat.factorial m : ℝ) ^ 2 / (Nat.factorial (2 * m - 1) : ℝ)) * varQuadForm m x
  have h2ev : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) * unifAvg n (fun y => (Z_rv m n x y - 1) ^ 2) ≤ |L2| + 1 := by
    have h := (tendsto_n_mul_second_moment m hm x).eventually (Iio_mem_nhds (show L2 < |L2| + 1 by linarith [le_abs_self L2]))
    filter_upwards [h] with n hn using hn.le
  let B : ℝ := 4 * Real.sqrt ((|L2| + 1) * K)
  have hB_lim : Filter.Tendsto (fun n : ℕ => B / Real.sqrt (n : ℝ)) Filter.atTop (nhds 0) := by
    have hsq : Filter.Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.comp Real.tendsto_sqrt_atTop tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hsq
  refine squeeze_zero_norm' ?_ hB_lim
  filter_upwards [h4ev, h2ev, Filter.eventually_ge_atTop m, Filter.eventually_ge_atTop 1] with n h4 h2 hmn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [deletionEntropyBits_eq_sub_avg hmn x]
  have havg1 : unifAvg n (fun y => Z_rv m n x y - 1) = 0 := by
    have h := unifAvg_Z_rv hmn x
    unfold unifAvg at h ⊢
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    rw [sub_div, div_self (by positivity : (2 : ℝ) ^ n ≠ 0), h, sub_self]
  have hsub_eq : (n : ℝ) * ((n : ℝ) * Real.log 2 - ((n : ℝ) * Real.log 2 - unifAvg n (fun y => Z_rv m n x y * Real.log (Z_rv m n x y)))) -
      (1 / 2 : ℝ) * ((n : ℝ) * unifAvg n (fun y => (Z_rv m n x y - 1) ^ 2)) =
      (n : ℝ) * unifAvg n (fun y => Z_rv m n x y * Real.log (Z_rv m n x y) - (Z_rv m n x y - 1) - (Z_rv m n x y - 1) ^ 2 / 2) := by
    have hlin : unifAvg n (fun y => Z_rv m n x y * Real.log (Z_rv m n x y) - (Z_rv m n x y - 1) - (Z_rv m n x y - 1) ^ 2 / 2) =
        unifAvg n (fun y => Z_rv m n x y * Real.log (Z_rv m n x y)) -
        unifAvg n (fun y => Z_rv m n x y - 1) -
        (1 / 2 : ℝ) * unifAvg n (fun y => (Z_rv m n x y - 1) ^ 2) := by
      unfold unifAvg
      simp_rw [Finset.sum_sub_distrib, ← Finset.sum_div]
      ring
    rw [hlin, havg1]; ring
  rw [hsub_eq, Real.norm_eq_abs, abs_mul, abs_of_pos hn_pos]
  have havg_abs : |unifAvg n (fun y => Z_rv m n x y * Real.log (Z_rv m n x y) - (Z_rv m n x y - 1) - (Z_rv m n x y - 1) ^ 2 / 2)| ≤
      4 * unifAvg n (fun y => |Z_rv m n x y - 1| ^ 3) := by
    unfold unifAvg
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n), ← mul_div_assoc, Finset.mul_sum]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    have hZ_nn : 0 ≤ Z_rv m n x y := by
      unfold Z_rv
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (Nat.cast_nonneg _)
    exact abs_mul_log_sub_quad_le (Z_rv m n x y) hZ_nn
  have hcs := unifAvg_abs_cube_le_sqrt (fun y => Z_rv m n x y - 1)
  have h2_le : unifAvg n (fun y => (Z_rv m n x y - 1) ^ 2) ≤ (|L2| + 1) / (n : ℝ) :=
    (le_div_iff₀ hn_pos).mpr (by linarith)
  have h2_nn : 0 ≤ unifAvg n (fun y => (Z_rv m n x y - 1) ^ 2) := by
    unfold unifAvg
    exact div_nonneg (Finset.sum_nonneg fun y _ => sq_nonneg _) (by positivity)
  have h4_nn : 0 ≤ unifAvg n (fun y => (Z_rv m n x y - 1) ^ 4) := by
    unfold unifAvg
    exact div_nonneg (Finset.sum_nonneg fun y _ => by positivity) (by positivity)
  have hprod : unifAvg n (fun y => (Z_rv m n x y - 1) ^ 2) * unifAvg n (fun y => (Z_rv m n x y - 1) ^ 4) ≤
      ((|L2| + 1) * K) / (n : ℝ) ^ 3 := by
    calc unifAvg n (fun y => (Z_rv m n x y - 1) ^ 2) * unifAvg n (fun y => (Z_rv m n x y - 1) ^ 4)
        ≤ ((|L2| + 1) / (n : ℝ)) * (K / (n : ℝ) ^ 2) :=
          mul_le_mul h2_le h4 h4_nn (by positivity)
      _ = ((|L2| + 1) * K) / (n : ℝ) ^ 3 := by ring
  have hsqrt_n3 : Real.sqrt ((n : ℝ) ^ 3) = (n : ℝ) * Real.sqrt (n : ℝ) := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn_pos.le]
  calc (n : ℝ) * |unifAvg n (fun y => Z_rv m n x y * Real.log (Z_rv m n x y) - (Z_rv m n x y - 1) - (Z_rv m n x y - 1) ^ 2 / 2)|
      ≤ (n : ℝ) * (4 * unifAvg n (fun y => |Z_rv m n x y - 1| ^ 3)) :=
        mul_le_mul_of_nonneg_left havg_abs hn_pos.le
    _ ≤ (n : ℝ) * (4 * Real.sqrt (unifAvg n (fun y => (Z_rv m n x y - 1) ^ 2) * unifAvg n (fun y => (Z_rv m n x y - 1) ^ 4))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (by norm_num)) hn_pos.le
    _ ≤ (n : ℝ) * (4 * Real.sqrt (((|L2| + 1) * K) / (n : ℝ) ^ 3)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod) (by norm_num)) hn_pos.le
    _ = B / Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_div (by positivity), hsqrt_n3]
        simp only [B]
        have hsqn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        field_simp [hn_pos.ne', hsqn]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro htarget
  rcases exists_varQuadForm_lt_alternating with ⟨m, hm, x, hQ_lt⟩
  rcases htarget m hm with ⟨N, _, hN⟩
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hle_ev : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) * ((n : ℝ) * Real.log 2 - deletionEntropyBits n (alternatingDeletionOutput m) * Real.log 2) ≤
      (n : ℝ) * ((n : ℝ) * Real.log 2 - deletionEntropyBits n x * Real.log 2) := by
    filter_upwards [Filter.eventually_gt_atTop N] with n hn
    have hH := hN n hn x
    have hmul : deletionEntropyBits n x * Real.log 2 ≤ deletionEntropyBits n (alternatingDeletionOutput m) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hH hlog2.le
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)
  have hlim_le := le_of_tendsto_of_tendsto
    (tendsto_n_mul_entropy_gap m hm (alternatingDeletionOutput m))
    (tendsto_n_mul_entropy_gap m hm x) hle_ev
  have hfac_pos : (0 : ℝ) < (1 / 2 : ℝ) * ((Nat.factorial m : ℝ) ^ 2 / (Nat.factorial (2 * m - 1) : ℝ)) := by
    have h1 : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have h2 : (0 : ℝ) < (Nat.factorial (2 * m - 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (2 * m - 1))
    positivity
  have hlt : (1 / 2 : ℝ) * ((Nat.factorial m : ℝ) ^ 2 / (Nat.factorial (2 * m - 1) : ℝ)) * varQuadForm m x <
      (1 / 2 : ℝ) * ((Nat.factorial m : ℝ) ^ 2 / (Nat.factorial (2 * m - 1) : ℝ)) * varQuadForm m (alternatingDeletionOutput m) :=
    mul_lt_mul_of_pos_left hQ_lt hfac_pos
  linarith
