import BourgadeHuang.EdgeCMS.RankPicard
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! Factorial decay of powers gives an inverse on arbitrary finite
collision-free segments, with no smallness restriction on the length. -/
noncomputable section
open scoped Topology BoundedContinuousFunction
open Set Filter MeasureTheory
namespace BourgadeHuang.EdgeCMS.LocalRank
open BourgadeHuang.CMS
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000
variable {d : ℕ}

def picard (a : ℝ →ᵇ Mat d) : Curve d →L[ℂ] Curve d :=
  prim.comp (complexBoundedCoefficientOperator a)

theorem picard_pow (a : ℝ →ᵇ Mat d) (g : Curve d) (n : ℕ) (t : ℝ) :
    ‖((picard a)^n) g t‖ ≤ ‖a‖^n/(n.factorial:ℝ)*‖g‖*(clip t)^n := by
  induction n generalizing t with
  | zero => simpa using g.norm_coe_le_norm t
  | succ n ih =>
    rw [pow_succ']
    let f := complexBoundedCoefficientOperator a ((picard a ^ n) g)
    change ‖prim f t‖ ≤ _
    rw [prim_val]
    have ht := clip_mem t
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
    let C := ‖a‖ * (‖a‖^n/(n.factorial:ℝ)*‖g‖)
    have hh : (∫ s in (0:ℝ)..clip t, ‖f s‖) ≤ ∫ s in (0:ℝ)..clip t, C*s^n := by
      apply intervalIntegral.integral_mono_on ht.1 (f.continuous.norm.intervalIntegrable _ _)
        ((continuous_const.mul (continuous_id.pow n)).intervalIntegrable _ _)
      intro s hs
      have he := ih s
      rw [clip_eq (show s ∈ Icc (0:ℝ) 1 from ⟨hs.1,hs.2.trans ht.2⟩)] at he
      unfold C
      rw [mul_assoc ‖a‖]
      exact ((a s).le_opNorm _).trans (mul_le_mul (a.norm_coe_le_norm s) he
        (norm_nonneg _) (norm_nonneg a))
    apply hh.trans
    rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (Nat.succ_ne_zero n),
      sub_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ ‖a‖]
    unfold C
    exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv_rev]; ring)

private theorem geometric_unit {R : Type} [NormedRing R] {p : R}
    (h : Summable (fun n : ℕ => p^n)) : IsUnit (1-p) := by
  have ht : Tendsto (fun n : ℕ => 1-p^n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:R))).sub h.tendsto_atTop_zero
  refine ⟨⟨1-p,∑' n : ℕ,p^n,?_,?_⟩,rfl⟩
  · refine tendsto_nhds_unique (h.hasSum.mul_left (1-p)).tendsto_sum_nat ?_
    convert ht using 1
    ext n
    rw [←Finset.mul_sum,mul_neg_geom_sum]
  · refine tendsto_nhds_unique (h.hasSum.mul_right (1-p)).tendsto_sum_nat ?_
    convert ht using 1
    ext n
    rw [←Finset.sum_mul,geom_sum_mul_neg]

private theorem smaller {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (P : (ℝ →ᵇ E) →L[ℂ] (ℝ →ᵇ E)) (M : ℝ) (hm : 0 ≤ M)
    (h : ∀ (g : ℝ →ᵇ E) (n : ℕ) (t : ℝ),
      ‖(P^n) g t‖ ≤ M^n/(n.factorial:ℝ)*‖g‖*(clip t)^n) :
    IsUnit (1-P) := by
  have hs : Summable (fun n : ℕ => P^n) := by
    refine Summable.of_norm_bounded _ (Real.summable_pow_div_factorial M) (fun n => ?_)
    refine (P^n).opNorm_le_bound (by positivity) (fun g => ?_)
    refine BoundedContinuousFunction.norm_le_of_nonempty.mpr (fun t => ?_)
    exact (h g n t).trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (clip_mem t).1 (clip_mem t).2))
  exact geometric_unit hs

theorem picard_unit (a : ℝ →ᵇ Mat d) : IsUnit (1-picard a) :=
  smaller (picard a) ‖a‖ (norm_nonneg a) (picard_pow a)

end BourgadeHuang.EdgeCMS.LocalRank
