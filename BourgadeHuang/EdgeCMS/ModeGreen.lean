import BourgadeHuang.CMS.BackwardODERepresentation

/-! Inversion of a scalar spectral difference on the entire real line.
Time reversal handles negative real parts without a growing integral. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction
namespace BourgadeHuang.EdgeCMS.Modes
open CMS
set_option maxHeartbeats 900000

private theorem backward_estimate {l : ℂ} (hl : 0 < l.re) (f : ℝ →ᵇ (Unit → ℂ))
    (t : ℝ) : ‖freeBackwardTail (fun _ => l) f t‖ ≤ ‖f‖ / l.re := by
  unfold freeBackwardTail
  rw [norm_neg, ← integral_shift_tail _ t]
  have hi := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hl) 0).mul_const ‖f‖
  refine (norm_integral_le_of_norm_le hi ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simp only [add_sub_cancel_left]
    exact ((freeDiagonalEvolution (fun _ : Unit => l) u).le_opNorm _).trans
      (mul_le_mul (norm_freeDiagonalEvolution_le _ (fun _ => le_rfl) (le_of_lt hu))
        (f.norm_coe_le_norm _) (norm_nonneg _) (Real.exp_pos _).le)
  · rw [integral_mul_const,integral_exp_mul_Ioi (neg_neg_of_pos hl)]
    simp [div_eq_mul_inv,mul_comm]

private theorem plus {l : ℂ} (hl : 0 < l.re) (f : ℝ →ᵇ ℂ) :
    ∃ u : ℝ →ᵇ ℂ, ∀ t, HasDerivAt u (l*u t + f t) t := by
  let F : ℝ →ᵇ (Unit → ℂ) := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t _ => f t) (continuous_pi (fun _ => f.continuous)) ‖f‖
    (fun t => (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr (fun _ => f.norm_coe_le_norm t))
  let U := freeBackwardTail (fun _ : Unit => l) F
  have hd (t : ℝ) : HasDerivAt (fun s => U s ()) (l*U t ()+f t) t :=
    (hasDerivAt_pi.mp (hasDerivAt_freeBackwardTail hl (fun _ => l) (fun _ => le_rfl) F t)) ()
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ (continuous_iff_continuousAt.mpr
    (fun t => (hd t).continuousAt)) (‖F‖/l.re)
    (fun t => (norm_le_pi_norm (U t) ()).trans (backward_estimate hl F t)),hd⟩

private theorem reverse_time {l : ℂ} (u f : ℝ →ᵇ ℂ)
    (h : ∀ t, HasDerivAt u (l*u t+f t) t) (t : ℝ) :
    HasDerivAt (fun s : ℝ => u (-s)) ((-l)*u (-t) - f (-t)) t := by
  convert (h (-t)).scomp t (hasDerivAt_id' t).neg using 1
  simp [neg_mul, sub_eq_add_neg]

private def rev (f : ℝ →ᵇ ℂ) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t => f (-t))
    (f.continuous.comp continuous_neg) ‖f‖ (fun t => f.norm_coe_le_norm (-t))

theorem green_exists (l : ℂ) (hl : l.re ≠ 0) (f : ℝ →ᵇ ℂ) :
    ∃ u : ℝ →ᵇ ℂ, ∀ t, HasDerivAt u (l*u t+f t) t := by
  rcases lt_or_gt_of_ne hl with h | h
  · obtain ⟨v,hv⟩ := plus (show 0<(-l).re by simpa using h) (-rev f)
    refine ⟨rev v, fun t => ?_⟩
    have hd := reverse_time v (-rev f) hv t
    change HasDerivAt (rev v) (-(-l)*rev v t - -f (- -t)) t at hd
    simpa using hd
  exact plus h f

private theorem plus_bound {l : ℂ} (hl : 0 < l.re) (u f : ℝ →ᵇ ℂ)
    (h : ∀ t, HasDerivAt u (l*u t+f t) t) (t : ℝ) : ‖u t‖ ≤ ‖f‖ / l.re := by
  rw [bounded_solution_eq_backward_integral l hl u f (R:=t) (fun s _ => h s) le_rfl,
    norm_neg, ← integral_shift_tail _ t]
  refine (norm_integral_le_of_norm_le
    ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hl) 0).mul_const ‖f‖) ?_).trans ?_
  · filter_upwards with s
    simp only [add_sub_cancel_left,norm_mul,Complex.norm_exp,Complex.mul_re,
      Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (Real.exp_pos _).le
  · rw [integral_mul_const,integral_exp_mul_Ioi (neg_neg_of_pos hl)]
    simp [div_eq_mul_inv,mul_comm]

theorem green_bound {l : ℂ} {a : ℝ} (ha : 0<a) (hl : a ≤ |l.re|) (u f : ℝ →ᵇ ℂ)
    (h : ∀ t, HasDerivAt u (l*u t+f t) t) (t : ℝ) : ‖u t‖ ≤ ‖f‖ / a := by
  rcases le_total 0 l.re with hpos|hneg
  · rw [abs_of_nonneg hpos] at hl
    exact (plus_bound (ha.trans_le hl) u f h t).trans
      (div_le_div_of_nonneg_left (norm_nonneg _) ha hl)
  rw [abs_of_nonpos hneg] at hl
  have hd (s : ℝ) : HasDerivAt (rev u) ((-l)*rev u s + (-rev f) s) s := by
    rw [BoundedContinuousFunction.neg_apply,←sub_eq_add_neg]
    exact reverse_time u f h s
  have he := plus_bound (show 0<(-l).re from ha.trans_le hl) _ _ hd (-t)
  rw [norm_neg] at he
  have hn : ‖rev f‖ ≤ ‖f‖ := BoundedContinuousFunction.norm_le_of_nonempty.mpr
    (fun s => f.norm_coe_le_norm (-s))
  change ‖u (- -t)‖ ≤ _ at he
  rw [neg_neg] at he
  exact he.trans (div_le_div₀ (norm_nonneg _) hn ha hl)

end BourgadeHuang.EdgeCMS.Modes
