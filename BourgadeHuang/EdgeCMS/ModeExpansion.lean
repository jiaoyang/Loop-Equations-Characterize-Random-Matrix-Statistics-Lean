import Mathlib.Analysis.ODE.Gronwall
import BourgadeHuang.EdgeCMS.ModeColumns
import BourgadeHuang.EdgeCMS.RadialBlocks

/-! Radial version of the sectorial expansion and coefficient selection.
Each column is a solution with a separate exponential growth band.
The inverse bound rules out cancellations among growing modes. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace BourgadeHuang.EdgeCMS.Modes
open CMS
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {I : Type} [Fintype I] [DecidableEq I]

def amp (l : ℂ) (p : BC) (t : ℝ) : ℂ :=
  Complex.exp (∫ s in (0:ℝ)..t, l+p s)

theorem amp_deriv (l : ℂ) (p : BC) (t : ℝ) :
    HasDerivAt (amp l p) (amp l p t * (l+p t)) t := by
  have hc := continuous_const (y:=l) |>.add p.continuous
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume _) hc.continuousAt).cexp

theorem amp_bounds (l : ℂ) (p : BC) {b t : ℝ} (hp : ‖p‖ ≤ b) (ht : 0≤t) :
    Real.exp ((l.re-b)*t) ≤ ‖amp l p t‖ ∧ ‖amp l p t‖ ≤ Real.exp ((l.re+b)*t) := by
  have hc := (continuous_const (y:=l)).add p.continuous
  have h := Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable (μ:=volume) 0 t)
  change (∫ s in (0:ℝ)..t, (l+p s).re) = (∫ s in (0:ℝ)..t, l+p s).re at h
  have hle (s : ℝ) := abs_le.mp ((Complex.abs_re_le_norm (p s)).trans
    ((p.norm_coe_le_norm s).trans hp))
  rw [amp,Complex.norm_exp,←h,Real.exp_le_exp,Real.exp_le_exp]
  constructor
  · have hh := intervalIntegral.integral_mono_on ht (intervalIntegrable_const (c:=l.re-b))
      ((show Continuous (fun s => (l+p s).re) from Complex.continuous_re.comp hc).intervalIntegrable (μ:=volume) 0 t) (fun s _ => by simp only [Complex.add_re]; linarith [hle s])
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul,mul_comm] using hh
  · have hh := intervalIntegral.integral_mono_on ht ((show Continuous (fun s => (l+p s).re) from Complex.continuous_re.comp hc).intervalIntegrable (μ:=volume) 0 t)
      (intervalIntegrable_const (c:=l.re+b)) (fun s _ => by simp only [Complex.add_re]; linarith [hle s])
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul,mul_comm] using hh

def mix (U : I → I → BC) (t : ℝ) : (I → ℂ) →ₗ[ℂ] (I → ℂ) :=
  (finiteComplexMatrix (fun i j => U j i t)).toLinearMap

theorem mix_apply (U : I → I → BC) (t : ℝ) (x : I → ℂ) (i : I) :
    mix U t x i = ∑ j, U j i t * x j := finiteComplexMatrix_apply _ _ _

theorem mix_lower {ε : ℝ} (hε : 0 < ε) (hc : Fintype.card I * ε ≤ (1/2:ℝ))
    (U : I → I → BC) (hu : ∀ j, ‖U j-unitCol j‖ ≤ ε) (t : ℝ) (x : I → ℂ) :
    ‖x‖ ≤ 2*‖mix U t x‖ := by
  have hh : ‖mix U t x - x‖ ≤ (1/2:ℝ)*‖x‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    have he : (mix U t x-x) i = ∑ j, (U j-unitCol j) i t * x j := by
      simp only [Pi.sub_apply, mix_apply, BoundedContinuousFunction.sub_apply, sub_mul, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp [unitCol]
      · intro j _ hji; simp [unitCol,Ne.symm hji]
      · simp
    rw [he]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j : I, ε*‖x‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul]
        exact mul_le_mul (((((U j-unitCol j) i).norm_coe_le_norm t).trans
          (norm_le_pi_norm _ _)).trans (hu j)) (norm_le_pi_norm _ _) (norm_nonneg _) hε.le
      _ ≤ _ := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←mul_assoc]
        exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  linarith [norm_sub_norm_le x (mix U t x),norm_sub_rev (mix U t x) x]

/-- A column for every index. The rates are those of the diagonal after
removing the common physical phase. -/
structure Frame (L : I → ℂ) (P : I → I → BC) (a : ℝ) where
  U : I → I → BC
  p : I → BC
  diag : ∀ j, U j j = 1
  small : ∀ j, ‖p j‖ ≤ a/4
  lower : ∀ t x, ‖x‖ ≤ 2*‖mix U t x‖
  ode : ∀ j i t, HasDerivAt (fun r => U j i r * amp (L j) (p j) r)
    (L i * (U j i t * amp (L j) (p j) t) +
      ∑ k, P i k t * (U j k t * amp (L j) (p j) t)) t

theorem frame_exists {a b ε : ℝ} (ha : 0<a) (hb : 0≤b) (he : 0<ε) (he1 : ε≤1)
    (hc : Fintype.card I * ε ≤ (1/2:ℝ)) (hsmall : 10*b ≤ a*ε)
    (L : I → ℂ) (hL : ∀ i j, i ≠ j → a ≤ |(L i - L j).re|)
    (P : I → I → BC) (hp : ∀ i, ∑ k, ‖P i k‖ ≤ b) :
    Nonempty (Frame L P a) := by
  choose U hdiag hU hP hd using columns ha hb he he1 hsmall L hL P hp
  refine ⟨U, fun j => act P (U j) j,hdiag,fun j => (hP j).trans (by nlinarith),
    mix_lower he hc U hU, ?_⟩
  intro j i t
  convert (hd j i t).mul (amp_deriv (L j) (act P (U j) j) t) using 1
  simp only [act,BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.mul_apply,
    ←mul_assoc,←Finset.sum_mul]
  ring

variable {a : ℝ} {L : I → ℂ} {P : I → I → BC}
namespace Frame
variable (B : Frame L P a)

def synthesis (t : ℝ) : (I → ℂ) →ₗ[ℂ] (I → ℂ) :=
  (mix B.U t).comp (complexDiagonalOperator (fun j => amp (L j) (B.p j) t)).toLinearMap

theorem eval (t : ℝ) (c : I → ℂ) (i : I) :
    B.synthesis t c i = ∑ j, B.U j i t * amp (L j) (B.p j) t * c j := by
  simp [synthesis,mix_apply, mul_assoc]

theorem recover (t : ℝ) (c : I → ℂ) (j : I) :
    ‖amp (L j) (B.p j) t‖ * ‖c j‖ ≤ 2*‖B.synthesis t c‖ := by
  rw [←norm_mul]
  exact (norm_le_pi_norm (fun k => amp (L k) (B.p k) t * c k) j).trans (B.lower t _)

theorem bijective (t : ℝ) : Function.Bijective (B.synthesis t) := by
  have hinj : Function.Injective (B.synthesis t) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    funext j
    have hh := B.recover t c j
    rw [hc,norm_zero,mul_zero] at hh
    have hpos := norm_pos_iff.mpr (show amp (L j) (B.p j) t ≠ 0 from Complex.exp_ne_zero _)
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hh hpos)
  exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩

def gen (L : I → ℂ) (P : I → I → BC) (t : ℝ) : (I → ℂ) →L[ℂ] (I → ℂ) :=
  complexDiagonalOperator L + finiteComplexMatrix (fun i j => P i j t)

theorem solves (c : I → ℂ) (t : ℝ) :
    HasDerivAt (fun r => B.synthesis r c) (gen L P t (B.synthesis t c)) t := by
  apply hasDerivAt_pi.mpr
  intro i
  simp only [eval,gen,ContinuousLinearMap.add_apply,Pi.add_apply,
    complexDiagonalOperator_apply,finiteComplexMatrix_apply]
  convert HasDerivAt.sum (u:=Finset.univ)
    (fun j _ => (B.ode j i t).mul_const (c j)) using 1
  simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm (f:=fun j k => P i k t * (B.U j k t * (amp (L j) (B.p j) t * c j)))]

/-- Every solution has one constant coefficient vector valid along the entire ray. -/
theorem expansion {R b : ℝ} (hb : 0≤b) (hp : ∀ i, ∑ k, ‖P i k‖ ≤ b)
    (Y : ℝ → I → ℂ) (hY : ∀ t>R, HasDerivAt Y (gen L P t (Y t)) t) :
    ∃! c, ∀ t>R, Y t = B.synthesis t c := by
  have hnorm (t : ℝ) : ‖gen L P t‖ ≤ ‖complexDiagonalOperator L‖ + b := by
    apply (norm_add_le _ _).trans
    apply add_le_add le_rfl
    apply ContinuousLinearMap.opNorm_le_bound _ hb
    intro x
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    rw [finiteComplexMatrix_apply]
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (hp i) (norm_nonneg x)))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k _
    rw [norm_mul]
    exact mul_le_mul ((P i k).norm_coe_le_norm t) (norm_le_pi_norm _ _) (norm_nonneg _) (norm_nonneg _)
  have ht₀ : R < R+1 := by linarith
  obtain ⟨c,hc⟩ := (B.bijective (R+1)).2 (Y (R+1))
  refine ⟨c,?_,fun d hd => (B.bijective (R+1)).1 ((hd _ ht₀).symm.trans hc.symm)⟩
  intro t ht
  let K : NNReal := ⟨‖complexDiagonalOperator L‖+b,by positivity⟩
  let u := max t (R+1) + 1
  have hu : t < u := by unfold u; linarith [le_max_left t (R+1)]
  have hu' : R+1 < u := by unfold u; linarith [le_max_right t (R+1)]
  exact ODE_solution_unique_of_mem_Ioo (s:=fun _ => Set.univ)
    (v:=fun s => gen L P s) (K:=K) (f:=Y) (g:=fun s => B.synthesis s c)
    (fun s _ => ((gen L P s).lipschitz.weaken (show ‖gen L P s‖₊ ≤ K from hnorm s)).lipschitzOnWith)
    (show R+1 ∈ Ioo R u from ⟨ht₀,hu'⟩)
    (fun s hs => ⟨hY s hs.1,trivial⟩) (fun s _ => ⟨B.solves c s,trivial⟩)
    hc.symm ⟨ht,hu⟩

/-- A bounded solution cannot contain any growing branch. -/
theorem eliminate {R M : ℝ} (c : I → ℂ)
    (hb : ∀ t>R, ‖B.synthesis t c‖ ≤ M) (j : I) (hj : a/4 < (L j).re) :
    c j = 0 := by
  by_contra h
  have hc := norm_pos_iff.mpr h
  have hg := sub_pos.mpr hj
  obtain ⟨t,ht,ht',ht''⟩ := ((eventually_gt_atTop R).and
    ((eventually_gt_atTop (0:ℝ)).and
      (eventually_gt_atTop (2*M/‖c j‖/((L j).re-a/4))))).exists
  have hh := (div_lt_iff₀ hc).mp ((div_lt_iff₀ hg).mp ht'')
  have he := (Real.add_one_le_exp _).trans
    (amp_bounds (L j) (B.p j) (B.small j) ht'.le).1
  exact (not_lt.mpr ((B.recover t c j).trans (by linarith [hb t ht]))) (hh.trans_le
    (mul_le_mul_of_nonneg_right (by linarith) hc.le))

end Frame
end BourgadeHuang.EdgeCMS.Modes
