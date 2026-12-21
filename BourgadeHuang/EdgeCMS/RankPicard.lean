import BourgadeHuang.EdgeCMS.RankCurvature
import BourgadeHuang.CMS.SectorialComplexOperators
import BourgadeHuang.CMS.AnalyticCoupledVolterra
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Analytic dependence of the initial value problem along short line
segments on the entire complex endpoint, in the uniform norm. -/
noncomputable section
open scoped Topology BoundedContinuousFunction
open Set Filter MeasureTheory
namespace BourgadeHuang.EdgeCMS.LocalRank
open BourgadeHuang.CMS
set_option maxHeartbeats 1500000

def clip (t : ℝ) := min 1 (max 0 t)
theorem clip_mem (t : ℝ) : clip t ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩
theorem clip_eq {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : clip t = t := by
  simp [clip,max_eq_right ht.1,min_eq_right ht.2]
@[fun_prop] theorem clip_cont : Continuous clip := by unfold clip; fun_prop

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
def integ (f : ℝ →ᵇ E) (t : ℝ) := ∫ u in (0:ℝ)..clip t, f u

omit [CompleteSpace E] in
theorem integ_bound (f : ℝ →ᵇ E) (t : ℝ) : ‖integ f t‖ ≤ ‖f‖ := by
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (fun u _ => f.norm_coe_le_norm u)).trans
  rw [sub_zero,abs_of_nonneg (clip_mem t).1]
  exact mul_le_of_le_one_right (norm_nonneg _) (clip_mem t).2

def primBC (f : ℝ →ᵇ E) : ℝ →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup (integ f)
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ:=volume) (a₀:=0) (f:=fun (_ : ℝ) (u : ℝ) => f u)
      (f.continuous.comp continuous_snd) clip_cont) _ (integ_bound f)

def prim : (ℝ →ᵇ E) →L[ℂ] (ℝ →ᵇ E) :=
  LinearMap.mkContinuous
    ({ toFun := primBC
       map_add' := by
         intro f g
         ext t
         exact intervalIntegral.integral_add (f.continuous.intervalIntegrable _ _)
           (g.continuous.intervalIntegrable _ _)
       map_smul' := by
         intro c f
         ext t
         exact intervalIntegral.integral_smul c _ } : (ℝ →ᵇ E) →ₗ[ℂ] (ℝ →ᵇ E))
    1 (fun f => by rw [one_mul]; exact BoundedContinuousFunction.norm_le_of_nonempty.mpr (integ_bound f))

omit [CompleteSpace E] in
theorem prim_val (f : ℝ →ᵇ E) (t : ℝ) :
    prim f t = ∫ u in (0:ℝ)..clip t, f u := rfl

theorem prim_deriv (f : ℝ →ᵇ E) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun u => prim f u) (f t) t := by
  apply (intervalIntegral.integral_hasDerivAt_right (f.continuous.intervalIntegrable 0 t)
    (f.continuous.stronglyMeasurableAtFilter volume _) f.continuous.continuousAt).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  rw [prim_val,clip_eq (Ioo_subset_Icc_self hu)]
end

variable {d : ℕ}
abbrev J (d : ℕ) := Finset (Fin d)
abbrev Vec (d : ℕ) := J d → ℂ
abbrev Curve (d : ℕ) := ℝ →ᵇ Vec d
abbrev Mat (d : ℕ) := Vec d →L[ℂ] Vec d

def seg (z y : Point d) (t : ℝ) := complexAffineRay z (y-z) t
def clock : ℝ →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
  (fun t => (clip t:ℂ)) (by fun_prop) 1 (fun t => by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (clip_mem t).1]
    exact (clip_mem t).2)

theorem segment_regular {z : Point d} (hz : CollisionFree z) :
    ∀ᶠ y in 𝓝 z, ∀ t, CollisionFree (seg z y (clip t)) := by
  obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp (regular_isOpen d) z hz
  filter_upwards [Metric.ball_mem_nhds z hr] with y hy
  intro t
  apply h
  rw [Metric.mem_ball,dist_eq_norm]
  have he : seg z y (clip t) - z = (clip t:ℂ) • (y-z) := by
    funext i
    simp [seg,complexAffineRay]
  rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (clip_mem t).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (clip_mem t).2).trans_lt
    (by simpa [Metric.mem_ball,dist_eq_norm] using hy)


def Visible (z p : Point d) := ∀ t ∈ Icc (0:ℝ) 1, CollisionFree (seg z p t)

theorem coord_lift (z p : Point d) (i : Fin d) :
    AnalyticAt ℂ (fun y : Point d => BoundedContinuousFunction.const ℝ (z i) + (y i-z i) • clock) p :=
  analyticAt_const.add (((analyticAt_coord p i).sub analyticAt_const).smul analyticAt_const)

theorem lift_row (e : RowExpr d) {z p : Point d} (hz : Visible z p) :
    ∃ F : Point d → (ℝ →ᵇ ℂ), AnalyticAt ℂ F p ∧
      ∀ᶠ y in 𝓝 p, ∀ t, F y t = e.eval (seg z y (clip t)) := by
  induction e with
  | const c => exact ⟨fun _ => BoundedContinuousFunction.const _ c,analyticAt_const,
      Eventually.of_forall fun _ _ => rfl⟩
  | coord i =>
    refine ⟨fun y => BoundedContinuousFunction.const _ (z i) + (y i-z i) • clock,
      coord_lift z p i,
      Eventually.of_forall fun y t => ?_⟩
    change z i+(y i-z i)*(clip t:ℂ)=z i+(clip t:ℂ)*(y i-z i)
    ring

  | inverse i j h =>
    let G (k : Fin d) (y : Point d) := BoundedContinuousFunction.const ℝ (z k) + (y k-z k) • clock
    let H (y : Point d) := G i y - G j y
    have he (y : Point d) (t : ℝ) : H y t = seg z y (clip t) i - seg z y (clip t) j := by
      change z i+(y i-z i)*(clip t:ℂ)-(z j+(y j-z j)*(clip t:ℂ)) = _
      simp only [seg,complexAffineRay,Pi.sub_apply]
      ring
    have hh : AnalyticAt ℂ H p := (coord_lift z p i).sub (coord_lift z p j)
    have hu : IsUnit (H p) := by
      let b (t : ℝ) := (seg z p t i - seg z p t j)⁻¹
      have hb : ContinuousOn b (Icc 0 1) := by
        apply ContinuousOn.inv₀
        · unfold seg complexAffineRay
          fun_prop
        · exact fun t ht => (hz t ht).sub_ne_zero h
      obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
      let K : ℝ →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
        (fun t => b (clip t)) (hb.comp_continuous clip_cont clip_mem) C (fun t => hC _ (clip_mem t))
      have hK : H p*K=1 := by
        apply BoundedContinuousFunction.ext
        intro t
        rw [BoundedContinuousFunction.mul_apply,he]
        exact mul_inv_cancel₀ ((hz _ (clip_mem t)).sub_ne_zero h)
      exact ⟨⟨H p,K,hK,(mul_comm _ _).trans hK⟩,rfl⟩
    have hi : AnalyticAt ℂ Ring.inverse (H p) := by
      simpa only [hu.unit_spec] using analyticAt_inverse (𝕜:=ℂ) hu.unit
    refine ⟨_,hi.comp hh,?_⟩
    filter_upwards [hh.continuousAt.eventually (Units.isOpen.mem_nhds hu)] with y hy
    intro t
    change Ring.inverse (H y) t = _
    rw [bounded_inverse_apply hy,he]
    rfl
  | add e f he hf =>
    obtain ⟨F,hF,h⟩ := he
    obtain ⟨G,hG,k⟩ := hf
    refine ⟨_,hF.add hG,?_⟩
    filter_upwards [h,k] with y hy ky
    intro t
    exact congrArg₂ (·+·) (hy t) (ky t)
  | mul e f he hf =>
    obtain ⟨F,hF,h⟩ := he
    obtain ⟨G,hG,k⟩ := hf
    refine ⟨_,hF.mul hG,?_⟩
    filter_upwards [h,k] with y hy ky
    intro t
    exact congrArg₂ (·*·) (hy t) (ky t)

end BourgadeHuang.EdgeCMS.LocalRank
