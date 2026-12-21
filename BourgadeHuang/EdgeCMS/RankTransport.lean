import BourgadeHuang.EdgeCMS.RankResolvent

/-! Construction and endpoint uniqueness of parallel transport. -/
noncomputable section
open scoped Topology BoundedContinuousFunction
open Set Filter MeasureTheory
namespace BourgadeHuang.EdgeCMS.LocalRank
open BourgadeHuang.CMS
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 100000
variable {d : ℕ} (D : RankData d) {z : Point d}

def vel (z y : Point d) (t : ℝ) (x : Vec d) (S : J d) : ℂ :=
  ∑ i, (y i-z i)*(∑ T, D.connection i (seg z y t) S T*x T)

theorem lift_vel {p : Point d} (hz : Visible z p) :
    ∃ A : Point d → (ℝ →ᵇ Mat d), AnalyticAt ℂ A p ∧
      ∀ᶠ y in 𝓝 p, ∀ t x, A y t x = vel D z y (clip t) x := by
  let f := fun (S T : J d) (y : Point d) (t : ℝ) =>
    ∑ i, (y i-z i)*D.connection i (seg z y (clip t)) S T
  have h (S T : J d) : ∃ F : Point d → (ℝ →ᵇ ℂ), AnalyticAt ℂ F p ∧
      ∀ᶠ y in 𝓝 p, ∀ t, F y t = f S T y t := by
    apply exists_analytic_bounded_sum
      (fun i (y : Point d) t => (y i-z i)*D.connection i (seg z y (clip t)) S T)
    intro i
    obtain ⟨F,hF,h⟩ := lift_row (D.connectionCoefficient i S T) hz
    refine ⟨fun y => (y i-z i) • F y,((analyticAt_coord p i).sub analyticAt_const).smul hF,?_⟩
    filter_upwards [h] with y hy
    intro t
    change (y i-z i)*F y t = _
    rw [hy,D.eval_connectionCoefficient]
  obtain ⟨A,hA,he⟩ := exists_analytic_complexMatrix_family f h
  refine ⟨A,hA,?_⟩
  filter_upwards [he] with y hy
  intro t x
  funext S
  rw [hy]
  simp only [f,vel,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

def Travels (z y : Point d) (v : Vec d) (g : ℝ → Vec d) : Prop :=
  ContinuousOn g (Icc 0 1) ∧ g 0 = v ∧
    ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt g (vel D z y t (g t)) t


section Units
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
omit [CompleteSpace E] in
theorem fixed_eq {A : E →L[ℂ] E} (hu : IsUnit (1-A)) (b : E) :
    b+A (affineFixedPoint A b)=affineFixedPoint A b := by
  have hh := congrArg (fun L : E →L[ℂ] E => L b) (Ring.mul_inverse_cancel (1-A) hu)
  change affineFixedPoint A b-A (affineFixedPoint A b)=b at hh
  exact (sub_eq_iff_eq_add.mp hh).symm

omit [CompleteSpace E] in
theorem fixed_unique {A : E →L[ℂ] E} (hu : IsUnit (1-A)) (b v : E)
    (hv : b+A v=v) : v=affineFixedPoint A b := by
  have hh := congrArg (fun L : E →L[ℂ] E => L v) (Ring.inverse_mul_cancel (1-A) hu)
  have he : (1-A) v=b := by change v-A v=b; exact sub_eq_iff_eq_add.mpr hv.symm
  change Ring.inverse (1-A) ((1-A) v)=v at hh
  rw [he] at hh
  exact hh.symm

/-- No differentiability of a selected fixed point is assumed: the unique
point equals an explicitly analytic inverse-operator expression. -/
theorem analytic_fixed {A : P → E →L[ℂ] E} {b : P → E} {x : P}
    (hA : AnalyticAt ℂ A x) (hb : AnalyticAt ℂ b x) (hu : IsUnit (1-A x)) :
    AnalyticAt ℂ (fun y => affineFixedPoint (A y) (b y)) x := by
  have hi : AnalyticAt ℂ Ring.inverse (1-A x) := by
    simpa only [hu.unit_spec] using analyticAt_inverse (𝕜 := ℂ) hu.unit
  have hI := hi.comp (f := fun y => (1 : E →L[ℂ] E)-A y) (analyticAt_const.sub hA)
  exact ((ContinuousLinearMap.id ℂ (E →L[ℂ] E)).analyticAt_bilinear _).comp₂ hI hb
end Units

def endpoint (z : Point d) (v : Vec d) (y : Point d) : Vec d := by
  classical
  exact if h : ∃ g, Travels D z y v g then h.choose 1 else 0

theorem transport_near {p : Point d} (hz : Visible z p) (v : Vec d) :
    ∃ F : Point d → Vec d, AnalyticAt ℂ F p ∧ ∀ᶠ y in 𝓝 p,
      (∃ g, Travels D z y v g) ∧
      (∀ g, Travels D z y v g → g 1 = F y) ∧
      ∀ g, Travels D z y 0 g → g 1 = 0 := by
  obtain ⟨A,hA,h⟩ := lift_vel D hz
  let P := fun y => picard (A y)
  have hp : AnalyticAt ℂ P p :=
    analyticAt_clm_comp analyticAt_const (analyticAt_complexBoundedCoefficientOperator hA)
  let b := BoundedContinuousFunction.const ℝ v
  let Y (y : Point d) := affineFixedPoint (P y) b
  let F (y : Point d) := Y y 1
  have hy : AnalyticAt ℂ Y p := analytic_fixed hp analyticAt_const (picard_unit _)
  have hf : AnalyticAt ℂ F p :=
    ((BoundedContinuousFunction.evalCLM ℂ (1:ℝ) : Curve d →L[ℂ] Vec d).analyticAt _).comp hy
  refine ⟨F,hf,?_⟩
  filter_upwards [h] with y hvel
  have hsmall : IsUnit (1-P y) := picard_unit (A y)
  have hfix := fixed_eq hsmall b
  have hY : Y y = b + prim (complexBoundedCoefficientOperator (A y) (Y y)) := hfix.symm
  have hEnd (w : Vec d) (g : ℝ → Vec d) (hg : Travels D z y w g) :
      g 1 = affineFixedPoint (P y) (BoundedContinuousFunction.const ℝ w) 1 := by
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.1
    let G : Curve d := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t => g (clip t)) (hg.1.comp_continuous clip_cont clip_mem) C (fun t => hC _ (clip_mem t))
    have he : BoundedContinuousFunction.const ℝ w + P y G = G := by
      apply BoundedContinuousFunction.ext
      intro t
      let q := complexBoundedCoefficientOperator (A y) G
      change w + prim q t = g (clip t)
      rw [prim_val, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (f:=g) (clip_mem t).1 (hg.1.mono (Icc_subset_Icc_right (clip_mem t).2)) _
        (q.continuous.intervalIntegrable _ _),hg.2.1,add_sub_cancel]
      intro s hs
      have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨hs.1, hs.2.trans_le (clip_mem t).2⟩
      change HasDerivAt g (A y s (g (clip s))) s
      rw [hvel,clip_eq (Ioo_subset_Icc_self hs')]
      exact hg.2.2 s hs'
    rw [← fixed_unique hsmall _ G he]
    change g 1 = g (clip 1)
    rw [clip_eq (right_mem_Icc.mpr zero_le_one)]
  refine ⟨⟨Y y,(Y y).continuous.continuousOn,?_,?_⟩,hEnd v,?_⟩
  · rw [hY,BoundedContinuousFunction.add_apply,prim_val,clip_eq (left_mem_Icc.mpr zero_le_one),
      intervalIntegral.integral_same,add_zero]
    rfl
  · intro t ht
    have hh := (hasDerivAt_const t v).add
      (prim_deriv (complexBoundedCoefficientOperator (A y) (Y y)) ht)
    rw [zero_add,complexBoundedCoefficientOperator_apply,hvel,clip_eq (Ioo_subset_Icc_self ht)] at hh
    exact hh.congr_of_eventuallyEq (Eventually.of_forall fun u =>
      congrArg (fun a : Curve d => a u) hY)
  · intro g hg
    rw [hEnd _ g hg]
    change affineFixedPoint (P y) (0 : Curve d) 1 = 0
    simp [affineFixedPoint]


theorem transport {p : Point d} (hz : Visible z p) (v : Vec d) :
    AnalyticAt ℂ (endpoint D z v) p ∧ (∃ g, Travels D z p v g) ∧
      (∀ g, Travels D z p v g → g 1 = endpoint D z v p) ∧
      ∀ g, Travels D z p 0 g → g 1 = 0 := by
  obtain ⟨F,hF,h⟩ := transport_near D hz v
  have he : endpoint D z v =ᶠ[𝓝 p] F := by
    filter_upwards [h] with y hy
    unfold endpoint
    rw [dif_pos hy.1]
    exact hy.2.1 _ hy.1.choose_spec
  rw [he.eq_of_nhds]
  exact ⟨hF.congr he.symm,h.self_of_nhds⟩

end BourgadeHuang.EdgeCMS.LocalRank
