import BourgadeHuang.EdgeCMS.Basic
import BourgadeHuang.CMS.GaugeCommutators
import BourgadeHuang.CMS.DeformedSolutionSpace

/-! Section 8, Proposition 8.1 in unified charge notation. -/
noncomputable section
open scoped Topology
namespace BourgadeHuang.EdgeCMS
open CMS
variable {d : ℕ} {z : Point d} {f g : Point d → ℂ}
set_option maxHeartbeats 1200000

theorem bulk_sub (β : ℂ) (c : Fin d → ℂ) (i : Fin d)
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    deformedOperator β c i (f-g) z =
      deformedOperator β c i f z - deformedOperator β c i g z := by
  rw [show f-g=f+(-1:ℂ)•g by simp [sub_eq_add_neg],
    deformedOperator_add_analytic β c hf (hg.const_smul),
    deformedOperator_smul_analytic β c hg]
  ring

private def pot (c : Fin d → ℂ) (j : Fin d) (w : Point d) := c j^2*(w j+1)

private theorem pot_analytic (c : Fin d → ℂ) (j : Fin d) :
    AnalyticAt ℂ (pot c j) z :=
  analyticAt_const.mul ((analyticAt_coord z j).add analyticAt_const)

private theorem dp (c : Fin d → ℂ) (j k : Fin d) (x : Point d) :
    coordDeriv k (pot c j) x = if j = k then c j^2 else 0 := by
  have h := (((hasDerivAt_update_coord x k j).add_const (1:ℂ)).const_mul (c j^2)).deriv
  unfold coordDeriv pot
  simpa [mul_ite] using h

private theorem bulk_pot (β : ℂ) (c : Fin d → ℂ) (i j : Fin d) (hij : i≠j)
    (hf : AnalyticAt ℂ f z) :
    deformedOperator β c i (fun w => pot c j w * f w) z =
      pot c j z * deformedOperator β c i f z -
      (2/β)*(c i^2*c j^2*f z/(z i-z j)) := by
  have h1 : coordDeriv i (fun w => pot c j w * f w) =ᶠ[𝓝 z]
      fun w => pot c j w * coordDeriv i f w := by
    filter_upwards [hf.eventually_analyticAt] with w hw
    rw [coordDeriv_mul_analytic (pot_analytic c j) hw,dp,if_neg hij.symm,zero_mul,zero_add]
  have h2 : secondPartial i (fun w => pot c j w * f w) z =
      pot c j z * secondPartial i f z := by
    unfold secondPartial
    rw [coordDeriv_congr_nhds h1,coordDeriv_mul_analytic (pot_analytic c j)
      (analyticAt_coordDeriv hf i),dp,if_neg hij.symm,zero_mul,zero_add]
  have h (k : Fin d) :
      (c i*c k*coordDeriv i (fun w => pot c j w*f w) z -
        c i^2*coordDeriv k (fun w => pot c j w*f w) z)/(z i-z k) =
      pot c j z*((c i*c k*coordDeriv i f z - c i^2*coordDeriv k f z)/(z i-z k)) -
      (if j = k then c i^2*c j^2*f z/(z i-z j) else 0) := by
    rw [h1.eq_of_nhds,coordDeriv_mul_analytic (pot_analytic c j) hf,dp]
    by_cases he : j=k
    · subst k; rw [if_pos rfl,if_pos rfl]; ring
    · rw [if_neg he,if_neg he]; ring
  unfold deformedOperator
  simp only [h2,h,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_ite_eq,
    Finset.mem_erase,Finset.mem_univ,and_true,if_pos hij.symm]
  ring

theorem edgeOperator_commutator (β : ℂ) (c : Fin d → ℂ) (i j : Fin d)
    (hf : AnalyticAt ℂ f z) (hz : CollisionFree z) (hij : i≠j)
    (hβ : β≠0) (hc : ∀k,c k= -1 ∨ c k=β/2) :
    edgeOperator β c i (edgeOperator β c j f) z -
      edgeOperator β c j (edgeOperator β c i f) z =
      (4/β)/(z i-z j)^2*(c i^2*edgeOperator β c j f z-c j^2*edgeOperator β c i f z) := by
  have he (k : Fin d) : edgeOperator β c k f =
      deformedOperator β c k f - (fun w => pot c k w * f w) :=
    funext fun _ => edgeOperator_eq_bulk_sub _ _ _ _ _
  rw [edgeOperator_eq_bulk_sub,edgeOperator_eq_bulk_sub β c j (edgeOperator β c i f),
    he i,he j,bulk_sub (g:=fun w => pot c j w * f w) β c i (analyticAt_deformedOperator β c j hf hz)
      ((pot_analytic c j).mul hf),bulk_sub (g:=fun w => pot c i w * f w) β c j (analyticAt_deformedOperator β c i hf hz)
      ((pot_analytic c i).mul hf),bulk_pot β c i j hij hf,bulk_pot β c j i hij.symm hf]
  have hh := deformedOperator_commutator β c i j hf hz hij hβ hc
  simp only [Pi.sub_apply,pot]
  rw [show z j-z i = -(z i-z j) by ring, div_neg]
  have hg := hz.sub_ne_zero hij
  rw [sub_eq_iff_eq_add.mp hh]
  field_simp [hg,hβ]
  ring

end BourgadeHuang.EdgeCMS
