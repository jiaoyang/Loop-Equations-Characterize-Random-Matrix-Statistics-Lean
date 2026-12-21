import BourgadeHuang.EdgeCMS.BranchSelection
import BourgadeHuang.RationalEdge.ChargedSectorialSolution

/-! Expand the normalized jets in all signed radial modes. Boundedness
eliminates every nonphysical coefficient. Diagonal normalization of a
probability law ensures the surviving reference coefficient is nonzero. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Set Filter
namespace BourgadeHuang.RationalEdge
open RationalBulk EdgeCMS CMS
set_option maxHeartbeats 1000000

theorem expectedChargedObservable_local_proportionality {n m : ℕ}
    (μ ν : ProbabilityMeasure AnchoredCountingState) (β : ℝ) (hβ : 0<β)
    (hμ : ExactHierarchy (μ : Measure AnchoredCountingState) β)
    (hν : ExactHierarchy (ν : Measure AnchoredCountingState) β)
    {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (heμ : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2))
      (μ : Measure AnchoredCountingState))
    (heν : Integrable (fun s : AnchoredCountingState=>Real.exp (b*‖s.val.2‖^2))
      (ν : Measure AnchoredCountingState))
    (hd : 0<n+m) (theta : Fin n→Bool) (eta : Fin m→Bool)
    (hn : (n:ℝ)=(m:ℝ)*β/2)
    (hbal : β*(signCount eta true:ℝ)=2*(signCount theta true:ℝ)) :
    ∃(c : ℂ)(z : Point (n+m)), z∈denominatorDomain n eta ∧
      expectedChargedObservable (μ : Measure AnchoredCountingState) (charges β n m)
        (blockAnchors theta eta) =ᶠ[𝓝 z]
      fun w => c*expectedChargedObservable (ν : Measure AnchoredCountingState) (charges β n m)
        (blockAnchors theta eta) w := by
  let c := charges β n m
  let upper := Fin.append theta eta
  have hβC : (β:ℂ)≠0 := by exact_mod_cast hβ.ne'
  let D := physicalComparisonData (β:ℂ) c hβC upper
  let Gμ := physicalNormalizedObservable (μ : Measure AnchoredCountingState) (β:ℂ) c upper
  let Gν := physicalNormalizedObservable (ν : Measure AnchoredCountingState) (β:ℂ) c upper
  have hGμ : D.IsSolution Gμ := physicalNormalizedObservable_isSolution
    (μ : Measure AnchoredCountingState) β hβ hμ ha heμ theta eta hn hbal
  have hGν : D.IsSolution Gν := physicalNormalizedObservable_isSolution
    (ν : Measure AnchoredCountingState) β hβ hν hb heν theta eta hn hbal
  obtain ⟨y,hy,α,_,hsep,B,_⟩ := physical_radial_basis (β:ℂ) c hβC upper
    (chargedPhysicalOpenCone_nonempty hβ theta eta)
  have hy' : y∈physicalChamberSet c upper := hy
  have hc : ∀i,c i= -1 ∨ c i=(β:ℂ)/2 := charges_physical β n m
  have hz : ∑i,c i=0 := charges_sum_zero hn
  have hs : ∑i,c i*signValue (upper i)=0 := charges_signed_sum_zero theta eta hn hbal
  obtain ⟨Uμ,Cμ,hUμ,hCμ,hsubμ,hboundμ⟩ :=
    physicalNormalizedObservable_local_dilation_bound (μ : Measure AnchoredCountingState)
      β hβ.ne' hμ ha heμ hd c upper hc hz hs hy'
  obtain ⟨Uν,Cν,hUν,hCν,hsubν,hboundν⟩ :=
    physicalNormalizedObservable_local_dilation_bound (ν : Measure AnchoredCountingState)
      β hβ.ne' hν hb heν hd c upper hc hz hs hy'
  have hgap := physicalComparisonData_coordinate_gap (β:ℂ) c hβC upper hy'
  obtain ⟨kμ,hkμ⟩ := D.physical_mode_only hy hgap hsep B hGμ hUμ
    (M:=Cμ) (fun t ht w hw => hboundμ w hw t ht)
  obtain ⟨kν,hkν⟩ := D.physical_mode_only hy hgap hsep B hGν hUν
    (M:=Cν) (fun t ht w hw => hboundν w hw t ht)
  let R := B.R + 1
  have hBR : B.R < R := lt_add_one _
  have hRp := zero_lt_one.trans (B.large.trans hBR)
  have hyp : (R:ℂ)•y∈physicalChamberSet c upper :=
    (physicalOpenCone c upper).scale_mem hRp hy'
  have hne : kν ≠ 0 := by
    intro h
    apply physicalNormalizedObservable_not_eventually_zero ν β hb heν theta eta hyp
      (chargedPhysicalChamber_inverse_denominatorDomain hyp)
    have he := hkν R hBR
    rw [h,zero_smul] at he
    apply EdgeCMS.SectorialData.locally_zero_of_squareFree hGν hyp
    intro S
    exact (mul_eq_zero.mp (congrFun he S)).resolve_left
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hRp.ne'))
  let A := kμ/kν
  have hprop : Gμ =ᶠ[𝓝 ((R:ℂ)•y)] fun w=>A*Gν w := by
    apply D.germ_proportional_of_rayJet hy hGμ hGν hRp
    rw [hkμ R hBR,hkν R hBR,smul_smul,div_mul_cancel₀ _ hne]
  refine ⟨A,airyInverseCoordinates ((R:ℂ)•y),
    chargedPhysicalChamber_inverse_denominatorDomain hyp,?_⟩
  exact charged_block_germ_proportional_of_normalized
    (μ : Measure AnchoredCountingState) (ν : Measure AnchoredCountingState)
    β theta eta A hyp hprop

end BourgadeHuang.RationalEdge
