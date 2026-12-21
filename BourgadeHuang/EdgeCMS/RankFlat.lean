import BourgadeHuang.EdgeCMS.RankRadial

/-! Vanishing of the error in the transverse equations.
The derivative of the variable radial vector contributes one extra term.
Multiplication by the ray parameter then gives zero initial data. -/
noncomputable section
open scoped Topology
open Set Filter
namespace BourgadeHuang.EdgeCMS.LocalRank
open BourgadeHuang.CMS
set_option maxHeartbeats 1800000
variable {d : ℕ}

theorem euler_error {ι : Type} [Fintype ι]
    (A : Fin d → Point d → Matrix ι ι ℂ) (G : Point d → ι → ℂ)
    (x : Point d) {U : Set (Point d)} (hU : IsOpen U)
    (hA : ∀i S T,AnalyticOnNhd ℂ (fun w=>A i w S T) U)
    (hG : ∀S,AnalyticOnNhd ℂ (fun w=>G w S) U)
    (hflat : ∀z∈U,∀i j S T,
      coordDeriv i (fun w=>A j w S T) z-coordDeriv j (fun w=>A i w S T) z+
      (∑V,A j z S V*A i z V T)-(∑V,A i z S V*A j z V T)=0)
    (hzero : ∀z∈U,∀S,(∑j,(z j-x j)*coordinateObstruction A G j S z)=0)
    (i : Fin d) (S : ι) {z : Point d} (hz : z∈U) :
    coordinateObstruction A G i S z +
      (∑j,(z j-x j)*coordDeriv j (coordinateObstruction A G i S) z)=
      ∑j,(z j-x j)*(∑T,A j z S T*coordinateObstruction A G i T z) := by
  have hH (j : Fin d) (T : ι) : AnalyticOnNhd ℂ (coordinateObstruction A G j T) U :=
    fun z hz=>analyticAt_coordinateObstruction A G (fun i S T=>hA i S T z hz) (fun S=>hG S z hz) j T
  have hd : (∑j,(z j-x j)*coordDeriv i (coordinateObstruction A G j S) z) =
      -coordinateObstruction A G i S z := by
    have he : (fun w=>∑j,(w j-x j)*coordinateObstruction A G j S w)=ᶠ[𝓝 z] (fun _=>0) :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hz) (fun w hw=>hzero w hw S)
    have hh := coordDeriv_congr_nhds he i
    have hc (j : Fin d) : AnalyticAt ℂ (fun w => w j-x j) z :=
      (analyticAt_coord z j).sub analyticAt_const
    have hc' (j : Fin d) : coordDeriv i (fun w => w j-x j) z = if j=i then 1 else 0 :=
      ((hasDerivAt_update_coord z i j).sub_const (x j)).deriv
    rw [coordDeriv_finset_sum_analytic Finset.univ (fun j w=>(w j-x j)*coordinateObstruction A G j S w)
      (fun j _=>(hc j).mul (hH j S z hz))] at hh
    simp only [coordDeriv_mul_analytic (hc _) (hH _ S z hz),hc',ite_mul,one_mul,zero_mul,
      Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
      show coordDeriv i (fun _ => 0) z = 0 by simp [coordDeriv]] at hh
    linear_combination hh
  have hm : (∑j,(z j-x j)*(∑T,A i z S T*coordinateObstruction A G j T z))=0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have he (T : ι) : (∑j,(z j-x j)*(A i z S T*coordinateObstruction A G j T z))=
        A i z S T*(∑j,(z j-x j)*coordinateObstruction A G j T z) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    simp only [he,hzero z hz,mul_zero,Finset.sum_const_zero]
  have hx := Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl
    (fun j _=>congrArg (fun b : ℂ=>(z j-x j)*b)
      (coordinateObstruction_cross A G (fun i S T=>hA i S T z hz)
        (fun S=>hG S z hz) (hflat z hz) i j S))
  rw [hx]
  simp only [mul_sub,mul_add]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,hd,hm]
  ring

/-- Every prescribed vector occurs as the square-free derivatives of an
actual holomorphic solution in a neighborhood of the given regular point. -/
theorem prescribed_jet (β : ℂ) (c : Fin d → ℂ)
    (hβ : β ≠ 0) (hc : ∀ i, c i = -1 ∨ c i = β/2)
    {z : Point d} (hz : CollisionFree z) (v : Vec d) :
    let f := fun y => endpoint (RankData.general β c) z v y ∅
    ∃ U : Set (Point d), IsOpen U ∧ z ∈ U ∧
      AnalyticOnNhd ℂ f U ∧ (∀ y ∈ U, ∀ i, edgeOperator β c i f y = 0) ∧
      ∀ S, squareFreeDerivative S f z = v S := by
  let D := RankData.general β c
  let F := endpoint D z v
  obtain ⟨r,hr,hinit,h⟩ := radial_exists D hz v
  let U := Metric.ball z r
  have hu : z ∈ U := Metric.mem_ball_self hr
  have hU : IsOpen U := Metric.isOpen_ball
  let A := mat D
  have hA (i : Fin d) (S T : J d) : AnalyticOnNhd ℂ (fun w=>A i w S T) U :=
    fun y hy => D.analyticAt_connection i S T (h y hy).1
  have hF (S : J d) : AnalyticOnNhd ℂ (fun w=>F w S) U :=
    fun y hy => analyticAt_pi_iff.mp (h y hy).2.1 S
  have hG : D.ConnectionSolutionOn F U := by
    refine ⟨hF,?_⟩
    intro y hy i S
    let H := coordinateObstruction A F i
    have hH (T : J d) : AnalyticOnNhd ℂ (H T) U :=
      fun w hw => analyticAt_coordinateObstruction A F
        (fun j B C => hA j B C w hw) (fun B => hF B w hw) i T
    let g (t : ℝ) (T : J d) := (t:ℂ) * H T (seg z y t)
    have hg : Travels D z y 0 g := by
      refine ⟨?_,by ext; simp [g],?_⟩
      · apply continuousOn_pi.mpr
        intro T
        exact Complex.continuous_ofReal.continuousOn.mul
          ((hH T).continuousOn.comp (continuous_seg z y).continuousOn (fun _ ht => seg_mem hy ht))
      intro t ht
      have hm := seg_mem hy (Ioo_subset_Icc_self ht)
      apply hasDerivAt_pi.mpr
      intro T
      have hd := (hasDerivAt_id' t).ofReal_comp.mul
        (hasDerivAt_comp_complexAffineRay z (y-z) (t:ℂ) (hH T _ hm)).comp_ofReal
      have he := euler_error A F z hU hA hF
        (fun w hw j k L M => RankData.general_connection_flat β c hβ hc j k L M (h w hw).1)
        (fun w hw => (h w hw).2.2.1) i T hm
      have hseg (j : Fin d) : seg z y t j-z j=(t:ℂ)*(y j-z j) := by simp [seg,complexAffineRay]
      simp only [hseg,mul_assoc,←Finset.mul_sum] at he
      convert hd using 1
      change vel D z y t (g t) T = (↑(1:ℝ):ℂ)*H T (seg z y t) +
        (t:ℂ)*∑j,(y j-z j)*coordDeriv j (H T) (seg z y t)
      rw [Complex.ofReal_one,one_mul,he]
      simp only [vel,g,H,A,mat,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    have he := congrFun ((h y hy).2.2.2 g hg) S
    simpa only [g,Complex.ofReal_one,one_mul,seg_one,Pi.zero_apply,H,A,mat,
      coordinateObstruction,sub_eq_zero] using he
  refine ⟨U,hU,hu,hF ∅,?_,?_⟩
  · intro w hw i
    rw [←RankData.operator_general]
    exact RankData.general_connectionSolution_operator β c hβ hc hU
      (fun _ hq => (h _ hq).1) hG w hw i
  · intro S
    rw [D.connectionSolution_squareFreeDerivative hU hG S hu]
    exact congrFun hinit S

end BourgadeHuang.EdgeCMS.LocalRank
