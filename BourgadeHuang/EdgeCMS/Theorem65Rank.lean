import BourgadeHuang.RationalChargeGeometry
import BourgadeHuang.EdgeCMS.RankFlat
import BourgadeHuang.EdgeCMS.FiniteJets
import Mathlib.Order.Filter.Germ.Basic

/-! Theorem 6.5(i). The space consists of germs of actual holomorphic
solutions. The square-free jet induces a linear isomorphism on that space. -/
noncomputable section
open scoped Topology
open Set Filter
namespace BourgadeHuang.EdgeCMS.Theorem65
open BourgadeHuang.CMS LocalRank
set_option maxHeartbeats 1400000
variable {d : ℕ} (β : ℂ) (c : Fin d → ℂ) (z : Point d)

def representatives : Submodule ℂ (Point d → ℂ) where
  carrier := {f | ∀ᶠ w in 𝓝 z, AnalyticAt ℂ f w ∧ ∀ i, edgeOperator β c i f w = 0}
  zero_mem' := Eventually.of_forall fun _ =>
    ⟨analyticAt_const,fun i => by simp [edgeOperator,secondPartial,coordDeriv]⟩
  add_mem' := by
    intro f g hf hg
    filter_upwards [hf,hg] with w hw kw
    refine ⟨hw.1.add kw.1,fun i => ?_⟩
    rw [edgeOperator_eq_bulk_sub,deformedOperator_add_analytic β c hw.1 kw.1,Pi.add_apply]
    have h1 := hw.2 i
    have h2 := kw.2 i
    rw [edgeOperator_eq_bulk_sub] at h1 h2
    linear_combination h1+h2
  smul_mem' := by
    intro a f hf
    filter_upwards [hf] with w hw
    refine ⟨hw.1.const_smul,fun i => ?_⟩
    rw [edgeOperator_eq_bulk_sub,deformedOperator_smul_analytic β c hw.1,Pi.smul_apply,smul_eq_mul]
    have h1 := hw.2 i
    rw [edgeOperator_eq_bulk_sub] at h1
    linear_combination a*h1

def germMap : representatives β c z →ₗ[ℂ] Germ (𝓝 z) ℂ where
  toFun f := ↑f.val
  map_add' _ _ := Germ.coe_add _ _
  map_smul' _ _ := Germ.coe_smul _ _

def solutionGerms : Submodule ℂ (Germ (𝓝 z) ℂ) := LinearMap.range (germMap β c z)

theorem local_solution (f : representatives β c z) :
    ∃ U : Set (Point d), IsOpen U ∧ z ∈ U ∧ AnalyticOnNhd ℂ f.val U ∧
      ∀ w ∈ U, ∀ i, edgeOperator β c i f.val w = 0 := by
  obtain ⟨U,hU,ho,hz⟩ := mem_nhds_iff.mp f.property
  exact ⟨U,ho,hz,fun _ hw => (hU hw).1,fun _ hw => (hU hw).2⟩

def jetMap : representatives β c z →ₗ[ℂ] Vec d where
  toFun f S := squareFreeDerivative S f.val z
  map_add' f g := by
    obtain ⟨U,ho,hz,hf,_⟩ := local_solution β c z f
    obtain ⟨V,ho',hz',hg,_⟩ := local_solution β c z g
    funext S
    exact wordDerivative_add S.toList (ho.inter ho')
      (hf.mono inter_subset_left) (hg.mono inter_subset_right) ⟨hz,hz'⟩
  map_smul' a f := by
    obtain ⟨U,ho,hz,hf,_⟩ := local_solution β c z f
    funext S
    exact wordDerivative_const_mul S.toList a ho hf hz

private theorem word_eq_coordinate {d : ℕ} (w : List (Fin d))
    {U : Set (Point d)} (hU : IsOpen U) (f : Point d → ℂ)
    (hf : AnalyticOnNhd ℂ f U) (z : Point d) (hz : z ∈ U) :
    wordDerivative w f z = coordinateJet w.length f z w.get := by
  induction w generalizing z with
  | nil => simp [wordDerivative, coordinateJet]
  | cons i w ih =>
    have heq : wordDerivative w f =ᶠ[𝓝 z]
        fun y => coordinateJet w.length f y w.get :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hz) ih
    rw [wordDerivative, coordDeriv_congr_nhds heq, coordDeriv_coordinateJet (hf z hz)]
    congr 1
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> rfl

theorem kernels (hz : CollisionFree z) :
    LinearMap.ker (germMap β c z) = LinearMap.ker (jetMap β c z) := by
  ext f
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  change (↑f.val : Germ (𝓝 z) ℂ) = ↑(0 : Point d → ℂ) ↔ _
  rw [Germ.coe_eq]
  constructor
  · intro h
    obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp h
    funext S
    have hzero (l : List (Fin d)) : wordDerivative l (0 : Point d → ℂ) = 0 := by
      induction l with
      | nil => rfl
      | cons i l ih => funext w; simp [wordDerivative,ih,coordDeriv]
    exact (wordDerivative_congr S.toList ho (show EqOn f.val 0 U from fun _ hw => hU hw) hu).trans
      (congrFun (hzero _) z)
  · intro he
    obtain ⟨V,hV,hv,hf,hsolve⟩ := local_solution β c z f
    let U := V ∩ Regular d
    have hU := hV.inter (regular_isOpen d)
    have hu : z ∈ U := ⟨hv,hz⟩
    have ha : AnalyticOnNhd ℂ f.val U := hf.mono inter_subset_left
    apply analytic_eventually_zero_of_coordinateJet (ha z hu)
    apply all_jets_zero_of_squareFree_edge β c hU (fun _ hw => hw.2) ha
      (fun w hw => hsolve w hw.1) hu
    intro n v hv'
    have hn : (List.ofFn v).Nodup := List.nodup_ofFn.mpr hv'
    have hw := wordDerivative_perm (List.toFinset_toList hn).symm hU ha hu
    have hs : squareFreeDerivative (List.ofFn v).toFinset f.val z = 0 := congrFun he _
    rw [word_eq_coordinate _ hU f.val ha z hu] at hw
    have hlen : (List.ofFn v).length = n := List.length_ofFn
    have heq : (List.ofFn v).get = fun k => v (Fin.cast hlen k) := by
      funext k
      exact List.get_ofFn v k
    rw [heq] at hw
    have hcast (m : ℕ) (e : m = n) :
        coordinateJet m f.val z (fun k => v (Fin.cast e k)) = coordinateJet n f.val z v := by
      subst m
      rfl
    rw [hcast _ hlen] at hw
    exact hw.trans hs

theorem jet_surjective (hβ : β ≠ 0) (hc : ∀ i, c i = -1 ∨ c i = β/2)
    (hz : CollisionFree z) : Function.Surjective (jetMap β c z) := by
  intro v
  let f := fun y => endpoint (RankData.general β c) z v y ∅
  obtain ⟨U,hU,hu,hf,hs,hj⟩ := prescribed_jet β c hβ hc hz v
  have hr : f ∈ representatives β c z := by
    filter_upwards [hU.mem_nhds hu] with w hw
    exact ⟨hf w hw,hs w hw⟩
  exact ⟨⟨f,hr⟩,funext hj⟩

def jetEquiv (hβ : β ≠ 0) (hc : ∀ i, c i = -1 ∨ c i = β/2)
    (hz : CollisionFree z) : solutionGerms β c z ≃ₗ[ℂ] Vec d :=
  (germMap β c z).quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq _ _ (kernels β c z hz)).trans
      ((jetMap β c z).quotKerEquivOfSurjective (jet_surjective β c z hβ hc hz)))

/-- Local rank on the entire collision-free locus, hence in particular
on the configuration space X from the article. -/
theorem local_rank (hβ : β ≠ 0) (hc : ∀ i, c i = -1 ∨ c i = β/2)
    (hz : CollisionFree z) : Module.finrank ℂ (solutionGerms β c z) = 2^d := by
  rw [(jetEquiv β c z hβ hc hz).finrank_eq]
  simp [Vec,J,Module.finrank_fintype_fun_eq_card,Fintype.card_finset]

end BourgadeHuang.EdgeCMS.Theorem65

namespace BourgadeHuang.EdgeCMS
open CMS RationalBulk

/-- Theorem 6.5(i), also valid off the specified half-planes.
The only local restriction on the base point is absence of collisions. -/
theorem theorem_6_5_i (n m : ℕ) (β : ℝ) (hβ : 0 < β)
    (z : Point (n+m)) (hz : CollisionFree z) :
    Module.finrank ℂ (Theorem65.solutionGerms (β:ℂ) (charges β n m) z) = 2^(n+m) :=
  Theorem65.local_rank _ _ _ (Complex.ofReal_ne_zero.mpr hβ.ne') (charges_physical β n m) hz

end BourgadeHuang.EdgeCMS
