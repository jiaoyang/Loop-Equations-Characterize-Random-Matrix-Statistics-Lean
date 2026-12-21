import BourgadeHuang.EdgeCMS.Theorem65Rank
import BourgadeHuang.EdgeCMS.Theorem65Bounds

/-! Global holomorphic solutions on convex regular domains and a basis
on each ordered sector. Here the signs specify data at a finite point.
Selecting the Airy asymptotic normalization is a separate problem. -/
noncomputable section
open scoped Topology
open Set Filter
namespace BourgadeHuang.EdgeCMS.Theorem65
open BourgadeHuang.CMS LocalRank
set_option maxHeartbeats 1600000
variable {d : ℕ}

def Solves (β : ℂ) (c : Fin d → ℂ) (U : Set (Point d)) (f : Point d → ℂ) : Prop :=
  AnalyticOnNhd ℂ f U ∧ ∀ y ∈ U, ∀ i, edgeOperator β c i f y = 0

/-- An arbitrary jet at any point extends to a holomorphic solution over
the whole convex collision-free domain. -/
theorem convex_extension (β : ℂ) (c : Fin d → ℂ) (hβ : β ≠ 0)
    (hc : ∀ i, c i = -1 ∨ c i = β/2)
    {U : Set (Point d)} (hconv : Convex ℝ U) (hreg : ∀ y ∈ U, CollisionFree y)
    {z : Point d} (hz : z ∈ U) (v : Vec d) :
    ∃ f : Point d → ℂ, Solves β c U f ∧ ∀ S, squareFreeDerivative S f z = v S := by
  let D := RankData.general β c
  let f := fun y => endpoint D z v y ∅
  have hvis (y : Point d) (hy : y ∈ U) : Visible z y := by
    intro t ht
    have he : seg z y t = (1-t) • z + t • y := by
      funext i
      simp only [seg,complexAffineRay,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Complex.real_smul,
        Complex.ofReal_sub,Complex.ofReal_one]
      ring
    rw [he]
    exact hreg _ (hconv hz hy (sub_nonneg.mpr ht.2) ht.1 (by ring))
  have hf : AnalyticOnNhd ℂ f U := fun y hy =>
    analyticAt_pi_iff.mp (transport D (hvis y hy) v).1 ∅
  obtain ⟨V,ho,hv,_,hs,hj⟩ := prescribed_jet β c hβ hc (hreg z hz) v
  refine ⟨f,⟨hf,?_⟩,hj⟩
  intro y hy i
  have he : AnalyticOnNhd ℂ (edgeOperator β c i f) U := by
    intro w hw
    rw [show edgeOperator β c i f = fun q =>
      deformedOperator β c i f q - c i^2 * (q i + 1) * f q from
      funext (edgeOperator_eq_bulk_sub β c i f)]
    exact (analyticAt_deformedOperator β c i (hf w hw) (hreg w hw)).sub
      ((analyticAt_const.mul ((analyticAt_coord w i).add analyticAt_const)).mul (hf w hw))
  exact he.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v:=(0:ℂ)))
    hconv.isPreconnected hz (eventuallyEq_of_mem (ho.mem_nhds hv) (fun w hw => hs w hw i)) hy

def descending (d : ℕ) := {x : Point d | -x ∈ OrderedDomain d}

theorem desc_open (d : ℕ) : IsOpen (descending d) :=
  (orderedDomain_isOpen d).preimage continuous_neg

theorem desc_convex (d : ℕ) : Convex ℝ (descending d) := by
  intro x hx y hy a b ha hb hab
  change -(a • x + b • y) ∈ OrderedDomain d
  simpa only [smul_neg,←neg_add] using
    (orderedDomain_convex d) (show -x ∈ OrderedDomain d from hx)
      (show -y ∈ OrderedDomain d from hy) ha hb hab

theorem desc_regular (z : Point d) (hz : z ∈ descending d) : CollisionFree z := by
  intro i j hij
  exact orderedDomain_collisionFree (show -z ∈ OrderedDomain d from hz) (congrArg Neg.neg hij)

theorem sector_subset {τ : Fin d → Bool} {D : ℝ} (hD : 0<D) :
    sector τ D ⊆ descending d := by
  intro y hy i j hij
  simp only [Pi.neg_apply,Complex.neg_re]
  linarith [hy.2.2 i j hij]

theorem sector_open (τ : Fin d → Bool) {D : ℝ} (hD : 0<D) : IsOpen (sector τ D) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have h1 : ∀ᶠ y : Point d in 𝓝 z, ∀ i, |(y i).arg - angle (τ i)| < Real.pi/12 := by
    apply eventually_all.mpr
    intro i
    have ha : ContinuousAt (fun w : Point d => |(w i).arg - angle (τ i)|) z :=
      (((Complex.continuousAt_arg (x:=z i) (Or.inl (hD.trans (hz.2.1 i)))).comp (f:=fun w : Point d => w i) (x:=z)
        (continuous_apply i).continuousAt).sub continuousAt_const).abs
    exact ha.eventually (gt_mem_nhds (hz.1 i))
  have h2 : ∀ᶠ y : Point d in 𝓝 z, ∀ i, D < (y i).re :=
    eventually_all.mpr fun i => (Complex.continuous_re.comp (continuous_apply i)).continuousAt.eventually
      (lt_mem_nhds (hz.2.1 i))
  have h3 : ∀ᶠ y : Point d in 𝓝 z, ∀ i j, i < j → D < (y i).re - (y j).re := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · have hu : ContinuousAt (fun w : Point d => (w i).re - (w j).re) z := by fun_prop
      exact (hu.eventually (lt_mem_nhds (hz.2.2 i j hij))).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hij h).elim
  exact h1.and (h2.and h3)

def character (σ : Fin d → Sign) (S : J d) := ∏ i ∈ S, signValue (σ i)

theorem orthogonality (σ τ : Fin d → Sign) :
    (∑ S, character σ S * character τ S) = if σ=τ then (2:ℂ)^d else 0 := by
  simp only [character,←Finset.prod_mul_distrib]
  have hh := Finset.prod_one_add (s:=Finset.univ) (f:=fun i => signValue (σ i)*signValue (τ i))
  rw [Finset.powerset_univ] at hh
  rw [←hh]
  split
  next h =>
    subst τ
    have he (i : Fin d) : 1+signValue (σ i)*signValue (σ i) = 2 := by
      cases σ i <;> norm_num
    simp [he]
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hs : σ i <;> cases ht : τ i <;> simp_all

theorem character_independent : LinearIndependent ℂ (character (d:=d)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha σ
  have he : (∑ S, (∑ τ, a τ • character τ) S * character σ S) = 0 := by simp only [ha,Pi.zero_apply,zero_mul,Finset.sum_const_zero]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc] at he
  rw [Finset.sum_comm] at he
  simp only [← Finset.mul_sum,orthogonality,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,if_true] at he
  exact (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ (by norm_num))

theorem independent_of_jets {β : ℂ} {c : Fin d → ℂ}
    {τ : Fin d → Bool} {D : ℝ} (hD : 0<D) {z : Point d} (hz : z ∈ sector τ D)
    (F : (Fin d → Sign) → Point d → ℂ) (hs : ∀ σ, Solves β c (sector τ D) (F σ))
    (hlin : LinearIndependent ℂ (fun σ S => squareFreeDerivative S (F σ) z)) :
    LinearIndependent ℂ (fun σ => fun w : sector τ D => F σ w) := by
  let G : (Fin d → Sign) → representatives β c z := fun σ => ⟨F σ,by
    filter_upwards [(sector_open τ hD).mem_nhds hz] with w hw
    exact ⟨(hs σ).1 w hw,(hs σ).2 w hw⟩⟩
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  let g : representatives β c z := ∑ σ, a σ • G σ
  have he : g.val =ᶠ[𝓝 z] 0 := by
    filter_upwards [(sector_open τ hD).mem_nhds hz] with w hw
    have h := congrFun ha ⟨w,hw⟩
    simpa only [g,Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,
      Pi.smul_apply,G,Pi.zero_apply] using h
  have hk : g ∈ LinearMap.ker (germMap β c z) := Germ.coe_eq.mpr he
  rw [kernels β c z (desc_regular z (sector_subset hD hz)),LinearMap.mem_ker] at hk
  simp only [g,map_sum,map_smul] at hk
  exact Fintype.linearIndependent_iff.mp hlin a hk

/-- The last perturbation step of Section 8. The tolerance depends only
on dimension. The row multipliers and column divisors can be chosen as
in the article's normalized jet matrix. -/
theorem independent_of_normalized_jets (d : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {β : ℂ} {c : Fin d → ℂ} {τ : Fin d → Bool} {D : ℝ},
      0<D → ∀ {z : Point d}, z ∈ sector τ D →
      ∀ F : (Fin d → Sign) → Point d → ℂ, (∀ σ, Solves β c (sector τ D) (F σ)) →
      ∀ (r : J d → ℂ) (b : (Fin d → Sign) → ℂ), (∀ σ, b σ ≠ 0) →
      ‖(fun σ S => r S * squareFreeDerivative S (F σ) z / b σ) - character‖ < ε →
      LinearIndependent ℂ (fun σ => fun w : sector τ D => F σ w) := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (character_independent (d:=d)).eventually
  refine ⟨ε,hε,?_⟩
  intro β c τ D hD z hz F hF r b hb herr
  let M (σ : Fin d → Sign) (S : J d) := r S * squareFreeDerivative S (F σ) z / b σ
  have hi : LinearIndependent ℂ M := hball (by rw [Metric.mem_ball,dist_eq_norm]; exact herr)
  apply independent_of_jets hD hz F hF
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  have he : ∑ σ, (a σ*b σ) • M σ = 0 := by
    funext S
    have hh := congrFun ha S
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hh ⊢
    rw [←mul_zero (r S),←hh,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    unfold M
    field_simp [hb σ]
    ring
  exact fun σ => (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hi _ he σ)).resolve_right (hb σ)

/-- For each sector there are as many independent holomorphic solutions as
there are sign vectors. The normalization is imposed at one chosen point. -/
theorem sector_family (β : ℂ) (c : Fin d → ℂ) (hβ : β ≠ 0)
    (hc : ∀ i, c i = -1 ∨ c i = β/2)
    (τ : Fin d → Bool) {D : ℝ} (hD : 0<D) {z : Point d} (hz : z ∈ sector τ D) :
    ∃ F : (Fin d → Sign) → Point d → ℂ,
      (∀ σ, Solves β c (sector τ D) (F σ)) ∧
      (∀ σ S, squareFreeDerivative S (F σ) z = character σ S) ∧
      LinearIndependent ℂ (fun σ => fun w : sector τ D => F σ w) := by
  choose F hF hj using fun σ => convex_extension β c hβ hc (desc_convex d) desc_regular
    (sector_subset hD hz) (character σ)
  have hs (σ) : Solves β c (sector τ D) (F σ) :=
    ⟨(hF σ).1.mono (sector_subset hD),fun w hw => (hF σ).2 w (sector_subset hD hw)⟩
  refine ⟨F,hs,hj,?_⟩
  apply independent_of_jets hD hz F hs
  simp only [hj]
  exact character_independent

theorem sector_existence (n m : ℕ) (β : ℝ) (hβ : 0 < β)
    (τ : Fin (n+m) → Bool) {D : ℝ} (hD : 0 < D) :
    ∃ F : (Fin (n+m) → Sign) → Point (n+m) → ℂ,
      (∀ σ, Solves (β:ℂ) (RationalBulk.charges β n m) (sector τ D) (F σ)) ∧
      LinearIndependent ℂ (fun σ => fun w : sector τ D => F σ w) := by
  obtain ⟨z,hz,_⟩ := arbitrarily_separated τ D 1
  obtain ⟨F,hF,_,hi⟩ := sector_family _ _ (Complex.ofReal_ne_zero.mpr hβ.ne')
    (RationalBulk.charges_physical β n m) τ hD hz
  exact ⟨F,hF,hi⟩

end BourgadeHuang.EdgeCMS.Theorem65
