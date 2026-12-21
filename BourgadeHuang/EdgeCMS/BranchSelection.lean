import BourgadeHuang.EdgeCMS.SectorialLinearity
import BourgadeHuang.EdgeCMS.RadialBasis
import BourgadeHuang.EdgeCMS.ModeDirections
import BourgadeHuang.EdgeCMS.BoundedJetAssembly
import BourgadeHuang.EdgeCMS.SectorialUniqueness

/-! Edge branch selection by expansion in all signed radial modes.
Square-free jets determine the germ. No extension of arbitrary radial modes
to holomorphic solutions in all variables is assumed here. -/
noncomputable section
open Filter Set
open scoped Topology
namespace BourgadeHuang.EdgeCMS.SectorialData
open CMS Modes
set_option maxHeartbeats 1200000
variable {d : ℕ} {C : OpenCone d} (D : SectorialData C)

abbrev RayBasis (z : Point d) (a : ℝ) :=
  RadialBasis (D.principalDiagonal z) (D.principalRemainder z z 1) (D.radialRemainder z z 1) a

/-- Construct the full radial basis before imposing growth conditions on a solution. -/
theorem rayBasis_exists {z : Point d} {a : ℝ} (ha : 0<a)
    (hsep : ∀ S T, S ≠ T → a ≤ |(D.principalDiagonal z S - D.principalDiagonal z T).re|) :
    Nonempty (D.RayBasis z a) :=
  radialBasis_exists ha _ hsep _ _ Finset.card (D.principalRemainder_strict_degree z z 1)

def rayJet (z : Point d) (f : Point d → ℂ) (t : ℝ) (S : Finset (Fin d)) :=
  scaledSquareFree S f ((t:ℂ) • z) t

theorem rayJet_ode {z : Point d} (hz : z ∈ C.carrier) {f : Point d → ℂ}
    (hf : D.IsSolution f) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (rayJet z f) (rhs (D.principalDiagonal z) (D.principalRemainder z z 1)
      (D.radialRemainder z z 1) t (rayJet z f t)) t :=
  hasDerivAt_pi.mpr fun S => D.hasDerivAt_scaled_dilation hz S hf ht

/-- Only the empty flip set (the physical signs) survives. The same
coefficient gives every square-free derivative along the whole tail. -/
theorem physical_mode_only {z : Point d} (hz : z ∈ C.carrier)
    (hg : ∀ i, 0 < (-(z i * D.phase i)).re) {a : ℝ}
    (hsep : ∀ S T, S ≠ T → a ≤ |(D.principalDiagonal z S - D.principalDiagonal z T).re|)
    (B : D.RayBasis z a) {f : Point d → ℂ} (hf : D.IsSolution f)
    {U : Set (Point d)} (hU : U ∈ 𝓝 z) {M : ℝ}
    (hb : ∀ t : ℝ, 0<t → ∀ w∈U, ‖f ((t:ℂ) • w)‖ ≤ M)
    : ∃ k : ℂ, ∀ t>B.R, rayJet z f t = k • B.mode ∅ t := by
  have hR := zero_lt_one.trans B.large
  have hpos (S : Finset (Fin d)) (hs : S ≠ ∅) : a/4 < (D.principalDiagonal z S).re := by
    have hp : 0 < (D.principalDiagonal z S).re :=
      D.radialLambda_re_pos z hg ⟨S,Finset.nonempty_iff_ne_empty.mpr hs⟩
    have he : D.principalDiagonal z ∅ = 0 := by simp [principalDiagonal]
    have h := hsep S ∅ hs
    rw [he,sub_zero,abs_of_pos hp] at h
    linarith
  have hbound (S : Finset (Fin d)) :
      ∃ K : ℝ, 0<K ∧ ∀ t>B.R, ‖rayJet z f t S‖ ≤ K := by
    obtain ⟨K,hK,h⟩ := exists_scaledSquareFree_bound_of_dilation_nhds S
      (inter_mem hU (C.isOpen.mem_nhds hz))
      (fun _ ht _ hw => hf.1 _ (C.scale_mem ht hw.2))
      (fun t ht w hw => hb t ht w hw.1)
    exact ⟨K,hK,fun t ht => h t (hR.trans ht)⟩
  exact B.select ∅ hpos (rayJet z f)
    (fun _ ht => D.rayJet_ode hz hf (hR.trans ht)) hbound

theorem germ_proportional_of_rayJet {z : Point d} (hz : z ∈ C.carrier)
    {f g : Point d → ℂ} (hf : D.IsSolution f) (hg : D.IsSolution g)
    {r : ℝ} (hr : 0<r) {A : ℂ} (h : rayJet z f r = A • rayJet z g r) :
    f =ᶠ[𝓝 ((r:ℂ) • z)] fun w => A*g w := by
  have hp := C.scale_mem hr hz
  have hn := IsSolution.smul D hg (-A)
  have hzero : f + (-A) • g =ᶠ[𝓝 ((r:ℂ) • z)] 0 := by
    apply locally_zero_of_squareFree (IsSolution.add D hf hn) hp
    intro S
    have he := congrFun h S
    change (r:ℂ)^S.card * wordDerivative S.toList f _ =
      A*((r:ℂ)^S.card * wordDerivative S.toList g _) at he
    rw [mul_left_comm A] at he
    have hh := mul_left_cancel₀ (pow_ne_zero S.card (Complex.ofReal_ne_zero.mpr hr.ne')) he
    unfold squareFreeDerivative
    rw [wordDerivative_add S.toList C.isOpen hf.1 hn.1 hp,Pi.add_apply,hh]
    change A * _ + wordDerivative S.toList (fun w => -A*g w) _ = _
    rw [wordDerivative_const_mul _ _ C.isOpen hg.1 hp]
    ring
  filter_upwards [hzero] with w hw
  simpa only [Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,neg_mul,
    ←sub_eq_add_neg,sub_eq_zero] using hw

end BourgadeHuang.EdgeCMS.SectorialData

namespace BourgadeHuang.EdgeCMS
open CMS Modes

/-- Edge radial basis theorem. Each sign flip set S gives an independent
vector solution. Its S coordinate has an exponential rate in a band about
the signed phase difference. The width is less than half the separation.
Every radial solution expands with unique constant coefficients. -/
theorem physical_radial_basis {d : ℕ} (β : ℂ) (c : Fin d → ℂ) (hβ : β ≠ 0)
    (upper : Fin d → Bool) (hc : (physicalOpenCone c upper).carrier.Nonempty) :
    let D := physicalComparisonData β c hβ upper
    ∃ y ∈ (physicalOpenCone c upper).carrier, ∃ a : ℝ, 0 < a ∧
      (∀ S T, S ≠ T → a ≤ |(D.principalDiagonal y S - D.principalDiagonal y T).re|) ∧
      ∃ B : D.RayBasis y a,
        let F := rhs (D.principalDiagonal y) (D.principalRemainder y y 1) (D.radialRemainder y y 1)
        Fintype.card (Finset (Fin d)) = 2^d ∧
        (∀ S t, B.R < t → HasDerivAt (B.mode S) (F t (B.mode S t)) t) ∧
        (∀ S t, B.R < t →
          let rate := ((∑ i, (if i ∈ S then -c i else c i) * y i) - (∑ i, c i * y i)).re
          Real.exp ((rate-a/4)*t) ≤ ‖B.w S * B.mode S t S‖ ∧
          ‖B.w S * B.mode S t S‖ ≤ Real.exp ((rate+a/4)*t)) ∧
        (∀ t, LinearIndependent ℂ (fun S => B.mode S t)) ∧
        ∀ Y, (∀ t>B.R, HasDerivAt Y (F t (Y t)) t) →
          ∃! k : Finset (Fin d) → ℂ, ∀ t>B.R, Y t = ∑ S, k S • B.mode S t := by
  intro D
  obtain ⟨y,hy,a,ha,hsep⟩ := D.exists_separated hc
    (fun _ hw => physicalComparisonData_coordinate_gap β c hβ upper hw)
  obtain ⟨B⟩ := D.rayBasis_exists ha hsep
  refine ⟨y,hy,a,ha,hsep,B,mode_count d,B.basis.1,?_,B.basis.2⟩
  intro S t ht
  have he : B.w S * B.mode S t S = amp (D.principalDiagonal y S) (B.frame.p S) t := by
    rw [RadialBasis.mode,B.scaled,B.frame.eval,Finset.sum_eq_single S]
    · rw [B.frame.diag,show (1 : BC) t = (1:ℂ) from rfl,Pi.single_eq_same,one_mul,mul_one]
    · intro j _ h
      rw [Pi.single_eq_of_ne h,mul_zero]
    · simp
  dsimp only
  rw [physical_phase_difference β c hβ upper,he]
  exact amp_bounds _ _ (B.frame.small S) ((zero_lt_one.trans B.large).trans ht).le

end BourgadeHuang.EdgeCMS
