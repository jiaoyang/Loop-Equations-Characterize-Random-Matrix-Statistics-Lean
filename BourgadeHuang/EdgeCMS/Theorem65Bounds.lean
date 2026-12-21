import BourgadeHuang.CMS.SectorialRows
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! The ordered sector and the two displayed estimates of Theorem 6.5(ii).
A lower bound r on every separation is equivalent to r ≤ the minimum
separation. This formulation avoids taking a minimum over empty pair sets. -/
noncomputable section
open BourgadeHuang.CMS
namespace BourgadeHuang.EdgeCMS.Theorem65
variable {d : ℕ}

def angle (s : Bool) : ℝ := if s then Real.pi / 3 else -(Real.pi / 3)

def sector (τ : Fin d → Bool) (D : ℝ) : Set (Point d) :=
  {z | (∀ i, |(z i).arg - angle (τ i)| < Real.pi/12) ∧
    (∀ i, D < (z i).re) ∧ ∀ i j, i < j → D < (z i).re - (z j).re}

def Separated (z : Point d) (r : ℝ) : Prop :=
  (∀ i, r ≤ ‖z i‖) ∧ ∀ i j, i ≠ j → r ≤ ‖z i - z j‖

theorem arbitrarily_separated (τ : Fin d → Bool) (D r : ℝ) :
    ∃ z ∈ sector τ D, Separated z r := by
  let m := max (max D r) 0 + 1
  have hm : 0 < m := by unfold m; linarith [le_max_right (max D r) (0:ℝ)]
  have hd : D < m := by unfold m; linarith [(le_max_left D r).trans (le_max_left _ (0:ℝ))]
  have hr : r < m := by unfold m; linarith [(le_max_right D r).trans (le_max_left _ (0:ℝ))]
  let a (i : Fin d) : ℝ := (d-i.val : ℕ) * m
  have ha (i : Fin d) : m ≤ a i := by
    apply le_mul_of_one_le_left hm.le
    exact_mod_cast (show 1 ≤ d-i.val by omega)
  let z : Point d := fun i => ((2*a i:ℝ):ℂ) * Complex.exp ((angle (τ i):ℂ) * Complex.I)
  have he (i : Fin d) : (z i).re = a i := by
    have hc : Real.cos (angle (τ i)) = 1/2 := by
      unfold angle; split <;> simp [Real.cos_pi_div_three]
    simp [z,Complex.exp_re,hc]
    ring
  have hdiff (i j : Fin d) (h : i < j) : m ≤ (z i).re - (z j).re := by
    rw [he,he]
    have hh : (1:ℝ) + ↑(d-j.val : ℕ) ≤ ↑(d-i.val : ℕ) := by exact_mod_cast (show 1+(d-j.val) ≤ d-i.val by omega)
    unfold a
    linarith [mul_le_mul_of_nonneg_right hh hm.le]
  refine ⟨z,⟨fun i => ?_,fun i => by rw [he]; exact hd.trans_le (ha i),
    fun i j hij => hd.trans_le (hdiff i j hij)⟩,fun i => ?_,fun i j hij => ?_⟩
  · have hp := Real.pi_pos
    have hi : -Real.pi < angle (τ i) ∧ angle (τ i) ≤ Real.pi := by
      unfold angle; split <;> constructor <;> linarith
    have hx : ((angle (τ i):ℂ) * Complex.I).im = angle (τ i) := by simp
    unfold z
    rw [Complex.arg_real_mul _ (by linarith [ha i]),←Complex.log_im,
      Complex.log_exp (by rw [hx]; exact hi.1) (by rw [hx]; exact hi.2),hx,sub_self,abs_zero]
    positivity
  · exact (hr.le.trans (ha i)).trans ((he i).ge.trans (Complex.re_le_norm _))
  · rcases lt_or_gt_of_ne hij with h|h
    · exact (hr.le.trans (hdiff i j h)).trans (Complex.re_le_norm (z i-z j))
    · rw [norm_sub_rev]
      exact (hr.le.trans (hdiff j i h)).trans (Complex.re_le_norm (z j-z i))

/-- The zeroth order term must be subtracted when the index is empty. -/
def CorrectionBounds (U : Set (Point d)) (W : Point d → ℂ) (C : ℝ) : Prop :=
  ∀ z ∈ U, ∀ r : ℝ, 0 < r → Separated z r → ∀ S : Finset (Fin d),
    ‖squareFreeDerivative S W z - (if S = ∅ then 1 else 0)‖ ≤
      C * r ^ (-((S.card:ℝ) + 3/2))

/-- No function on the stated sector satisfies both estimates if the
second includes the empty derivative and is applied to W itself. The
contradiction holds even with independent constants and a large cutoff. -/
theorem incompatible_empty_jet (τ : Fin d → Bool) (D R A B : ℝ) (W : Point d → ℂ)
    (h0 : ∀ z ∈ sector τ D, ∀ r : ℝ, R < r → 0 < r → Separated z r →
      ‖W z - 1‖ ≤ A * r ^ (-(3/2:ℝ)))
    (hjet : ∀ z ∈ sector τ D, ∀ r : ℝ, R < r → 0 < r → Separated z r →
      ∀ S : Finset (Fin d), ‖squareFreeDerivative S W z‖ ≤ B * r ^ (-((S.card:ℝ)+3/2))) :
    False := by
  obtain ⟨r,hr,hR,hs⟩ := ((Filter.eventually_gt_atTop (1:ℝ)).and
    ((Filter.eventually_gt_atTop R).and (Filter.eventually_gt_atTop (A+B)))).exists
  have hp := zero_lt_one.trans hr
  obtain ⟨z,hz,hsep⟩ := arbitrarily_separated τ D r
  have h := hjet z hz r hR hp hsep ∅
  simp only [squareFreeDerivative_empty,Finset.card_empty,Nat.cast_zero,zero_add] at h
  have h1 := norm_sub_le (W z) (W z - 1)
  rw [sub_sub_cancel,norm_one] at h1
  have hl : 1 ≤ (A+B) * r ^ (-(3/2:ℝ)) := by linarith [h0 z hz r hR hp hsep]
  rw [Real.rpow_neg hp.le,← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul] at hl
  have hu := Real.rpow_le_rpow_of_exponent_le hr.le (show (1:ℝ) ≤ 3/2 by norm_num)
  rw [Real.rpow_one] at hu
  exact not_le.mpr hs (hu.trans hl)

end BourgadeHuang.EdgeCMS.Theorem65
