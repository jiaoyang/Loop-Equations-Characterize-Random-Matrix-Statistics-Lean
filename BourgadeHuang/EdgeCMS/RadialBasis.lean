import BourgadeHuang.EdgeCMS.ModeScaling

/-! Solutions and unique expansion in the original radial jet coordinates. -/
noncomputable section
open Filter Set
namespace BourgadeHuang.EdgeCMS.Modes
open CMS
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {I : Type} [Fintype I] [DecidableEq I]

def rhs (L : I → ℂ) (N Q : I → I → ℂ) (t : ℝ) (x : I → ℂ) (i : I) : ℂ :=
  L i * x i + (∑ k, N i k * x k) + (t:ℂ)⁻¹ * ∑ k, Q i k * x k

namespace RadialBasis
variable {L : I → ℂ} {N Q : I → I → ℂ} {a : ℝ} (B : RadialBasis L N Q a)

def sum (c : I → ℂ) (t : ℝ) (i : I) := B.frame.synthesis t c i / B.w i

theorem scaled (c : I → ℂ) (t : ℝ) (i : I) :
    B.w i * B.sum c t i = B.frame.synthesis t c i :=
  mul_div_cancel₀ _ (B.nz i)

theorem action (x : I → ℂ) {t : ℝ} (ht : B.R < t) (i : I) :
    Frame.gen L B.P t (fun k => B.w k * x k) i = B.w i * rhs L N Q t x i := by
  simp only [Frame.gen,ContinuousLinearMap.add_apply, Pi.add_apply,
    complexDiagonalOperator_apply, finiteComplexMatrix_apply,rhs,←mul_assoc,B.conjugate _ _ t ht]
  simp only [mul_add,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  ring

/-- Every coefficient vector, in particular every single sign choice,
gives a solution of the unmodified radial jet equation on the tail. -/
theorem solves (c : I → ℂ) {t : ℝ} (ht : B.R < t) :
    HasDerivAt (B.sum c) (rhs L N Q t (B.sum c t)) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have h := (hasDerivAt_pi.mp (B.frame.solves c t) i).div_const (B.w i)
  have he := B.action (B.sum c t) ht i
  simp only [scaled] at he
  rw [he,mul_div_cancel_left₀ _ (B.nz i)] at h
  exact h

theorem expansion (Y : ℝ → I → ℂ)
    (hY : ∀ t>B.R, HasDerivAt Y (rhs L N Q t (Y t)) t) :
    ∃! c, ∀ t>B.R, Y t = B.sum c t := by
  let Z (t : ℝ) (i : I) := B.w i * Y t i
  have hz (t : ℝ) (ht : B.R<t) : HasDerivAt Z (Frame.gen L B.P t (Z t)) t := by
    apply hasDerivAt_pi.mpr
    intro i
    rw [show Z t = fun k => B.w k * Y t k from rfl,B.action _ ht]
    exact (hasDerivAt_pi.mp (hY t ht) i).const_mul _
  obtain ⟨c,hc,hu⟩ := B.frame.expansion B.nonneg B.bound Z hz
  refine ⟨c,fun t ht => ?_,fun d hd => hu d (fun t ht => ?_)⟩
  · funext i
    apply mul_left_cancel₀ (B.nz i)
    rw [B.scaled,←hc t ht]
  · funext i
    unfold Z
    rw [hd t ht,B.scaled]

/-- One solution per signed phase. -/
def mode (j : I) := B.sum (Pi.single j 1)

theorem sum_modes (c : I → ℂ) (t : ℝ) :
    B.sum c t = ∑ j, c j • B.mode j t := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply,smul_eq_mul,mode,sum,B.frame.eval,
    Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
    if_true,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The radial counterpart of the basis assertion. Independence already
holds at a single point. Expansion holds on the entire tail. -/
theorem basis :
    (∀ j t, B.R < t → HasDerivAt (B.mode j) (rhs L N Q t (B.mode j t)) t) ∧
    (∀ t, LinearIndependent ℂ (fun j => B.mode j t)) ∧
    ∀ Y : ℝ → I → ℂ, (∀ t>B.R, HasDerivAt Y (rhs L N Q t (Y t)) t) →
      ∃! c : I → ℂ, ∀ t>B.R, Y t = ∑ j, c j • B.mode j t := by
  refine ⟨fun j t ht => B.solves _ ht,fun t => ?_,fun Y hY => ?_⟩
  · apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    rw [← B.sum_modes] at hc
    have hzero : B.frame.synthesis t c = B.frame.synthesis t 0 := by
      rw [map_zero]
      funext i
      rw [← B.scaled,hc,Pi.zero_apply,mul_zero]
    exact congrFun ((B.frame.bijective t).1 hzero) j
  · simpa only [B.sum_modes] using B.expansion Y hY

/-- The coefficient is constant in t. Boundedness of the jet forces every
index with positive separated growth to disappear. -/
theorem select (j₀ : I) (hg : ∀ j, j ≠ j₀ → a/4 < (L j).re)
    (Y : ℝ → I → ℂ) (hY : ∀ t>B.R, HasDerivAt Y (rhs L N Q t (Y t)) t)
    (hb : ∀ i, ∃ M : ℝ, 0 < M ∧ ∀ t>B.R, ‖Y t i‖ ≤ M) :
    ∃ k : ℂ, ∀ t>B.R, Y t = k • B.mode j₀ t := by
  obtain ⟨c,hc,_⟩ := B.basis.2.2 Y hY
  choose M hm hM using hb
  let m (i : I) := ‖B.w i‖ * M i
  have hm' (i : I) : 0 ≤ m i := mul_nonneg (norm_nonneg _) (hm i).le
  have hbound (t : ℝ) (ht : B.R < t) : ‖B.frame.synthesis t c‖ ≤ ∑ i, m i := by
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _ => hm' i))).mpr
    intro i
    rw [←B.scaled,B.sum_modes,←hc t ht,norm_mul]
    exact (mul_le_mul_of_nonneg_left (hM i t ht) (norm_nonneg _)).trans
      (Finset.single_le_sum (f:=m) (fun k _ => hm' k) (Finset.mem_univ i))
  refine ⟨c j₀,fun t ht => ?_⟩
  rw [hc t ht,Finset.sum_eq_single j₀]
  · intro j _ hj
    rw [B.frame.eliminate c hbound j (hg j hj),zero_smul]
  · simp

end RadialBasis
end BourgadeHuang.EdgeCMS.Modes
