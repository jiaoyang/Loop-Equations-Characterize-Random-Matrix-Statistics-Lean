import BourgadeHuang.EdgeCMS.ModeExpansion

/-! Reduce the triangular leading term and the reciprocal error to a small
perturbation. The change of coordinates is constant on the ray. -/
noncomputable section
open Filter Set
open scoped Topology BoundedContinuousFunction
namespace BourgadeHuang.EdgeCMS.Modes
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I : Type} [Fintype I] [DecidableEq I]

theorem small_entries (N Q : I → I → ℂ) (deg : I → ℕ)
    (hn : ∀ i j, ¬deg j < deg i → N i j = 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ R : ℝ, 1 < R ∧ ∃ w : I → ℂ, (∀ i, w i ≠ 0) ∧
      ∃ P : I → I → BC, (∀ i j, ‖P i j‖ ≤ ρ+ρ) ∧
        ∀ i j t, R < t → P i j t * w j = w i * (N i j + (t:ℂ)⁻¹ * Q i j) := by
  have hs : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i j,
      ‖(δ:ℂ)^deg i / (δ:ℂ)^deg j * N i j‖ ≤ ρ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : deg j < deg i
    · have hh : Tendsto (fun δ : ℝ => ‖(δ:ℂ)^(deg i-deg j) * N i j‖) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun δ : ℝ => ‖(δ:ℂ)^(deg i-deg j) * N i j‖) := by fun_prop
        simpa [zero_pow (Nat.sub_pos_of_lt h).ne'] using
          hc.continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
      filter_upwards [self_mem_nhdsWithin,hh.eventually (gt_mem_nhds hρ)] with δ hδ he
      rw [div_eq_mul_inv,←pow_sub₀ _ (Complex.ofReal_ne_zero.mpr (show 0<δ from hδ).ne') h.le]
      exact he.le
    · exact Eventually.of_forall fun δ => by simp [hn i j h,hρ.le]
  obtain ⟨δ,hδ,hδ'⟩ := (hs.and self_mem_nhdsWithin).exists
  let w (i : I) := (δ:ℂ)^deg i
  have hw (i : I) : w i ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (show 0<δ from hδ').ne')
  let A (i j : I) := w i / w j * Q i j
  have hl : ∀ᶠ R : ℝ in atTop, ∀ i j, ‖A i j‖/R < ρ :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (tendsto_const_nhds.div_atTop tendsto_id).eventually (gt_mem_nhds hρ)
  obtain ⟨R,hR,hA⟩ := ((eventually_gt_atTop (1:ℝ)).and hl).exists
  have hr : 0 < R := by linarith
  let f (i j : I) (t : ℝ) := w i / w j * N i j + ((max R t:ℝ):ℂ)⁻¹ * A i j
  have hf (i j : I) : Continuous (f i j) := by
    have hne (t : ℝ) : ((max R t:ℝ):ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hr.trans_le (le_max_left _ _)).ne'
    unfold f
    fun_prop (disch:=exact hne)
  have hb (i j : I) (t : ℝ) : ‖f i j t‖ ≤ ρ+ρ := by
    apply (norm_add_le _ _).trans
    apply add_le_add (hδ i j)
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (hr.trans_le (le_max_left R t)),←div_eq_inv_mul]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) hr (le_max_left _ _)).trans (hA i j).le
  refine ⟨R,hR,w,hw,fun i j => BoundedContinuousFunction.ofNormedAddCommGroup
    (f i j) (hf i j) _ (hb i j),fun i j => BoundedContinuousFunction.norm_le_of_nonempty.mpr
    (hb i j),?_⟩
  intro i j t ht
  change f i j t * w j = _
  unfold f A
  rw [max_eq_right ht.le]
  have ht0 : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr.trans ht).ne'
  field_simp [hw j,ht0]
  ring

/-- The fundamental system includes the change of coordinates relating it to
the original square-free jet equation. -/
structure RadialBasis (L : I → ℂ) (N Q : I → I → ℂ) (a : ℝ) where
  R : ℝ
  large : 1 < R
  w : I → ℂ
  nz : ∀ i, w i ≠ 0
  P : I → I → BC
  conjugate : ∀ i j t, R < t → P i j t * w j = w i * (N i j + (t:ℂ)⁻¹ * Q i j)
  b : ℝ
  nonneg : 0 ≤ b
  bound : ∀ i, ∑ k, ‖P i k‖ ≤ b
  frame : Frame L P a

theorem radialBasis_exists {a : ℝ} (ha : 0<a) (L : I → ℂ)
    (hL : ∀ i j, i ≠ j → a ≤ |(L i - L j).re|)
    (N Q : I → I → ℂ) (deg : I → ℕ)
    (hn : ∀ i j, ¬deg j < deg i → N i j = 0) :
    Nonempty (RadialBasis L N Q a) := by
  let n : ℝ := Fintype.card I
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  let ε := 1/(2*(n+1))
  have he : 0 < ε := by unfold ε; positivity
  have he1 : ε ≤ 1 := by unfold ε; rw [div_le_iff₀ (by positivity)]; linarith
  have hc : n*ε ≤ 1/2 := by unfold ε; rw [←mul_div_assoc,div_le_iff₀ (by positivity)]; linarith
  let b := a*ε/10
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨R,hR,w,hw,P,hp,hP⟩ := small_entries N Q deg hn (mul_pos hb he)
  have hs (i : I) : ∑ k, ‖P i k‖ ≤ b := by
    apply (Finset.sum_le_card_nsmul _ _ _ (fun k _ => hp i k)).trans
    rw [Finset.card_univ,nsmul_eq_mul]
    change n*(b*ε+b*ε) ≤ b
    nlinarith [mul_le_mul_of_nonneg_left hc hb.le]
  obtain ⟨B⟩ := frame_exists ha hb.le he he1 hc (by unfold b; linarith) L hL P hs
  exact ⟨R,hR,w,hw,P,hP,b,hb.le,hs,B⟩

end BourgadeHuang.EdgeCMS.Modes
