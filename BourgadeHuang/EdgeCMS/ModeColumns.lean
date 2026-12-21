import BourgadeHuang.EdgeCMS.ModeGreen

/-! Projective coordinates for each individual radial exponent.
Bounded forward and backward Green operators solve the off-diagonal
Riccati equations simultaneously. -/
noncomputable section
open Filter Set
open scoped Topology BoundedContinuousFunction
namespace BourgadeHuang.EdgeCMS.Modes
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false

abbrev BC := ℝ →ᵇ ℂ
variable {I : Type} [Fintype I] [DecidableEq I]

def unitCol (j : I) (i : I) : BC := if i = j then 1 else 0

def act (P : I → I → BC) (u : I → BC) (i : I) : BC := ∑ k, P i k * u k

theorem act_sub (P : I → I → BC) (u v : I → BC) (i : I) :
    act P u i - act P v i = act P (u-v) i := by
  simp [act,mul_sub,Finset.sum_sub_distrib]

theorem act_le {P : I → I → BC} {b : ℝ}
    (hp : ∀ i, ∑ k, ‖P i k‖ ≤ b) (u : I → BC) (i : I) :
    ‖act P u i‖ ≤ b * ‖u‖ := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k, ‖P i k‖ * ‖u‖ := Finset.sum_le_sum (fun k _ =>
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm u k) (norm_nonneg _)))
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hp i) (norm_nonneg _)

def source (P : I → I → BC) (j : I) (u : I → BC) (i : I) : BC :=
  act P u i - u i * act P u j

theorem source_lip {P : I → I → BC} {b : ℝ} (hb : 0 ≤ b)
    (hp : ∀ i, ∑ k, ‖P i k‖ ≤ b) (j : I) {u v : I → BC}
    (hu : ‖u‖ ≤ 2) (hv : ‖v‖ ≤ 2) (i : I) :
    ‖source P j u i - source P j v i‖ ≤ 5*b*‖u-v‖ := by
  have he : source P j u i - source P j v i =
      act P (u-v) i - (u-v) i * act P u j - v i * act P (u-v) j := by
    rw [← act_sub, ← act_sub,Pi.sub_apply]
    unfold source
    noncomm_ring
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add (act_le hp _ _) ((norm_mul_le _ _).trans
      (mul_le_mul (norm_le_pi_norm _ _) ((act_le hp _ _).trans (mul_le_mul_of_nonneg_left hu hb))
        (norm_nonneg _) (norm_nonneg _)))))
    ((norm_mul_le _ _).trans (mul_le_mul ((norm_le_pi_norm v i).trans hv) (act_le hp _ _)
      (norm_nonneg _) (by norm_num)))).trans ?_)
  exact le_of_eq (by ring)

private def G (l : ℂ) (hl : l.re ≠ 0) (f : BC) := (green_exists l hl f).choose

theorem columns {a b ε : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hsmall : 10*b ≤ a*ε)
    (L : I → ℂ) (hL : ∀ i j, i ≠ j → a ≤ |(L i - L j).re|)
    (P : I → I → BC) (hp : ∀ i, ∑ k, ‖P i k‖ ≤ b) (j : I) :
    ∃ u : I → BC, u j = 1 ∧ ‖u-unitCol j‖ ≤ ε ∧ ‖act P u j‖ ≤ 2*b ∧
      ∀ i t, HasDerivAt (u i)
        ((L i-L j)*u i t + act P u i t - u i t * act P u j t) t := by
  have hn (i : I) (h : i ≠ j) : (L i-L j).re ≠ 0 :=
    abs_pos.mp (ha.trans_le (hL i j h))
  let A (u : I → BC) (i : I) : BC :=
    if h : i = j then 1 else G (L i-L j) (hn i h) (source P j u i)
  have hd (u : I → BC) (i : I) (h : i ≠ j) (t : ℝ) :
      HasDerivAt (A u i) ((L i-L j)*A u i t + source P j u i t) t := by
    simp only [A,dif_neg h]
    exact (green_exists _ (hn i h) _).choose_spec t
  let S := Metric.closedBall (unitCol j) ε
  have hu2 {u : I → BC} (hu : u ∈ S) : ‖u‖ ≤ 2 := by
    have he : ‖unitCol j‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).2
      intro i
      by_cases hij : i=j <;> simp [unitCol,hij]
    have hh := Metric.mem_closedBall.mp hu
    rw [dist_eq_norm] at hh
    linarith [norm_sub_norm_le u (unitCol j)]
  have hsub (u v : I → BC) (hu : ‖u‖ ≤ 2) (hv : ‖v‖ ≤ 2) :
      ‖A u-A v‖ ≤ ε/2*‖u-v‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    rw [Pi.sub_apply]
    by_cases h : i=j
    · simp only [A,dif_pos h,sub_self,norm_zero]; positivity
    apply BoundedContinuousFunction.norm_le_of_nonempty.2
    intro t
    have hd' (s : ℝ) := (hd u i h s).sub (hd v i h s)
    have hx := green_bound ha (hL i j h) (A u i-A v i) (source P j u i-source P j v i)
      (fun s => by
        convert hd' s using 1
        simp only [BoundedContinuousFunction.sub_apply]
        ring) t
    refine hx.trans ((div_le_div_of_nonneg_right (source_lip hb hp j hu hv i) ha.le).trans ?_)
    rw [div_le_iff₀ ha]
    nlinarith [mul_le_mul_of_nonneg_right hsmall (norm_nonneg (u-v))]
  have maps : MapsTo A S S := by
    intro u hu
    rw [Metric.mem_closedBall,dist_eq_norm]
    have he : A 0 = unitCol j := by
      funext i
      by_cases hi : i=j
      · simp [A,hi,unitCol]
      simp only [unitCol,if_neg hi]
      apply norm_le_zero_iff.mp
      apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
      intro t
      apply (green_bound ha (hL i j hi) _ _ (hd 0 i hi) t).trans
      simp [source,act]
    rw [← he]
    apply (hsub _ _ (hu2 hu) (by simp)).trans
    rw [sub_zero]
    nlinarith [mul_le_mul_of_nonneg_left (hu2 hu) hε.le]
  have hcon : ContractingWith ⟨1/2,by norm_num⟩ (maps.restrict A S S) := by
    refine ⟨by change (1/2:ℝ)<1; norm_num, LipschitzWith.of_dist_le_mul (fun u v => ?_)⟩
    change dist (A u.val) (A v.val) ≤ (1/2:ℝ)*dist u.val v.val
    rw [dist_eq_norm,dist_eq_norm]
    exact (hsub _ _ (hu2 u.property) (hu2 v.property)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  obtain ⟨u,hu,hfix,_⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete maps hcon (Metric.mem_closedBall_self hε.le)
    (edist_ne_top _ _)
  have hfix' : A u = u := hfix
  have hj : u j = 1 := by rw [←hfix']; simp [A]
  refine ⟨u,hj,by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hu,
    (act_le hp u j).trans (by nlinarith [hu2 hu]),?_⟩
  intro i t
  by_cases h : i=j
  · subst i
    rw [hj]
    simpa using hasDerivAt_const t (1:ℂ)
  have hx := hd u i h t
  rw [hfix'] at hx
  simpa only [source,BoundedContinuousFunction.sub_apply,BoundedContinuousFunction.mul_apply,
    ←add_sub_assoc] using hx
end BourgadeHuang.EdgeCMS.Modes
