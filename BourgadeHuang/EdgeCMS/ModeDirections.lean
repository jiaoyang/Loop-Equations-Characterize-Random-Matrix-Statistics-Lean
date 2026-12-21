import BourgadeHuang.EdgeCMS.PhysicalComparisonSystem

/-! Generic rays in the physical comparison cone separate all signed phases. -/
noncomputable section
open Filter Set
open scoped Topology
namespace BourgadeHuang.EdgeCMS
open CMS
set_option maxHeartbeats 1200000

theorem mode_count (d : ℕ) : Fintype.card (Finset (Fin d)) = 2^d := by
  simp [Fintype.card_finset]

/-- Flipping exactly S of the physical signs changes the exponential phase
by the corresponding diagonal entry in the scaled jet equation. -/
theorem physical_phase_difference {d : ℕ} (β : ℂ) (c : Fin d → ℂ) (hβ : β ≠ 0)
    (upper : Fin d → Bool) (y : Point d) (S : Finset (Fin d)) :
    (∑ i, (if i ∈ S then -c i else c i) * y i) - (∑ i, c i * y i) =
      (physicalComparisonData β c hβ upper).principalDiagonal y S := by
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [physicalComparisonData_phase]
  split <;> ring

namespace SectorialData
variable {d : ℕ} {C : OpenCone d} (D : SectorialData C)
private theorem perturbed (x z : Point d) (i : Fin d) (r : ℝ) (S : Finset (Fin d)) :
    (D.principalDiagonal (x+r • (Pi.single i (z i) : Point d)) S).re =
      (D.principalDiagonal x S).re + (if i ∈ S then r * (-(z i * D.phase i)).re else 0) := by
  have h : D.principalDiagonal (x+r • (Pi.single i (z i) : Point d)) S - D.principalDiagonal x S =
      if i ∈ S then (r:ℂ) * (-(z i * D.phase i)) else 0 := by
    unfold principalDiagonal
    rw [←Finset.sum_sub_distrib,Finset.sum_eq_single i]
    · simp only [Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,Complex.real_smul]
      split <;> ring
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  rw [sub_eq_iff_eq_add.mp h]
  split <;> simp [add_comm]
  ring

/-- A finite union of coincidence hyperplanes cannot contain an open cone. -/
theorem exists_separated (hC : C.carrier.Nonempty)
    (hg : ∀ y ∈ C.carrier, ∀ i, 0 < (-(y i * D.phase i)).re) :
    ∃ y ∈ C.carrier, ∃ a : ℝ, 0 < a ∧ ∀ S T, S ≠ T →
      a ≤ |(D.principalDiagonal y S - D.principalDiagonal y T).re| := by
  obtain ⟨z,hz⟩ := hC
  let J := {p : Finset (Fin d) × Finset (Fin d) // p.1 ≠ p.2}
  let V (p : J) := {x | (D.principalDiagonal x p.val.1).re ≠ (D.principalDiagonal x p.val.2).re}
  have hc (S : Finset (Fin d)) : Continuous (fun x => (D.principalDiagonal x S).re) := by
    apply Complex.continuous_re.comp
    apply continuous_finset_sum
    intro i _
    split_ifs <;> fun_prop
  have ho (p : J) : IsOpen (V p) := isOpen_ne_fun (hc _) (hc _)
  have hd (p : J) : Dense (V p) := by
    rcases p with ⟨⟨S,T⟩,hne⟩
    change S ≠ T at hne
    have hi : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
      by_contra! h
      exact hne (Finset.ext h)
    obtain ⟨i,hi⟩ := hi
    intro x
    by_cases hx : (D.principalDiagonal x S).re ≠ (D.principalDiagonal x T).re
    · exact subset_closure hx
    push_neg at hx
    have ht : Tendsto (fun r : ℝ => x+r • (Pi.single i (z i) : Point d)) (𝓝[>] 0) (𝓝 x) := by
      have h : Continuous (fun r : ℝ => x+r • (Pi.single i (z i) : Point d)) := by fun_prop
      simpa using (h.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
    apply mem_closure_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hp := mul_pos (show 0 < r from hr) (hg z hz i)
    change (D.principalDiagonal _ S).re ≠ (D.principalDiagonal _ T).re
    rw [D.perturbed,D.perturbed,hx]
    split_ifs with hS hT hT
    · exact (hi (iff_of_true hS hT)).elim
    · linarith
    · linarith
    · exact (hi (iff_of_false hS hT)).elim
  obtain ⟨y,hy,hyC⟩ := (dense_iInter_of_isOpen ho hd).exists_mem_open C.isOpen ⟨z,hz⟩
  have hs : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ S T, S ≠ T →
      a ≤ |(D.principalDiagonal y S - D.principalDiagonal y T).re| := by
    refine eventually_all.mpr fun S => eventually_all.mpr fun T => ?_
    by_cases h : S = T
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    have hne : (D.principalDiagonal y S).re ≠ (D.principalDiagonal y T).re :=
      mem_iInter.mp hy ⟨(S,T),h⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      (abs_pos.mpr (sub_ne_zero.mpr hne)))] with a ha
    rw [Complex.sub_re]
    exact fun _ => le_of_lt ha
  obtain ⟨a,ha,h⟩ := (hs.and self_mem_nhdsWithin).exists
  exact ⟨y,hyC,a,h,ha⟩
end SectorialData
end BourgadeHuang.EdgeCMS
