import BourgadeHuang.EdgeCMS.Theorem65Logs

/-! Theorem 6.5(ii) and the scalar lower bound in (8.46).
This verifies equivalence of formulations. Neither direction supplies
the existence of the required Airy-normalized family. -/

open BourgadeHuang.CMS
namespace BourgadeHuang.EdgeCMS.Theorem65

variable {n m : ℕ}

/-- Put the t indices before the s indices, as in the article. -/
def combinedIndices (I : Finset (Fin n)) (A : Finset (Fin m)) : Finset (Fin (n+m)) :=
  (I.disjSum A).map finSumFinEquiv.toEmbedding

theorem combined_card (I : Finset (Fin n)) (A : Finset (Fin m)) :
    (combinedIndices I A).card = I.card + A.card := by
  simp [combinedIndices]

theorem combined_surjective (S : Finset (Fin (n+m))) :
    ∃ I : Finset (Fin n), ∃ A : Finset (Fin m), combinedIndices I A = S := by
  let T := S.map (finSumFinEquiv (m := n) (n := m)).symm.toEmbedding
  refine ⟨T.toLeft, T.toRight, ?_⟩
  rw [combinedIndices, Finset.toLeft_disjSum_toRight]
  ext x
  simp [T]

/-- (6.44) and (6.45) with the revised strict positivity condition.
Use the project's convention of testing all positive lower bounds r
on coordinate norms and pairwise distances. -/
def RevisedBounds (n m : ℕ) (U : Set (Point (n+m))) (W : Point (n+m) → ℂ) (C : ℝ) : Prop :=
  (∀ z ∈ U, ∀ r : ℝ, 0 < r → Separated z r →
    ‖W z - 1‖ ≤ C * r ^ (-(3/2:ℝ))) ∧
  (∀ z ∈ U, ∀ r : ℝ, 0 < r → Separated z r →
    ∀ (I : Finset (Fin n)) (A : Finset (Fin m)), 0 < I.card + A.card →
    ‖squareFreeDerivative (combinedIndices I A) W z‖ ≤
      C * r ^ (-((I.card:ℝ) + A.card + 3/2)))

theorem revised_bounds_iff (U : Set (Point (n+m))) (W : Point (n+m) → ℂ) (C : ℝ) :
    RevisedBounds n m U W C ↔ CorrectionBounds U W C := by
  rw [correction_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h z hz r hr hs S hS
    obtain ⟨I, A, rfl⟩ := combined_surjective S
    have hp := Finset.card_pos.mpr hS
    rw [combined_card] at hp
    simpa only [combined_card, Nat.cast_add] using h z hz r hr hs I A hp
  · intro h z hz r hr hs I A hp
    have hn : (combinedIndices I A).Nonempty :=
      Finset.card_pos.mp (by rw [combined_card]; exact hp)
    simpa only [combined_card, Nat.cast_add] using h z hz r hr hs _ hn

/-- Keep all other quantifiers and conventions of SectorialConclusion fixed. -/
theorem revised_sectorial_iff (n m : ℕ) (β : ℝ) :
    SectorialConclusion n m β airyAi (RevisedBounds n m) ↔ Corrected n m β := by
  have he : RevisedBounds n m = CorrectionBounds := by
    funext U W C
    exact propext (revised_bounds_iff U W C)
  rw [he, Corrected]

/-- An earlier draft of (8.46) used the same constant for both bounds.
That comparison fails for a single s derivative
when beta is smaller than one. -/
theorem singleton_s_gap {β c : ℝ} (hb : β < 1) (hc : 0 < c) :
    ¬ c * (2 * 0 + β * 1) ≥ c := by
  simpa using (not_le.mpr (mul_lt_of_lt_one_right hc hb))

/-- A lower bound that applies to every nonempty square-free index.
This is the numerical step only, assuming the phase estimate. -/
theorem uniform_gap {β c g : ℝ} (hb : 0 < β) (hc : 0 < c)
    {i a : ℕ} (h : 0 < i + a) (hg : c * (2 * (i:ℝ) + β * a) ≤ g) :
    0 < c * min 2 β ∧ c * min 2 β ≤ g := by
  refine ⟨mul_pos hc (lt_min (by norm_num) hb), le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) hg⟩
  by_cases hi : i = 0
  · have ha : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    exact (min_le_right 2 β).trans ((le_mul_of_one_le_right hb.le ha).trans
      (le_add_of_nonneg_left (by positivity)))
  · have hi' : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
    exact (min_le_left 2 β).trans ((le_mul_of_one_le_right (by norm_num) hi').trans
      (le_add_of_nonneg_right (by positivity)))

end BourgadeHuang.EdgeCMS.Theorem65
