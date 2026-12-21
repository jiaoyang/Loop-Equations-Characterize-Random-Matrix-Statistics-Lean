import BourgadeHuang.EdgeCMS.Theorem65Sector
import BourgadeHuang.EdgeCMS.ScalarWKB
import BourgadeHuang.EdgeCMS.WKBAlgebra
import BourgadeHuang.CMS.GeneralBranches

/-! Theorem 6.5. Part (i) is proved in Theorem65Rank.
The accompanying article uses the nonempty derivative convention in (6.45).
See Theorem65Article for its equivalence with CorrectionBounds.
AsPrinted and the impossibility proof concern an earlier draft only. -/
noncomputable section
open Set MeasureTheory
namespace BourgadeHuang.EdgeCMS.Theorem65
open BourgadeHuang.CMS RationalBulk
variable {n m : ℕ}

abbrev Signs (d : ℕ) := Fin d → Sign

/-- The two rays of the Airy contour, oriented outward. -/
def airyRay (θ : ℝ) (z : ℂ) : ℂ :=
  let q := Complex.exp (θ * Complex.I)
  ∫ t : ℝ in Ioi 0, q * Complex.exp (-(t:ℂ)^3/3 - z*q*t)

/-- Contour definition of Ai. The negative ray is traversed inward. -/
def airyAi (z : ℂ) : ℂ :=
  (airyRay (Real.pi/3) z - airyRay (-(Real.pi/3)) z)/(2*Real.pi*Complex.I)

def phi (Ai : ℂ → ℂ) (s : Sign) (z : ℂ) : ℂ :=
  let ω := Complex.exp (-2*Real.pi*Complex.I/3)
  if s then
    if 0 < z.im then Complex.I*ω*Ai (ω*z)
    else -Complex.I*ω^2*Ai (ω^2*z)
  else Ai z

def airyProduct (Ai : ℂ → ℂ) (β : ℝ) (n m : ℕ)
    (σ : Signs (n+m)) (z : Point (n+m)) : ℂ :=
  (∏ i : Fin n, phi Ai (σ (Fin.castAdd m i)) (z (Fin.castAdd m i))) *
  (∏ a : Fin m, phi Ai (σ (Fin.natAdd n a))
    (((β/2) ^ (2/3:ℝ) : ℝ) * z (Fin.natAdd n a)))

abbrev Logs (d : ℕ) := Signs d → Fin d → Fin d → Point d → ℂ

/-- The index ordering places every numerator before every denominator.
The difference of signed roots occurs exactly for a mixed pair. -/
def pairBase (n m : ℕ) (σ : Signs (n+m)) (i j : Fin (n+m)) (z : Point (n+m)) : ℂ :=
  let u (k : Fin (n+m)) := signValue (σ k) * root (z k)
  if i.val < n ∧ n ≤ j.val then u i - u j else u i + u j

def LogBranches (n m : ℕ) (U : Set (Point (n+m))) (L : Logs (n+m)) : Prop :=
  ∀ σ i j, i < j → AnalyticOnNhd ℂ (L σ i j) U ∧
    ∀ z ∈ U, Complex.exp (L σ i j z) = pairBase n m σ i j z

def Phi (Ai : ℂ → ℂ) (β : ℝ) (n m : ℕ) (L : Logs (n+m))
    (σ : Signs (n+m)) (z : Point (n+m)) : ℂ :=
  airyProduct Ai β n m σ z *
    ∏ p ∈ upperPairs (n+m), Complex.exp
      (rootPairExponent β (charges β n m) p.1 p.2 * L σ p.1 p.2 z)

/-- Earlier draft with the empty derivative included in both estimates. -/
def PrintedBounds {d : ℕ} (U : Set (Point d)) (W : Point d → ℂ) (C : ℝ) : Prop :=
  (∀ z ∈ U, ∀ r : ℝ, 0 < r → Separated z r →
    ‖W z - 1‖ ≤ C * r ^ (-(3/2:ℝ))) ∧
  (∀ z ∈ U, ∀ r : ℝ, 0 < r → Separated z r → ∀ S : Finset (Fin d),
    ‖squareFreeDerivative S W z‖ ≤ C * r ^ (-((S.card:ℝ)+3/2)))

/-- D and C are chosen before the half-planes and signs. -/
def SectorialConclusion (n m : ℕ) (β : ℝ) (Ai : ℂ → ℂ)
    (bounds : Set (Point (n+m)) → (Point (n+m) → ℂ) → ℝ → Prop) : Prop :=
  ∃ D C : ℝ, 0 < D ∧ 0 < C ∧ ∀ τ : Signs (n+m),
    let U := sector τ D
    ∃ L : Logs (n+m), LogBranches n m U L ∧
    ∃ F W : Signs (n+m) → Point (n+m) → ℂ,
      (∀ σ, Solves β (charges β n m) U (F σ) ∧
        AnalyticOnNhd ℂ (W σ) U ∧
        (∀ z ∈ U, F σ z = Phi Ai β n m L σ z * W σ z) ∧
        bounds U (W σ) C) ∧
      LinearIndependent ℂ (fun σ => fun w : U => F σ w)

/-- Historical statement, prior to the restriction in (6.45). -/
def AsPrinted (n m : ℕ) (β : ℝ) : Prop :=
  SectorialConclusion n m β airyAi PrintedBounds

/-- Remaining analytic problem. The empty derivative estimates W - 1. -/
def Corrected (n m : ℕ) (β : ℝ) : Prop :=
  SectorialConclusion n m β airyAi CorrectionBounds

theorem no_printed_bounds (n m : ℕ) (β : ℝ) (Ai : ℂ → ℂ) :
    ¬ SectorialConclusion n m β Ai PrintedBounds := by
  rintro ⟨D,C,_,_,h⟩
  let τ : Signs (n+m) := fun _ => true
  obtain ⟨_,_,_,W,hw,_⟩ := h τ
  have hb := (hw τ).2.2.2
  exact incompatible_empty_jet τ D 0 C C (W τ)
    (fun z hz r _ => hb.1 z hz r) (fun z hz r _ => hb.2 z hz r)

theorem not_as_printed (n m : ℕ) (β : ℝ) : ¬ AsPrinted n m β :=
  no_printed_bounds n m β airyAi

theorem correction_iff {d : ℕ} (U : Set (Point d)) (W : Point d → ℂ) (C : ℝ) :
    CorrectionBounds U W C ↔
    (∀ z ∈ U, ∀ r : ℝ, 0 < r → Separated z r →
      ‖W z - 1‖ ≤ C * r ^ (-(3/2:ℝ))) ∧
    (∀ z ∈ U, ∀ r : ℝ, 0 < r → Separated z r → ∀ S : Finset (Fin d), S.Nonempty →
      ‖squareFreeDerivative S W z‖ ≤ C * r ^ (-((S.card:ℝ)+3/2))) := by
  constructor
  · intro h
    constructor
    · intro z hz r hr hs
      simpa using h z hz r hr hs ∅
    · intro z hz r hr hs S hn
      simpa only [if_neg hn.ne_empty,sub_zero] using h z hz r hr hs S
  · rintro ⟨h,k⟩ z hz r hr hs S
    by_cases he : S = ∅
    · subst S
      simpa using h z hz r hr hs
    · simpa only [if_neg he,sub_zero] using k z hz r hr hs S (Finset.nonempty_iff_ne_empty.mpr he)

end BourgadeHuang.EdgeCMS.Theorem65
