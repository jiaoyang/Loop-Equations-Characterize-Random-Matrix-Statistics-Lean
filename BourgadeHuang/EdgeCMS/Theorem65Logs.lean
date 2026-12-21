import BourgadeHuang.EdgeCMS.Theorem65
import BourgadeHuang.EdgeCMS.PhysicalGauge

/-! Holomorphic choices of all signed pair logarithms on the stated sectors.
For differences use (√x - √y)(√x + √y) = x - y. -/
noncomputable section
namespace BourgadeHuang.EdgeCMS.Theorem65
open BourgadeHuang.CMS
set_option maxHeartbeats 1000000

def signedLog {d : ℕ} (i j : Fin d) (s t : Bool) (z : Point d) :=
  Complex.log (signValue s) +
    if s=t then Complex.log (root (z i)+root (z j))
    else Complex.log (z i-z j) - Complex.log (root (z i)+root (z j))

theorem signedLog_spec {d : ℕ} (i j : Fin d) (s t : Bool)
    {z : Point d} (hz : z ∈ PhysicalRootDomain d) (hij : (z i-z j) ∈ Complex.slitPlane) :
    AnalyticAt ℂ (signedLog i j s t) z ∧
    Complex.exp (signedLog i j s t z) = signValue s*root (z i)+signValue t*root (z j) := by
  have hs := rootSum_slit hz i j
  have hr (k : Fin d) : AnalyticAt ℂ (fun w => root (w k)) z :=
    (analyticAt_root (hz k)).comp (f:=fun w : Point d => w k) (analyticAt_coord z k)
  have hsum := ((hr i).add (hr j)).clog hs
  have hg := ((analyticAt_coord z i).sub (analyticAt_coord z j)).clog hij
  have hsign : signValue s ≠ 0 := by cases s <;> simp
  have hratio : (z i-z j)/(root (z i)+root (z j)) = root (z i)-root (z j) := by
    rw [div_eq_iff (Complex.slitPlane_ne_zero hs),mul_comm,←sq_sub_sq,
      root_sq (Complex.slitPlane_ne_zero (hz i)),root_sq (Complex.slitPlane_ne_zero (hz j))]
  constructor
  · by_cases h : s=t
    · unfold signedLog; simp only [if_pos h]
      exact analyticAt_const.add hsum
    · unfold signedLog; simp only [if_neg h]
      exact analyticAt_const.add (hg.sub hsum)
  · rw [signedLog,Complex.exp_add,Complex.exp_log hsign]
    split
    next h => rw [Complex.exp_log (Complex.slitPlane_ne_zero hs),h,mul_add]
    next h =>
      rw [Complex.exp_sub,Complex.exp_log (Complex.slitPlane_ne_zero hij),
        Complex.exp_log (Complex.slitPlane_ne_zero hs),hratio]
      have hneg : signValue t = -signValue s := by cases s <;> cases t <;> simp_all
      rw [hneg]
      ring

def sectorLogs (n m : ℕ) : Logs (n+m) :=
  fun σ i j => signedLog i j (σ i) (if i.val < n ∧ n ≤ j.val then !(σ j) else σ j)

theorem sector_logs (n m : ℕ) (τ : Signs (n+m)) {D : ℝ} (hD : 0<D) :
    LogBranches n m (sector τ D) (sectorLogs n m) := by
  intro σ i j hij
  have hs (w : Point (n+m)) (hw : w ∈ sector τ D) :=
    signedLog_spec i j (σ i) (if i.val < n ∧ n ≤ j.val then !(σ j) else σ j)
      (z:=w) (fun k => Or.inl (hD.trans (hw.2.1 k))) (Or.inl (hD.trans (hw.2.2 i j hij)))
  refine ⟨fun w hw => (hs w hw).1,?_⟩
  intro w hw
  rw [sectorLogs,(hs w hw).2]
  simp only [pairBase]
  split
  · cases σ j <;> simp [sub_eq_add_neg]
  · rfl

end BourgadeHuang.EdgeCMS.Theorem65
