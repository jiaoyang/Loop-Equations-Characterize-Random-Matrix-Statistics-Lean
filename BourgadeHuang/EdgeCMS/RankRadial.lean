import BourgadeHuang.EdgeCMS.RankTransport
import BourgadeHuang.CMS.SectorialObstruction

/-! Reparametrization gives the Euler equation around any regular point. -/
noncomputable section
open scoped Topology
open Set Filter
namespace BourgadeHuang.EdgeCMS.LocalRank
open BourgadeHuang.CMS
set_option maxHeartbeats 1600000
variable {d : ℕ} {D : RankData d} {z y : Point d} {v : Vec d}

@[simp] theorem seg_one (z y : Point d) : seg z y 1 = y := by
  funext i
  simp [seg,complexAffineRay]

theorem seg_mem {r : ℝ} (hy : y ∈ Metric.ball z r) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    seg z y t ∈ Metric.ball z r := by
  rw [Metric.mem_ball,dist_eq_norm]
  have he : seg z y t - z = (t:ℂ) • (y-z) := by
    funext i
    simp [seg,complexAffineRay]
  rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt
    (by simpa [Metric.mem_ball,dist_eq_norm] using hy)

@[fun_prop] theorem continuous_seg (z y : Point d) : Continuous (seg z y) := by
  unfold seg complexAffineRay
  fun_prop

theorem rescale {g : ℝ → Vec d} (hg : Travels D z y v g)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    Travels D z (seg z y s) v (fun u => g (s*u)) := by
  refine ⟨hg.1.comp (continuous_const.mul continuous_id).continuousOn
    (fun u hu => ⟨mul_nonneg hs.1.le hu.1,(mul_le_of_le_one_right hs.1.le hu.2).trans hs.2.le⟩),
    by simp [hg.2.1],?_⟩
  intro t ht
  have hst : s*t ∈ Ioo (0:ℝ) 1 :=
    ⟨mul_pos hs.1 ht.1,(mul_le_of_le_one_right hs.1.le ht.2.le).trans_lt hs.2⟩
  have he : seg z (seg z y s) t = seg z y (s*t) := by
    funext i
    simp [seg,complexAffineRay]
    ring
  have hd := (hg.2.2 _ hst).scomp t ((hasDerivAt_id' t).const_mul s)
  rw [mul_one] at hd
  convert hd using 1
  funext S
  simp only [vel,he,Pi.smul_apply,Complex.real_smul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show seg z y s j-z j=(s:ℂ)*(y j-z j) by simp [seg,complexAffineRay]]
  simp only [mul_assoc]

def mat (D : RankData d) (i : Fin d) (z : Point d) : Matrix (J d) (J d) ℂ :=
  D.connection i z

def Euler (D : RankData d) (z : Point d) (F : Point d → Vec d) (y : Point d) :=
  ∀ S, (∑ j, (y j-z j)*coordinateObstruction (mat D) F j S y) = 0

theorem radial_exists (D : RankData d) (hz : CollisionFree z) (v : Vec d) :
    let F := endpoint D z v
    ∃ r : ℝ, 0 < r ∧ F z = v ∧
      ∀ y ∈ Metric.ball z r, CollisionFree y ∧ AnalyticAt ℂ F y ∧ Euler D z F y ∧
        ∀ g, Travels D z y 0 g → g 1 = 0 := by
  let F := endpoint D z v
  have hF := (segment_regular hz).mono (fun y hy =>
    transport D (z:=z) (p:=y) (fun t ht => by simpa only [clip_eq ht] using hy t) v)
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (inter_mem hF ((regular_isOpen d).mem_nhds hz))
  have init : F z = v := by
    have hh := (hu (Metric.mem_ball_self hr)).1.2.2.1 (fun _ => v)
      ⟨continuousOn_const,rfl,fun t _ => by rw [show vel D z z t v = 0 by funext S; simp [vel]]; exact hasDerivAt_const t v⟩
    exact hh.symm
  refine ⟨r/2,by positivity,init,?_⟩
  intro y hy
  have hy' := hu (Metric.ball_subset_ball (show r/2 ≤ r by linarith) hy)
  refine ⟨hy'.2,hy'.1.1,?_,hy'.1.2.2.2⟩
  let q := z + (2:ℂ) • (y-z)
  have hq : q ∈ Metric.ball z r := by
    rw [Metric.mem_ball,dist_eq_norm] at hy ⊢
    unfold q
    rw [add_sub_cancel_left,norm_smul,Complex.norm_ofNat]
    linarith
  have hmid : seg z q (1/2) = y := by
    funext i
    simp [seg,complexAffineRay,q]
  obtain ⟨g,hg⟩ := (hu hq).1.2.1
  have hm : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have he : g =ᶠ[𝓝 (1/2:ℝ)] (fun s => F (seg z q s)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hm] with s hs
    simpa only [mul_one] using (hu (seg_mem hq (Ioo_subset_Icc_self hs))).1.2.2.1 _ (rescale hg hs)
  intro S
  have han : AnalyticAt ℂ (fun w => F w S) (seg z q (1/2)) :=
    hmid.symm ▸ (analyticAt_pi_iff.mp hy'.1.1 S)
  have hd := (hasDerivAt_comp_complexAffineRay z (q-z) ((1/2:ℝ):ℂ) han).comp_ofReal
  have hh := (hasDerivAt_pi.mp (hg.2.2 _ hm) S).unique
    (hd.congr_of_eventuallyEq (he.mono fun _ h => congrFun h S))
  change vel D z q (1/2) (g (1/2)) S =
    ∑ j,(q j-z j)*coordDeriv j (fun w => F w S) (seg z q (1/2)) at hh
  rw [he.eq_of_nhds,vel,hmid] at hh
  have hqj (j : Fin d) : q j-z j=2*(y j-z j) := by simp [q]
  simp only [hqj,mul_assoc,← Finset.mul_sum] at hh
  simp only [coordinateObstruction,mat,mul_sub,Finset.sum_sub_distrib]
  linear_combination -hh/2

end BourgadeHuang.EdgeCMS.LocalRank
