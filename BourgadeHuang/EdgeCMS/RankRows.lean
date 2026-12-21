import BourgadeHuang.EdgeCMS.EdgeCommutator
import BourgadeHuang.CMS.WordDifferentiation
import BourgadeHuang.CMS.RadialJets
/-! Local edge system. Adapted from the corresponding BourgadeHuang.CMS
differential reduction on the whole collision-free locus. Row weights
record differential order bookkeeping only. -/
noncomputable section
open scoped BigOperators Topology
open Set Filter
namespace BourgadeHuang.EdgeCMS.LocalRank
open BourgadeHuang.CMS
set_option maxHeartbeats 1800000
inductive RowExpr (d : ℕ) where
  | coord (i : Fin d)
  | const (a : ℂ)
  | inverse (i j : Fin d) (hne : i≠j)
  | add (e f : RowExpr d)
  | mul (e f : RowExpr d)

namespace RowExpr

def eval {d : ℕ} : RowExpr d → Point d → ℂ
  | coord i,z => z i
  | const a,_ => a
  | inverse i j _,z => (z i-z j)⁻¹
  | add e f,z => e.eval z+f.eval z
  | mul e f,z => e.eval z*f.eval z

inductive RowWeight {d : ℕ} : ℕ → RowExpr d → Prop where
  | coord (i : Fin d) : RowWeight 2 (RowExpr.coord i)
  | const (a : ℂ) : RowWeight 0 (const a)
  | slope (a : ℂ) : RowWeight 3 (const a)
  | zero (n : ℕ) : RowWeight n (const 0)
  | inverse (i j : Fin d) (hne : i≠j) : RowWeight 1 (inverse i j hne)
  | add {n : ℕ} {e f : RowExpr d} : RowWeight n e → RowWeight n f → RowWeight n (add e f)
  | mul {n m : ℕ} {e f : RowExpr d} : RowWeight n e → RowWeight m f → RowWeight (n+m) (mul e f)

def derivative {d : ℕ} (k : Fin d) : RowExpr d → RowExpr d
  | coord i => const (if i=k then 1 else 0)
  | const _ => const 0
  | inverse i j hne => mul (const (-pairSlope k (i,j))) (mul (inverse i j hne) (inverse i j hne))
  | add e f => add (e.derivative k) (f.derivative k)
  | mul e f => add (mul (e.derivative k) f) (mul e (f.derivative k))

theorem weighted_derivative {d n : ℕ} {e : RowExpr d}
    (he : e.RowWeight n) (i : Fin d) : (e.derivative i).RowWeight (n+1) := by
  induction he with
  | coord i => exact RowWeight.slope _
  | slope a => exact RowWeight.zero _
  | const a => exact RowWeight.zero _
  | zero n => exact RowWeight.zero _
  | inverse j k hne =>
    exact (RowWeight.const _).mul ((RowWeight.inverse j k hne).mul (RowWeight.inverse j k hne))
  | add he hf ihe ihf => exact ihe.add ihf
  | @mul n m e f he hf ihe ihf =>
    have h1 := ihe.mul hf
    have h2 := he.mul ihf
    apply RowWeight.add
    · convert h1 using 1; omega
    · exact h2

theorem analyticAt_eval {d : ℕ} (e : RowExpr d) {z : Point d}
    (hz : CollisionFree z) : AnalyticAt ℂ e.eval z := by
  induction e with
  | coord j => exact analyticAt_coord z j
  | const a => exact analyticAt_const
  | inverse i j hne =>
    exact (((ContinuousLinearMap.proj (R := ℂ) i).analyticAt z).sub
      ((ContinuousLinearMap.proj (R := ℂ) j).analyticAt z)).inv (hz.sub_ne_zero hne)
  | add e f he hf => exact he.add hf
  | mul e f he hf => exact he.mul hf

theorem hasDerivAt_eval {d : ℕ} (e : RowExpr d) {z : Point d}
    (hz : CollisionFree z) (i : Fin d) :
    HasDerivAt (fun w => e.eval (Function.update z i w)) ((e.derivative i).eval z) (z i) := by
  induction e with
  | coord j => exact hasDerivAt_update_coord z i j
  | const a => exact hasDerivAt_const _ _
  | inverse j k hne =>
    have h := hasDerivAt_pairInverse z i (j,k) (hz.sub_ne_zero hne)
    convert h using 1
    simp only [derivative,eval]
    ring
  | add e f he hf => exact he.add hf
  | mul e f he hf =>
    simpa only [derivative,eval,Function.update_eq_self] using he.mul hf

theorem coordDeriv_eval {d : ℕ} (e : RowExpr d) {z : Point d}
    (hz : CollisionFree z) (i : Fin d) : coordDeriv i e.eval z=(e.derivative i).eval z :=
  (hasDerivAt_eval e hz i).deriv

def inverseGap {d : ℕ} (i j : Fin d) : RowExpr d :=
  if h : i=j then const 0 else inverse i j h

@[simp] theorem eval_inverseGap {d : ℕ} (i j : Fin d) (z : Point d) :
    (inverseGap i j).eval z=(z i-z j)⁻¹ := by
  by_cases h : i=j
  · subst j
    simp [inverseGap,eval]
  · simp [inverseGap,h,eval]

theorem weighted_inverseGap {d : ℕ} (i j : Fin d) :
    (inverseGap i j).RowWeight 1 := by
  by_cases h : i=j
  · simp only [inverseGap,dif_pos h]
    exact RowWeight.zero 1
  · simp only [inverseGap,dif_neg h]
    exact RowWeight.inverse i j h

def finSum {d : ℕ} : (n : ℕ) → (Fin n → RowExpr d) → RowExpr d
  | 0,_ => const 0
  | n+1,f => add (f 0) (finSum n (fun j => f j.succ))

@[simp] theorem eval_finSum {d n : ℕ} (f : Fin n → RowExpr d) (z : Point d) :
    (finSum n f).eval z=∑i,(f i).eval z := by
  induction n with
  | zero => simp [finSum,eval]
  | succ n ih => simp only [finSum,eval,ih,Fin.sum_univ_succ]

theorem weighted_finSum {d n k : ℕ} (f : Fin n → RowExpr d)
    (hf : ∀i,(f i).RowWeight k) : (finSum n f).RowWeight k := by
  induction n with
  | zero => exact RowWeight.zero k
  | succ n ih => exact (hf 0).add (ih _ (fun j => hf j.succ))


end RowExpr

def Regular (d : ℕ) := {z : Point d | CollisionFree z}
theorem regular_collisionFree {d : ℕ} {z : Point d} (h : z∈Regular d) : CollisionFree z := h

theorem regular_isOpen (d : ℕ) : IsOpen (Regular d) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have h : ∀ᶠ w : Point d in 𝓝 z, ∀ i j, i ≠ j → w i ≠ w j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : i = j
    · exact Eventually.of_forall fun _ h => (h he).elim
    have hn : ∀ᶠ w : Point d in 𝓝 z, w i - w j ≠ 0 := ((continuous_apply i).sub (continuous_apply j)).continuousAt.eventually_ne ((regular_collisionFree hz).sub_ne_zero he)
    exact hn.mono fun _ h _ => sub_ne_zero.mp h
  exact h.mono fun w hw i j hij => by_contra fun he => hw i j he hij

namespace RowExpr

abbrev LeibnizTerm (d : ℕ) := RowExpr d × List (Fin d)

def termSum {d : ℕ} : List (LeibnizTerm d) → (Point d → ℂ) → Point d → ℂ
  | [],_,_ => 0
  | (e,w)::ts,f,z => e.eval z*wordDerivative w f z+termSum ts f z

def stepTerms {d : ℕ} (i : Fin d) : List (LeibnizTerm d) → List (LeibnizTerm d)
  | [] => []
  | (e,w)::ts => (e.derivative i,w)::(e,i::w)::stepTerms i ts

def leibnizTerms {d : ℕ} (e : RowExpr d) : List (Fin d) → List (LeibnizTerm d)
  | [] => [(e,[])]
  | i::w => stepTerms i (leibnizTerms e w)

theorem analyticAt_termSum {d : ℕ} (ts : List (LeibnizTerm d)) {f : Point d → ℂ}
    {z : Point d} (hf : AnalyticAt ℂ f z) (hz : CollisionFree z) :
    AnalyticAt ℂ (termSum ts f) z := by
  induction ts with
  | nil => exact analyticAt_const
  | cons t ts ih => exact ((analyticAt_eval t.1 hz).mul (analyticAt_wordDerivative t.2 hf)).add ih

theorem coordDeriv_termSum {d : ℕ} (ts : List (LeibnizTerm d)) {f : Point d → ℂ}
    {z : Point d} (hf : AnalyticAt ℂ f z) (hz : CollisionFree z) (i : Fin d) :
    coordDeriv i (termSum ts f) z=termSum (stepTerms i ts) f z := by
  induction ts with
  | nil => simp [termSum,stepTerms,coordDeriv]
  | cons t ts ih =>
    rcases t with ⟨e,w⟩
    change coordDeriv i ((fun x => e.eval x*wordDerivative w f x)+(termSum ts f)) z=_
    rw [coordDeriv_add_analytic (f := fun x => e.eval x*wordDerivative w f x)
      (g := termSum ts f) ((analyticAt_eval e hz).mul (analyticAt_wordDerivative w hf))
      (analyticAt_termSum ts hf hz),coordDeriv_mul_analytic (analyticAt_eval e hz)
      (analyticAt_wordDerivative w hf),coordDeriv_eval e hz,ih]
    simp only [stepTerms,termSum,wordDerivative]
    ring

/-- Finite Leibniz expansion with actual derivatives and constructed terms. -/
theorem wordDerivative_mul_eval {d : ℕ} (e : RowExpr d) (w : List (Fin d))
    {U : Set (Point d)} (hU : IsOpen U) (hcf : ∀z∈U,CollisionFree z)
    {f : Point d → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    EqOn (wordDerivative w (fun z => e.eval z*f z)) (termSum (leibnizTerms e w) f) U := by
  induction w with
  | nil => intro z hz; simp [wordDerivative,leibnizTerms,termSum]
  | cons i w ih =>
    intro z hz
    change coordDeriv i (wordDerivative w (fun z => e.eval z*f z)) z=_
    rw [coordDeriv_congr_nhds (Filter.eventuallyEq_of_mem (hU.mem_nhds hz) ih),
      coordDeriv_termSum _ (hf z hz) (hcf z hz)]
    rfl

private theorem stepTerms_spec {d k : ℕ} {ts : List (LeibnizTerm d)} {w : List (Fin d)}
    (h : ∀e v,(e,v)∈ts→∃q,e.RowWeight q ∧ q+v.length=k ∧ v.Sublist w)
    (i : Fin d) :
    ∀e v,(e,v)∈stepTerms i ts→∃q,e.RowWeight q ∧ q+v.length=k+1 ∧ v.Sublist (i::w) := by
  induction ts with
  | nil => simp [stepTerms]
  | cons t ts ih =>
    rcases t with ⟨a,u⟩
    intro e v hm
    simp only [stepTerms,List.mem_cons,Prod.mk.injEq] at hm
    rcases hm with ⟨he,hv⟩ | ⟨he,hv⟩ | hm
    · subst e v
      obtain ⟨q,hq,hlen,hsub⟩ := h a u (List.mem_cons_self ..)
      exact ⟨q+1,weighted_derivative hq i,by omega,hsub.cons i⟩
    · subst e v
      obtain ⟨q,hq,hlen,hsub⟩ := h a u (List.mem_cons_self ..)
      exact ⟨q,hq,by simpa only [List.length_cons] using congrArg (·+1) hlen,hsub.cons_cons i⟩
    · exact ih (fun e v hv => h e v (List.mem_cons_of_mem _ hv)) e v hm

/-- Each Leibniz term has the exact total gap-weight plus derivative order, and
its derivative word is a subword of the original word. -/
theorem leibnizTerms_spec {d k : ℕ} {e : RowExpr d} (he : e.RowWeight k)
    (w : List (Fin d)) :
    ∀a v,(a,v)∈leibnizTerms e w→∃q,a.RowWeight q ∧ q+v.length=k+w.length ∧ v.Sublist w := by
  induction w with
  | nil =>
    intro a v hm
    simp only [leibnizTerms,List.mem_singleton,Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    exact ⟨k,he,rfl,List.Sublist.refl []⟩
  | cons i w ih =>
    simpa only [List.length_cons,Nat.add_assoc] using stepTerms_spec ih i


theorem termSum_append {d : ℕ} (ts us : List (LeibnizTerm d)) (f : Point d → ℂ) (z : Point d) :
    termSum (ts++us) f z=termSum ts f z+termSum us f z := by
  induction ts with
  | nil => simp [termSum]
  | cons t ts ih => simp only [List.cons_append,termSum,ih,add_assoc]

def scaleTerms {d : ℕ} (a : RowExpr d) (ts : List (LeibnizTerm d)) : List (LeibnizTerm d) :=
  ts.map (fun t => (mul a t.1,t.2))

theorem termSum_scaleTerms {d : ℕ} (a : RowExpr d) (ts : List (LeibnizTerm d))
    (f : Point d → ℂ) (z : Point d) : termSum (scaleTerms a ts) f z=a.eval z*termSum ts f z := by
  induction ts with
  | nil => simp [scaleTerms,termSum]
  | cons t ts ih =>
    simp only [scaleTerms,List.map_cons,termSum,eval] at ih ⊢
    rw [ih]
    ring

def appendWordTerms {d : ℕ} (v : List (Fin d)) (ts : List (LeibnizTerm d)) : List (LeibnizTerm d) :=
  ts.map (fun t => (t.1,t.2++v))

theorem termSum_appendWordTerms {d : ℕ} (v : List (Fin d)) (ts : List (LeibnizTerm d))
    (f : Point d → ℂ) (z : Point d) :
    termSum (appendWordTerms v ts) f z=termSum ts (wordDerivative v f) z := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [appendWordTerms,List.map_cons,termSum,wordDerivative_append] at ih ⊢
    rw [ih]

theorem wordDerivative_mul_word {d : ℕ} (e : RowExpr d) (u v : List (Fin d))
    {U : Set (Point d)} (hU : IsOpen U) (hcf : ∀z∈U,CollisionFree z)
    {f : Point d → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    EqOn (wordDerivative u (fun z => e.eval z*wordDerivative v f z))
      (termSum (appendWordTerms v (leibnizTerms e u)) f) U := by
  intro z hz
  rw [termSum_appendWordTerms]
  exact wordDerivative_mul_eval e u hU hcf (fun w hw => analyticAt_wordDerivative v (hf w hw)) hz


def expandTerms {d : ℕ} (u : List (Fin d)) : List (LeibnizTerm d) → List (LeibnizTerm d)
  | [] => []
  | (e,v)::ts => appendWordTerms v (leibnizTerms e u)++expandTerms u ts

theorem wordDerivative_termSum {d : ℕ} (u : List (Fin d)) (ts : List (LeibnizTerm d))
    {U : Set (Point d)} (hU : IsOpen U) (hcf : ∀z∈U,CollisionFree z)
    {f : Point d → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    EqOn (wordDerivative u (termSum ts f)) (termSum (expandTerms u ts) f) U := by
  induction ts with
  | nil =>
    intro z hz
    have h := wordDerivative_const_mul u (0:ℂ) hU hf hz
    simpa only [zero_mul,termSum,expandTerms] using h
  | cons t ts ih =>
    rcases t with ⟨e,v⟩
    intro z hz
    change wordDerivative u ((fun x => e.eval x*wordDerivative v f x)+termSum ts f) z=_
    rw [wordDerivative_add u hU (f := fun x => e.eval x*wordDerivative v f x)
      (g := termSum ts f)
      (fun x hx => (analyticAt_eval e (hcf x hx)).mul (analyticAt_wordDerivative v (hf x hx)))
      (fun x hx => analyticAt_termSum ts (hf x hx) (hcf x hx)) hz]
    change wordDerivative u (fun x => e.eval x*wordDerivative v f x) z+wordDerivative u (termSum ts f) z=_
    rw [wordDerivative_mul_word e u v hU hcf hf hz,ih hz]
    exact (termSum_append _ _ f z).symm

def finTerms {d : ℕ} : (n : ℕ) → (Fin n → List (LeibnizTerm d)) → List (LeibnizTerm d)
  | 0,_ => []
  | n+1,f => f 0++finTerms n (fun j => f j.succ)

theorem termSum_finTerms {d n : ℕ} (t : Fin n → List (LeibnizTerm d))
    (f : Point d → ℂ) (z : Point d) : termSum (finTerms n t) f z=∑j,termSum (t j) f z := by
  induction n with
  | zero => simp [finTerms,termSum]
  | succ n ih => simp only [finTerms,termSum_append,ih,Fin.sum_univ_succ]

end RowExpr
open RowExpr

structure RankData (d : ℕ) where
  phase : Fin d → ℂ
  first : Fin d → Fin d → RowExpr d
  scalar : Fin d → RowExpr d
  first_weighted : ∀i j,(first i j).RowWeight 1
  scalar_weighted : ∀i,(scalar i).RowWeight 2

namespace RankData

def operator {d : ℕ} (D : RankData d) (i : Fin d) (f : Point d → ℂ) (z : Point d) : ℂ :=
  secondPartial i f z+D.phase i*coordDeriv i f z+
    (∑j,(D.first i j).eval z*coordDeriv j f z)+(D.scalar i).eval z*f z

def IsSolution {d : ℕ} (D : RankData d) (f : Point d → ℂ) : Prop :=
  AnalyticOnNhd ℂ f (Regular d) ∧ ∀z∈Regular d,∀i,D.operator i f z=0


def general {d : ℕ} (β : ℂ) (c : Fin d → ℂ) : RankData d where
  phase _ := 0
  first i j := if j=i then
    .mul (.const (2/β)) (finSum d (fun k => .mul (.const (c i*c k)) (RowExpr.inverseGap i k)))
    else .mul (.const (-(2/β)*c i^2)) (RowExpr.inverseGap i j)
  scalar i := .mul (.const (-(c i^2))) (.coord i)
  first_weighted := by
    intro i j
    split
    · exact (RowWeight.const _).mul (weighted_finSum _ (fun k =>
        (RowWeight.const _).mul (weighted_inverseGap _ _)))
    · exact (RowWeight.const _).mul (weighted_inverseGap _ _)
  scalar_weighted i := (RowWeight.const _).mul (RowWeight.coord _)

theorem operator_general {d : ℕ} (β : ℂ) (c : Fin d → ℂ) (i : Fin d)
    (f : Point d → ℂ) : (general β c).operator i f=edgeOperator β c i f := by
  funext z
  unfold operator edgeOperator
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [general,RowExpr.eval,if_true,eval_finSum,eval_inverseGap,zero_mul,add_zero]
  rw [←Finset.add_sum_erase _ (fun k => c i*c k*(z i-z k)⁻¹) (Finset.mem_univ i)]
  simp only [sub_self,inv_zero,mul_zero,zero_add]
  rw [mul_assoc (2/β),Finset.sum_mul,Finset.mul_sum,Finset.mul_sum]
  have he : (∑ k ∈ Finset.univ.erase i, (2/β)*(c i*c k*(z i-z k)⁻¹*coordDeriv i f z)) +
      (∑ k ∈ Finset.univ.erase i, (if k=i then
        RowExpr.mul (.const (2/β)) (finSum d (fun j => .mul (.const (c i*c j)) (RowExpr.inverseGap i j)))
        else RowExpr.mul (.const (-(2/β)*c i^2)) (RowExpr.inverseGap i k)).eval z*coordDeriv k f z) =
      ∑ k ∈ Finset.univ.erase i, (2/β)*((c i*c k*coordDeriv i f z-c i^2*coordDeriv k f z)/(z i-z k)) := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [if_neg (Finset.ne_of_mem_erase hk)]
    simp only [RowExpr.eval,eval_inverseGap]
    ring
  rw [he]
  ring

def remainderTerms {d : ℕ} (D : RankData d) (i : Fin d) : List (LeibnizTerm d) :=
  finTerms d (fun j => [(D.first i j,[j])])++[(D.scalar i,[])]

theorem termSum_remainderTerms {d : ℕ} (D : RankData d) (i : Fin d)
    (f : Point d → ℂ) (z : Point d) :
    termSum (D.remainderTerms i) f z=
      (∑j,(D.first i j).eval z*coordDeriv j f z)+(D.scalar i).eval z*f z := by
  simp only [remainderTerms,termSum_append,termSum_finTerms,termSum,wordDerivative,add_zero]

theorem secondPartial_eq_remainder {d : ℕ} {D : RankData d} {f : Point d → ℂ}
    (hf : D.IsSolution f) (i : Fin d) :
    EqOn (secondPartial i f)
      (fun z => -(D.phase i)*coordDeriv i f z-termSum (D.remainderTerms i) f z) (Regular d) := by
  intro z hz
  have h := hf.2 z hz i
  dsimp only
  rw [termSum_remainderTerms]
  unfold operator at h
  linear_combination h

/-- Every differentiated row has a constructed finite Leibniz expansion; no
independent jet or differentiation hypothesis is used. -/
theorem wordDerivative_secondPartial_eq {d : ℕ} {D : RankData d} {f : Point d → ℂ}
    (hf : D.IsSolution f) (i : Fin d) (u : List (Fin d)) :
    EqOn (wordDerivative u (secondPartial i f))
      (fun z => -(D.phase i)*wordDerivative u (coordDeriv i f) z-
        termSum (expandTerms u (D.remainderTerms i)) f z) (Regular d) := by
  intro z hz
  dsimp only
  rw [wordDerivative_congr u (regular_isOpen d) (secondPartial_eq_remainder hf i) hz]
  have h1 : AnalyticOnNhd ℂ (fun z => -(D.phase i)*coordDeriv i f z) (Regular d) :=
    analyticOnNhd_const.mul (analyticOnNhd_coordDeriv hf.1 i)
  have h2 : AnalyticOnNhd ℂ (fun z => -(termSum (D.remainderTerms i) f z)) (Regular d) :=
    fun z hz => (analyticAt_termSum _ (hf.1 z hz) (regular_collisionFree hz)).neg
  change wordDerivative u ((fun z => -(D.phase i)*coordDeriv i f z)+
    (fun z => -(termSum (D.remainderTerms i) f z))) z=_
  rw [wordDerivative_add u (regular_isOpen d) h1 h2 hz]
  change wordDerivative u (fun z => -(D.phase i)*coordDeriv i f z) z+
    wordDerivative u (fun z => -(termSum (D.remainderTerms i) f z)) z=_
  rw [wordDerivative_const_mul u _ (regular_isOpen d) (analyticOnNhd_coordDeriv hf.1 i) hz]
  have hneg := wordDerivative_const_mul u (-1:ℂ) (regular_isOpen d)
    (fun z hz => analyticAt_termSum (D.remainderTerms i) (hf.1 z hz) (regular_collisionFree hz)) hz
  simp only [neg_one_mul] at hneg
  rw [hneg,wordDerivative_termSum u _ (regular_isOpen d)
    (fun _ hz => regular_collisionFree hz) hf.1 hz]
  ring

/-- One repeated-coordinate word is reduced using the actual PDE after moving
the repeated pair together by analytic mixed-derivative symmetry. -/
theorem wordDerivative_extra_eq {d : ℕ} {D : RankData d} {f : Point d → ℂ}
    (hf : D.IsSolution f) (i : Fin d) (u : List (Fin d)) (hi : i∈u) :
    EqOn (wordDerivative (i::u) f)
      (fun z => -(D.phase i)*wordDerivative u f z-
        termSum (expandTerms (u.erase i) (D.remainderTerms i)) f z) (Regular d) := by
  have hp : (i::u).Perm (u.erase i++[i,i]) := by
    apply (List.Perm.cons i (List.perm_cons_erase hi)).trans
    simpa only [List.cons_append,List.nil_append] using (List.perm_append_comm : ([i,i]++u.erase i).Perm (u.erase i++[i,i]))
  have hq : u.Perm (u.erase i++[i]) :=
    (List.perm_cons_erase hi).trans (by simpa using (List.perm_append_comm : ([i]++u.erase i).Perm (u.erase i++[i])))
  intro z hz
  rw [wordDerivative_perm hp (regular_isOpen d) hf.1 hz,wordDerivative_append]
  change wordDerivative (u.erase i) (secondPartial i f) z=_
  rw [wordDerivative_secondPartial_eq hf i (u.erase i) hz]
  have hh := wordDerivative_perm hq (regular_isOpen d) hf.1 hz
  rw [wordDerivative_append] at hh
  change wordDerivative u f z=wordDerivative (u.erase i) (coordDeriv i f) z at hh
  dsimp only
  rw [← hh]

end RankData

end BourgadeHuang.EdgeCMS.LocalRank
