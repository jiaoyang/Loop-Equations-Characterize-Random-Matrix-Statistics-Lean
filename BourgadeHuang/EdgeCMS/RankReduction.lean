import BourgadeHuang.EdgeCMS.RankRows
/-! Local edge system. Adapted from the corresponding BourgadeHuang.CMS
differential reduction on the whole collision-free locus. Row weights
record differential order bookkeeping only. -/
noncomputable section
open scoped BigOperators Topology
open Set Filter
namespace BourgadeHuang.EdgeCMS.LocalRank
open BourgadeHuang.CMS
set_option maxHeartbeats 1800000
section
open RowExpr

namespace RowExpr

theorem mem_finTerms_iff {d n : ℕ} (f : Fin n → List (LeibnizTerm d)) (t : LeibnizTerm d) :
    t∈finTerms n f ↔ ∃j,t∈f j := by
  induction n with
  | zero => simp [finTerms]
  | succ n ih =>
    simp only [finTerms,List.mem_append,ih]
    constructor
    · rintro (h|⟨j,hj⟩)
      · exact ⟨0,h⟩
      · exact ⟨j.succ,hj⟩
    · rintro ⟨j,hj⟩
      refine Fin.cases (fun h => Or.inl h) (fun k h => Or.inr ⟨k,h⟩) j hj

theorem mem_expandTerms {d : ℕ} (u : List (Fin d)) (ts : List (LeibnizTerm d))
    {e : RowExpr d} {v : List (Fin d)} (hm : (e,v)∈expandTerms u ts) :
    ∃a w,(a,w)∈ts ∧ ∃t,(e,t)∈leibnizTerms a u ∧ v=t++w := by
  induction ts with
  | nil => simp [expandTerms] at hm
  | cons aw ts ih =>
    rcases aw with ⟨a,w⟩
    simp only [expandTerms,List.mem_append] at hm
    rcases hm with hm|hm
    · obtain ⟨⟨b,t⟩,ht,heq⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl,rfl⟩
      exact ⟨a,w,List.mem_cons_self ..,t,ht,rfl⟩
    · obtain ⟨a,w,haw,t,ht,hv⟩ := ih hm
      exact ⟨a,w,List.mem_cons_of_mem _ haw,t,ht,hv⟩

/-- A finite termwise replacement preserves the actual sum and any stated
property of its coefficient/word pairs. -/
theorem exists_termSum_replacement {d : ℕ} (ts : List (LeibnizTerm d))
    (P : RowExpr d → List (Fin d) → Prop) (S : (Point d → ℂ) → Prop)
    (h : ∀e v,(e,v)∈ts→∃us,
      (∀a w,(a,w)∈us→P a w) ∧
      ∀f,S f→EqOn (fun z => e.eval z*wordDerivative v f z) (termSum us f) (Regular d)) :
    ∃us,(∀a w,(a,w)∈us→P a w) ∧
      ∀f,S f→EqOn (termSum ts f) (termSum us f) (Regular d) := by
  induction ts with
  | nil => exact ⟨[],by simp,fun _ _ _ _ => rfl⟩
  | cons t ts ih =>
    rcases t with ⟨e,v⟩
    obtain ⟨us,hus,heq⟩ := h e v (List.mem_cons_self ..)
    obtain ⟨vs,hvs,hveq⟩ := ih (fun a w hm => h a w (List.mem_cons_of_mem _ hm))
    refine ⟨us++vs,?_,?_⟩
    · intro a w hm
      exact (List.mem_append.mp hm).elim (hus a w) (hvs a w)
    · intro f hf z hz
      change e.eval z*wordDerivative v f z+termSum ts f z=_
      have hh := heq f hf hz
      dsimp only at hh
      rw [hh,hveq f hf hz,termSum_append]

end RowExpr

namespace RankData

theorem remainderTerms_spec {d : ℕ} (D : RankData d) (i : Fin d)
    {e : RowExpr d} {v : List (Fin d)} (hm : (e,v)∈D.remainderTerms i) :
    (∃j,e=D.first i j ∧ v=[j]) ∨ (e=D.scalar i ∧ v=[]) := by
  simp only [remainderTerms,List.mem_append,mem_finTerms_iff,List.mem_singleton,
    Prod.mk.injEq] at hm
  exact hm

/-- A differentiated remainder is either a differentiated scalar term or a
first-order term with one appended coordinate. The remaining word is always a
subword of the differentiating word. -/
theorem expanded_remainder_spec {d : ℕ} (D : RankData d) (i : Fin d)
    (u : List (Fin d)) {e : RowExpr d} {v : List (Fin d)}
    (hm : (e,v)∈expandTerms u (D.remainderTerms i)) :
    ∃t q,t.Sublist u ∧ e.RowWeight q ∧
      ((v=t ∧ q+t.length=2+u.length) ∨
       (∃j,v=t++[j] ∧ q+t.length=1+u.length)) := by
  obtain ⟨a,w,haw,t,ht,rfl⟩ := mem_expandTerms u _ hm
  rcases D.remainderTerms_spec i haw with ⟨j,rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨q,hq,hlen,hsub⟩ := leibnizTerms_spec (D.first_weighted i j) u e t ht
    exact ⟨t,q,hsub,hq,Or.inr ⟨j,rfl,hlen⟩⟩
  · obtain ⟨q,hq,hlen,hsub⟩ := leibnizTerms_spec (D.scalar_weighted i) u e t ht
    exact ⟨t,q,hsub,hq,Or.inl ⟨by simp,hlen⟩⟩

/-- The two formal orders retained by square-free reduction. -/
def NormalTerm {d : ℕ} (n : ℕ) (e : RowExpr d) (v : List (Fin d)) : Prop :=
  v.Nodup ∧ ∃q,e.RowWeight q ∧ ((q+v.length=n ∧ v≠[]) ∨ q+v.length=n+1)

/-- A correction has positive formal weight, which controls the number of derivatives. -/
def CorrectionTerm {d : ℕ} (n : ℕ) (e : RowExpr d) (v : List (Fin d)) : Prop :=
  v.Nodup ∧ ∃q,e.RowWeight q ∧ 1≤q ∧ ((q+v.length=n ∧ v≠[]) ∨ q+v.length=n+1)

theorem CorrectionTerm.normal {d n : ℕ} {e : RowExpr d} {v : List (Fin d)}
    (h : CorrectionTerm n e v) : NormalTerm n e v := by
  obtain ⟨hv,q,hq,_,hdeg⟩ := h
  exact ⟨hv,q,hq,hdeg⟩

theorem CorrectionTerm.degree_le {d n : ℕ} {e : RowExpr d} {v : List (Fin d)}
    (h : CorrectionTerm n e v) : v.length≤n := by
  obtain ⟨_,q,_,hq,hdeg⟩ := h
  omega


private theorem normalize_remainder {d : ℕ} (D : RankData d)
    (u : List (Fin d)) (hu : u.Nodup) (i : Fin d) (hi : i∈u)
    (ih : ∀t : List (Fin d),t.length<u.length→t.Nodup→∀j : Fin d,
      ∃ts,(∀a v,(a,v)∈ts→NormalTerm t.length a v) ∧
      ∀f,D.IsSolution f→EqOn (wordDerivative (j::t) f) (termSum ts f) (Regular d)) :
    ∃ts,(∀a v,(a,v)∈ts→CorrectionTerm u.length a v) ∧
      ∀f,D.IsSolution f→EqOn (termSum (expandTerms (u.erase i) (D.remainderTerms i)) f)
        (termSum ts f) (Regular d) := by
  apply exists_termSum_replacement _ (CorrectionTerm u.length) D.IsSolution
  intro e v hm
  obtain ⟨t,q,ht,hq,hv⟩ := D.expanded_remainder_spec i (u.erase i) hm
  have htlen := ht.length_le
  have herase := List.length_erase_of_mem hi
  have hun : 0<u.length := List.length_pos_of_mem hi
  have htn : t.Nodup := ht.nodup (List.Nodup.erase i hu)
  have htlt : t.length<u.length := by omega
  rcases hv with ⟨rfl,hdeg⟩|⟨j,rfl,hdeg⟩
  · refine ⟨[(e,v)],?_,?_⟩
    · intro a w hm
      simp only [List.mem_singleton,Prod.mk.injEq] at hm
      rcases hm with ⟨rfl,rfl⟩
      exact ⟨htn,q,hq,by omega,Or.inr (by omega)⟩
    · intro f hf z hz
      simp only [termSum,add_zero]
  · obtain ⟨ts,hts,heq⟩ := ih t htlt htn j
    refine ⟨scaleTerms e ts,?_,?_⟩
    · intro a w hm
      obtain ⟨⟨b,v⟩,hb,he⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at he
      rcases he with ⟨rfl,rfl⟩
      obtain ⟨hv,k,hk,hkd⟩ := hts b v hb
      refine ⟨hv,q+k,RowWeight.mul hq hk,by omega,?_⟩
      rcases hkd with hkd|hkd
      · exact Or.inl ⟨by omega,hkd.2⟩
      · exact Or.inr (by omega)
    · intro f hf z hz
      dsimp only
      rw [termSum_scaleTerms]
      have hp : (t++[j]).Perm (j::t) := by
        simp only [List.singleton_append] at *
        exact List.perm_append_comm
      rw [wordDerivative_perm hp (regular_isOpen d) hf.1 hz,heq f hf hz]

/-- Every extra derivative of a square-free word has a finite square-free
normal form. The construction depends only on the differential equations,
not on the chosen analytic solution. -/
theorem exists_extra_normalForm {d : ℕ} (D : RankData d)
    (u : List (Fin d)) (hu : u.Nodup) (i : Fin d) :
    ∃ts,(∀a v,(a,v)∈ts→NormalTerm u.length a v) ∧
      ∀f,D.IsSolution f→EqOn (wordDerivative (i::u) f) (termSum ts f) (Regular d) := by
  suffices hall : ∀n,∀u : List (Fin d),u.length=n→u.Nodup→∀i : Fin d,
      ∃ts,(∀a v,(a,v)∈ts→NormalTerm u.length a v) ∧
      ∀f,D.IsSolution f→EqOn (wordDerivative (i::u) f) (termSum ts f) (Regular d) from
    hall u.length u rfl hu i
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hn hu i
    by_cases hi : i∈u
    · obtain ⟨ts,hts,heq⟩ := normalize_remainder D u hu i hi (by
        intro t ht htn j
        exact ih t.length (by omega) t rfl htn j)
      refine ⟨(RowExpr.const (-(D.phase i)),u)::scaleTerms (RowExpr.const (-1)) ts,?_,?_⟩
      · intro a v hm
        simp only [List.mem_cons,Prod.mk.injEq] at hm
        rcases hm with ⟨rfl,rfl⟩|hm
        · exact ⟨hu,0,RowWeight.const _,Or.inl ⟨by omega,by intro hnil; simp [hnil] at hi⟩⟩
        · obtain ⟨⟨b,w⟩,hb,he⟩ := List.mem_map.mp hm
          simp only [Prod.mk.injEq] at he
          rcases he with ⟨rfl,rfl⟩
          obtain ⟨hw,k,hk,_,hdeg⟩ := hts b w hb
          exact ⟨hw,0+k,RowWeight.mul (RowWeight.const _) hk,by simpa using hdeg⟩
      · intro f hf z hz
        rw [wordDerivative_extra_eq hf i u hi hz]
        dsimp only
        rw [heq f hf hz]
        simp only [termSum,termSum_scaleTerms,RowExpr.eval]
        ring
    · refine ⟨[(RowExpr.const 1,i::u)],?_,?_⟩
      · intro a v hm
        simp only [List.mem_singleton,Prod.mk.injEq] at hm
        rcases hm with ⟨rfl,rfl⟩
        exact ⟨List.nodup_cons.mpr ⟨hi,hu⟩,0,RowWeight.const _,Or.inr (by simp)⟩
      · intro f hf z hz
        simp only [termSum,RowExpr.eval,one_mul,add_zero]

/-- For a repeated coordinate the diagonal term is explicit. Every remaining
order-zero radial coefficient strictly lowers the derivative degree. -/
theorem exists_repeated_normalForm {d : ℕ} (D : RankData d)
    (u : List (Fin d)) (hu : u.Nodup) (i : Fin d) (hi : i∈u) :
    ∃ts,(∀a v,(a,v)∈ts→CorrectionTerm u.length a v) ∧
      ∀f,D.IsSolution f→EqOn (wordDerivative (i::u) f)
        (fun z => -(D.phase i)*wordDerivative u f z-termSum ts f z) (Regular d) := by
  obtain ⟨ts,hts,heq⟩ := normalize_remainder D u hu i hi
    (fun t _ htn j => D.exists_extra_normalForm t htn j)
  refine ⟨ts,hts,?_⟩
  intro f hf z hz
  rw [wordDerivative_extra_eq hf i u hi hz]
  dsimp only
  rw [heq f hf hz]

end RankData
end

section
open RowExpr

/-- One explicit left multiple of an actual differential-equation row. -/
structure DifferentialResidualTerm (d : ℕ) where
  coefficient : RowExpr d
  word : List (Fin d)
  source : Fin d

namespace RankData
variable {d : ℕ} (D : RankData d)

theorem analyticAt_operator {f : Point d → ℂ} {z : Point d}
    (hf : AnalyticAt ℂ f z) (hz : CollisionFree z) (i : Fin d) :
    AnalyticAt ℂ (D.operator i f) z := by
  unfold operator
  apply AnalyticAt.add
  · apply AnalyticAt.add
    · exact (analyticAt_coordDeriv (analyticAt_coordDeriv hf i) i).add
        (analyticAt_const.mul (analyticAt_coordDeriv hf i))
    · exact Finset.analyticAt_sum _ (fun j _=>
        (RowExpr.analyticAt_eval _ hz).mul (analyticAt_coordDeriv hf j))
  · exact (RowExpr.analyticAt_eval _ hz).mul hf

/-- The finite explicit residual, evaluated on an arbitrary analytic test. -/
def residualSum : List (DifferentialResidualTerm d) → (Point d → ℂ) → Point d → ℂ
  | [],_,_=>0
  | t::ts,f,z=>t.coefficient.eval z*wordDerivative t.word (D.operator t.source f) z+
      residualSum ts f z

@[simp] theorem residualSum_nil (f : Point d → ℂ) (z : Point d) :
    D.residualSum [] f z=0 := rfl

@[simp] theorem residualSum_cons (t : DifferentialResidualTerm d)
    (ts : List (DifferentialResidualTerm d)) (f : Point d → ℂ) (z : Point d) :
    D.residualSum (t::ts) f z=t.coefficient.eval z*wordDerivative t.word (D.operator t.source f) z+
      D.residualSum ts f z := rfl

theorem residualSum_append (ts us : List (DifferentialResidualTerm d))
    (f : Point d → ℂ) (z : Point d) :
    D.residualSum (ts++us) f z=D.residualSum ts f z+D.residualSum us f z := by
  induction ts with
  | nil=>simp [residualSum]
  | cons t ts ih=>simp only [List.cons_append,residualSum,ih,add_assoc]

def scaleResiduals (a : RowExpr d) (ts : List (DifferentialResidualTerm d)) :
    List (DifferentialResidualTerm d) := ts.map (fun t=>{t with coefficient:=.mul a t.coefficient})

theorem residualSum_scaleResiduals (a : RowExpr d) (ts : List (DifferentialResidualTerm d))
    (f : Point d → ℂ) (z : Point d) :
    D.residualSum (scaleResiduals a ts) f z=a.eval z*D.residualSum ts f z := by
  induction ts with
  | nil=>simp [scaleResiduals,residualSum]
  | cons t ts ih=>
    simp only [scaleResiduals,List.map_cons,residualSum,RowExpr.eval] at ih ⊢
    rw [ih]
    ring

def stepResiduals (i : Fin d) : List (DifferentialResidualTerm d) → List (DifferentialResidualTerm d)
  | []=>[]
  | t::ts=>{t with coefficient:=t.coefficient.derivative i}::{t with word:=i::t.word}::stepResiduals i ts

theorem analyticAt_residualSum (ts : List (DifferentialResidualTerm d))
    {f : Point d → ℂ} {z : Point d} (hf : AnalyticAt ℂ f z) (hz : CollisionFree z) :
    AnalyticAt ℂ (D.residualSum ts f) z := by
  induction ts with
  | nil=>exact analyticAt_const
  | cons t ts ih=>exact ((RowExpr.analyticAt_eval _ hz).mul
      (analyticAt_wordDerivative _ (D.analyticAt_operator hf hz _))).add ih

theorem coordDeriv_residualSum (ts : List (DifferentialResidualTerm d))
    {f : Point d → ℂ} {z : Point d} (hf : AnalyticAt ℂ f z) (hz : CollisionFree z) (i : Fin d) :
    coordDeriv i (D.residualSum ts f) z=D.residualSum (stepResiduals i ts) f z := by
  induction ts with
  | nil=>simp [residualSum,stepResiduals,coordDeriv]
  | cons t ts ih=>
    change coordDeriv i ((fun w=>t.coefficient.eval w*wordDerivative t.word (D.operator t.source f) w)+
      D.residualSum ts f) z=_
    rw [coordDeriv_add_analytic
      (f:=fun w=>t.coefficient.eval w*wordDerivative t.word (D.operator t.source f) w)
      (g:=D.residualSum ts f)
      ((RowExpr.analyticAt_eval _ hz).mul (analyticAt_wordDerivative _ (D.analyticAt_operator hf hz _)))
      (D.analyticAt_residualSum ts hf hz),coordDeriv_mul_analytic (RowExpr.analyticAt_eval _ hz)
      (analyticAt_wordDerivative _ (D.analyticAt_operator hf hz _)),RowExpr.coordDeriv_eval _ hz,ih]
    simp only [stepResiduals,residualSum,wordDerivative]
    ring

/-- Differentiate the stored residual without discarding its PDE source. -/
def expandResiduals : List (Fin d) → List (DifferentialResidualTerm d) → List (DifferentialResidualTerm d)
  | [],rs=>rs
  | i::u,rs=>stepResiduals i (expandResiduals u rs)

theorem wordDerivative_residualSum (u : List (Fin d)) (rs : List (DifferentialResidualTerm d))
    {f : Point d → ℂ} (hf : AnalyticOnNhd ℂ f (Regular d)) :
    EqOn (wordDerivative u (D.residualSum rs f))
      (D.residualSum (expandResiduals u rs) f) (Regular d) := by
  induction u with
  | nil=>intro z hz; rfl
  | cons i u ih=>
    intro z hz
    change coordDeriv i (wordDerivative u (D.residualSum rs f)) z=_
    rw [coordDeriv_congr_nhds (Filter.eventuallyEq_of_mem ((regular_isOpen d).mem_nhds hz) ih)]
    exact D.coordDeriv_residualSum _ (hf z hz) (regular_collisionFree hz) i

/-- An explicit certificate of equality modulo the actual left differential
ideal. Every residual is stored; equality is checked on all analytic tests. -/
def OperatorCongruent (ts us : List (LeibnizTerm d)) : Prop :=
  ∃rs : List (DifferentialResidualTerm d),∀f,AnalyticOnNhd ℂ f (Regular d)→
    ∀z∈Regular d,termSum ts f z=termSum us f z+D.residualSum rs f z

namespace OperatorCongruent
variable {D : RankData d} {ts us vs ws : List (LeibnizTerm d)}

protected theorem refl (ts : List (LeibnizTerm d)) : D.OperatorCongruent ts ts :=
  ⟨[],fun _ _ _ _=>by simp⟩

/-- A genuine analytic operator identity has the empty residual certificate. -/
theorem of_identity (h : ∀f,AnalyticOnNhd ℂ f (Regular d)→
    EqOn (termSum ts f) (termSum us f) (Regular d)) : D.OperatorCongruent ts us :=
  ⟨[],fun f hf z hz=>by simpa using h f hf hz⟩

protected theorem symm (h : D.OperatorCongruent ts us) : D.OperatorCongruent us ts := by
  obtain ⟨rs,hr⟩ := h
  refine ⟨scaleResiduals (.const (-1)) rs,?_⟩
  intro f hf z hz
  rw [D.residualSum_scaleResiduals]
  have hh := hr f hf z hz
  simp only [RowExpr.eval]
  linear_combination -hh

protected theorem trans (h : D.OperatorCongruent ts us) (h' : D.OperatorCongruent us vs) :
    D.OperatorCongruent ts vs := by
  obtain ⟨rs,hr⟩ := h
  obtain ⟨qs,hq⟩ := h'
  refine ⟨qs++rs,?_⟩
  intro f hf z hz
  rw [hr f hf z hz,hq f hf z hz,D.residualSum_append]
  ring

theorem append (h : D.OperatorCongruent ts us) (h' : D.OperatorCongruent vs ws) :
    D.OperatorCongruent (ts++vs) (us++ws) := by
  obtain ⟨rs,hr⟩ := h
  obtain ⟨qs,hq⟩ := h'
  refine ⟨rs++qs,?_⟩
  intro f hf z hz
  rw [termSum_append,termSum_append,hr f hf z hz,hq f hf z hz,D.residualSum_append]
  ring

theorem scale (h : D.OperatorCongruent ts us) (a : RowExpr d) :
    D.OperatorCongruent (scaleTerms a ts) (scaleTerms a us) := by
  obtain ⟨rs,hr⟩ := h
  refine ⟨scaleResiduals a rs,?_⟩
  intro f hf z hz
  rw [termSum_scaleTerms,termSum_scaleTerms,hr f hf z hz,D.residualSum_scaleResiduals,mul_add]

theorem step (h : D.OperatorCongruent ts us) (i : Fin d) :
    D.OperatorCongruent (stepTerms i ts) (stepTerms i us) := by
  obtain ⟨rs,hr⟩ := h
  refine ⟨stepResiduals i rs,?_⟩
  intro f hf z hz
  have he : termSum ts f =ᶠ[𝓝 z] fun w=>termSum us f w+D.residualSum rs f w :=
    Filter.eventuallyEq_of_mem ((regular_isOpen d).mem_nhds hz) (hr f hf)
  have hc := coordDeriv_congr_nhds he i
  rw [coordDeriv_termSum _ (hf z hz) (regular_collisionFree hz)] at hc
  change termSum (stepTerms i ts) f z=coordDeriv i (termSum us f+D.residualSum rs f) z at hc
  rw [coordDeriv_add_analytic (f:=termSum us f) (g:=D.residualSum rs f)
      (analyticAt_termSum _ (hf z hz) (regular_collisionFree hz))
      (D.analyticAt_residualSum rs (hf z hz) (regular_collisionFree hz)),
    coordDeriv_termSum _ (hf z hz) (regular_collisionFree hz),
    D.coordDeriv_residualSum rs (hf z hz) (regular_collisionFree hz)] at hc
  exact hc

theorem expand (h : D.OperatorCongruent ts us) (u : List (Fin d)) :
    D.OperatorCongruent (expandTerms u ts) (expandTerms u us) := by
  obtain ⟨rs,hr⟩ := h
  refine ⟨expandResiduals u rs,?_⟩
  intro f hf z hz
  have he : EqOn (termSum ts f) (termSum us f+D.residualSum rs f) (Regular d) := hr f hf
  have hc := wordDerivative_congr u (regular_isOpen d) he hz
  rw [wordDerivative_termSum u ts (regular_isOpen d) (fun _ hw=>regular_collisionFree hw) hf hz,
    wordDerivative_add u (regular_isOpen d)
      (fun w hw=>analyticAt_termSum us (hf w hw) (regular_collisionFree hw))
      (fun w hw=>D.analyticAt_residualSum rs (hf w hw) (regular_collisionFree hw)) hz] at hc
  change termSum (expandTerms u ts) f z=wordDerivative u (termSum us f) z+
    wordDerivative u (D.residualSum rs f) z at hc
  rw [wordDerivative_termSum u us (regular_isOpen d) (fun _ hw=>regular_collisionFree hw) hf hz,
    D.wordDerivative_residualSum u rs hf hz] at hc
  exact hc

theorem word_perm {u v : List (Fin d)} (h : u.Perm v) (a : RowExpr d) :
    D.OperatorCongruent [(a,u)] [(a,v)] := by
  apply of_identity
  intro f hf z hz
  simp only [termSum,add_zero,wordDerivative_perm h (regular_isOpen d) hf hz]

/-- The explicit primitive equation has exactly one undifferentiated PDE row
as its residual. -/
theorem equation (D : RankData d) (i : Fin d) :
    D.OperatorCongruent [(.const 1,[i,i])]
      ((.const (-(D.phase i)),[i])::scaleTerms (.const (-1)) (D.remainderTerms i)) := by
  refine ⟨[⟨.const 1,[],i⟩],?_⟩
  intro f _ z _
  simp only [termSum,termSum_scaleTerms,residualSum,wordDerivative,RowExpr.eval,one_mul,
    add_zero,D.termSum_remainderTerms,operator,secondPartial]
  ring

/-- Finite componentwise replacements retain a concatenated ideal certificate. -/
theorem finTerms {n : ℕ} (t u : Fin n → List (LeibnizTerm d))
    (h : ∀i,D.OperatorCongruent (t i) (u i)) :
    D.OperatorCongruent (RowExpr.finTerms n t) (RowExpr.finTerms n u) := by
  induction n with
  | zero=>exact OperatorCongruent.refl _
  | succ n ih=>exact (h 0).append (ih _ _ (fun i=>h i.succ))

/-- A stored residual vanishes on a true PDE solution. -/
theorem eqOn_solution (h : D.OperatorCongruent ts us) {f : Point d → ℂ} (hf : D.IsSolution f) :
    EqOn (termSum ts f) (termSum us f) (Regular d) := by
  obtain ⟨rs,hr⟩ := h
  have hzero (u : List (Fin d)) : wordDerivative u (fun _ : Point d=> (0:ℂ))=fun _=>0 := by
    induction u with
    | nil=>rfl
    | cons i u ih=>funext z; simp [wordDerivative,ih,coordDeriv]
  have hop (i : Fin d) : EqOn (D.operator i f) (fun _=>0) (Regular d) := fun z hz=>hf.2 z hz i
  have hs (z : Point d) (hz : z∈Regular d) : D.residualSum rs f z=0 := by
    clear hr
    induction rs with
    | nil=>rfl
    | cons t rs ih=>
      rw [residualSum_cons,wordDerivative_congr t.word (regular_isOpen d) (hop t.source) hz,hzero,ih]
      ring
  intro z hz
  simpa only [hs z hz,add_zero] using hr f hf.1 z hz

end OperatorCongruent

end RankData
end

section
open RowExpr
namespace RankData
namespace OperatorCongruent
variable {d : ℕ} {D : RankData d}

lemma expandTerms_append (u : List (Fin d)) (ts us : List (LeibnizTerm d)) :
    expandTerms u (ts++us)=expandTerms u ts++expandTerms u us := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [List.cons_append,expandTerms,ih,List.append_assoc]

lemma expand_const_word (a : ℂ) (u v : List (Fin d)) :
    D.OperatorCongruent (expandTerms u [(.const a,v)]) [(.const a,u++v)] := by
  apply of_identity
  intro f hf z hz
  rw [← wordDerivative_termSum u _ (regular_isOpen d)
    (fun _ hw => regular_collisionFree hw) hf hz]
  have he : termSum [(.const a,v)] f=fun w => a*wordDerivative v f w := by
    funext w
    simp only [termSum,RowExpr.eval,add_zero]
  rw [he,wordDerivative_const_mul u a (regular_isOpen d)
    (fun w hw => analyticAt_wordDerivative v (hf w hw)) hz]
  simp only [termSum,RowExpr.eval,add_zero,wordDerivative_append]

lemma expand_scale_const (a : ℂ) (u : List (Fin d)) (ts : List (LeibnizTerm d)) :
    D.OperatorCongruent (expandTerms u (scaleTerms (.const a) ts))
      (scaleTerms (.const a) (expandTerms u ts)) := by
  apply of_identity
  intro f hf z hz
  rw [← wordDerivative_termSum u _ (regular_isOpen d)
    (fun _ hw => regular_collisionFree hw) hf hz]
  have he : termSum (scaleTerms (.const a) ts) f=fun w => a*termSum ts f w := by
    funext w
    rw [termSum_scaleTerms]
    rfl
  rw [he,wordDerivative_const_mul u a (regular_isOpen d)
    (fun w hw => analyticAt_termSum ts (hf w hw) (regular_collisionFree hw)) hz]
  dsimp only
  rw [wordDerivative_termSum u _ (regular_isOpen d)
    (fun _ hw => regular_collisionFree hw) hf hz,termSum_scaleTerms]
  rfl

/-- Repeated-coordinate reduction retains a differentiated primitive PDE row. -/
theorem extra (D : RankData d) (i : Fin d) (u : List (Fin d)) (hi : i∈u) :
    D.OperatorCongruent [(.const 1,i::u)]
      ((.const (-(D.phase i)),u)::scaleTerms (.const (-1))
        (expandTerms (u.erase i) (D.remainderTerms i))) := by
  have hp : (i::u).Perm (u.erase i++[i,i]) := by
    apply (List.Perm.cons i (List.perm_cons_erase hi)).trans
    simpa only [List.cons_append,List.nil_append] using
      (List.perm_append_comm : ([i,i]++u.erase i).Perm (u.erase i++[i,i]))
  have hq : u.Perm (u.erase i++[i]) :=
    (List.perm_cons_erase hi).trans (by
      simpa using (List.perm_append_comm : ([i]++u.erase i).Perm (u.erase i++[i])))
  apply (word_perm hp (.const 1)).trans
  apply (expand_const_word 1 (u.erase i) [i,i]).symm.trans
  apply ((equation D i).expand (u.erase i)).trans
  change D.OperatorCongruent
    (expandTerms (u.erase i) ([((.const (-(D.phase i))),[i])]++scaleTerms (.const (-1)) (D.remainderTerms i)))
    ([((.const (-(D.phase i))),u)]++scaleTerms (.const (-1)) (expandTerms (u.erase i) (D.remainderTerms i)))
  rw [expandTerms_append]
  exact ((expand_const_word _ _ _).trans (word_perm hq.symm _)).append (expand_scale_const _ _ _)

end OperatorCongruent

private theorem exists_certified_replacement {d : ℕ} (D : RankData d)
    (ts : List (LeibnizTerm d)) (P : RowExpr d → List (Fin d) → Prop)
    (h : ∀e v,(e,v)∈ts→∃us,(∀a w,(a,w)∈us→P a w) ∧ D.OperatorCongruent [(e,v)] us) :
    ∃us,(∀a w,(a,w)∈us→P a w) ∧ D.OperatorCongruent ts us := by
  induction ts with
  | nil => exact ⟨[],by simp,OperatorCongruent.refl _⟩
  | cons t ts ih =>
    rcases t with ⟨e,v⟩
    obtain ⟨us,hus,heq⟩ := h e v (List.mem_cons_self ..)
    obtain ⟨vs,hvs,hveq⟩ := ih (fun a w hm => h a w (List.mem_cons_of_mem _ hm))
    refine ⟨us++vs,?_,heq.append hveq⟩
    intro a w hm
    exact (List.mem_append.mp hm).elim (hus a w) (hvs a w)

private theorem normalize_remainder_certified {d : ℕ} (D : RankData d)
    (u : List (Fin d)) (hu : u.Nodup) (i : Fin d) (hi : i∈u)
    (ih : ∀t : List (Fin d),t.length<u.length→t.Nodup→∀j : Fin d,
      ∃ts,(∀a v,(a,v)∈ts→NormalTerm t.length a v) ∧
        D.OperatorCongruent [(.const 1,j::t)] ts) :
    ∃ts,(∀a v,(a,v)∈ts→CorrectionTerm u.length a v) ∧
      D.OperatorCongruent (expandTerms (u.erase i) (D.remainderTerms i)) ts := by
  apply exists_certified_replacement D _ (CorrectionTerm u.length)
  intro e v hm
  obtain ⟨t,q,ht,hq,hv⟩ := D.expanded_remainder_spec i (u.erase i) hm
  have htlen := ht.length_le
  have herase := List.length_erase_of_mem hi
  have hun : 0<u.length := List.length_pos_of_mem hi
  have htn : t.Nodup := ht.nodup (List.Nodup.erase i hu)
  have htlt : t.length<u.length := by omega
  rcases hv with ⟨rfl,hdeg⟩|⟨j,rfl,hdeg⟩
  · refine ⟨[(e,v)],?_,OperatorCongruent.refl _⟩
    intro a w hm
    simp only [List.mem_singleton,Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    exact ⟨htn,q,hq,by omega,Or.inr (by omega)⟩
  · obtain ⟨ts,hts,heq⟩ := ih t htlt htn j
    refine ⟨scaleTerms e ts,?_,?_⟩
    · intro a w hm
      obtain ⟨⟨b,v⟩,hb,he⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at he
      rcases he with ⟨rfl,rfl⟩
      obtain ⟨hv,k,hk,hkd⟩ := hts b v hb
      refine ⟨hv,q+k,RowWeight.mul hq hk,by omega,?_⟩
      rcases hkd with hkd|hkd
      · exact Or.inl ⟨by omega,hkd.2⟩
      · exact Or.inr (by omega)
    · have hp : (t++[j]).Perm (j::t) := List.perm_append_comm
      apply (OperatorCongruent.word_perm hp e).trans
      apply OperatorCongruent.trans _ (heq.scale e)
      apply OperatorCongruent.of_identity
      intro f hf z hz
      simp only [scaleTerms,List.map_cons,List.map_nil,termSum,RowExpr.eval,mul_one]

/-- The square-free normal form is accompanied by a finite left-ideal
certificate valid on every analytic test function. -/
theorem exists_extra_normalForm_certified {d : ℕ} (D : RankData d)
    (u : List (Fin d)) (hu : u.Nodup) (i : Fin d) :
    ∃ts,(∀a v,(a,v)∈ts→NormalTerm u.length a v) ∧
      D.OperatorCongruent [(.const 1,i::u)] ts := by
  suffices hall : ∀n,∀u : List (Fin d),u.length=n→u.Nodup→∀i : Fin d,
      ∃ts,(∀a v,(a,v)∈ts→NormalTerm u.length a v) ∧
        D.OperatorCongruent [(.const 1,i::u)] ts from hall u.length u rfl hu i
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hn hu i
    by_cases hi : i∈u
    · obtain ⟨ts,hts,heq⟩ := normalize_remainder_certified D u hu i hi (by
        intro t ht htn j
        exact ih t.length (by omega) t rfl htn j)
      refine ⟨(.const (-(D.phase i)),u)::scaleTerms (.const (-1)) ts,?_,?_⟩
      · intro a v hm
        simp only [List.mem_cons,Prod.mk.injEq] at hm
        rcases hm with ⟨rfl,rfl⟩|hm
        · exact ⟨hu,0,RowWeight.const _,Or.inl ⟨by omega,by intro hnil; simp [hnil] at hi⟩⟩
        · obtain ⟨⟨b,w⟩,hb,he⟩ := List.mem_map.mp hm
          simp only [Prod.mk.injEq] at he
          rcases he with ⟨rfl,rfl⟩
          obtain ⟨hw,k,hk,_,hdeg⟩ := hts b w hb
          exact ⟨hw,0+k,RowWeight.mul (RowWeight.const _) hk,by simpa using hdeg⟩
      · exact (OperatorCongruent.extra D i u hi).trans
          ((OperatorCongruent.refl [(.const (-(D.phase i)),u)]).append (heq.scale (.const (-1))))
    · refine ⟨[(.const 1,i::u)],?_,OperatorCongruent.refl _⟩
      intro a v hm
      simp only [List.mem_singleton,Prod.mk.injEq] at hm
      rcases hm with ⟨rfl,rfl⟩
      exact ⟨List.nodup_cons.mpr ⟨hi,hu⟩,0,RowWeight.const _,Or.inr (by simp)⟩

/-- The repeated-coordinate diagonal and its strict lower-degree correction
are obtained with their explicit differential-ideal certificate. -/
theorem exists_repeated_normalForm_certified {d : ℕ} (D : RankData d)
    (u : List (Fin d)) (hu : u.Nodup) (i : Fin d) (hi : i∈u) :
    ∃ts,(∀a v,(a,v)∈ts→CorrectionTerm u.length a v) ∧
      D.OperatorCongruent [(.const 1,i::u)]
        ((.const (-(D.phase i)),u)::scaleTerms (.const (-1)) ts) := by
  obtain ⟨ts,hts,heq⟩ := normalize_remainder_certified D u hu i hi
    (fun t _ htn j => D.exists_extra_normalForm_certified t htn j)
  exact ⟨ts,hts,(OperatorCongruent.extra D i u hi).trans
    ((OperatorCongruent.refl [(.const (-(D.phase i)),u)]).append (heq.scale (.const (-1))))⟩

end RankData
end

end BourgadeHuang.EdgeCMS.LocalRank
