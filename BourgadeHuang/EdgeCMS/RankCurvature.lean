import BourgadeHuang.EdgeCMS.RankConfluence
import BourgadeHuang.EdgeCMS.RankConnection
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
variable {d : ℕ}

theorem wordIndex_toList_injective (S T : Finset (Fin d)) :
    wordIndex S.toList=wordIndex T.toList ↔ S=T := by
  constructor
  · intro h
    have hp := (wordIndex_eq_iff_perm _ _).mp h
    simpa using List.toFinset_eq_of_perm _ _ hp
  · rintro rfl
    rfl

namespace RankData
variable (D : RankData d)

theorem connectionTerms_squareFree (i : Fin d) (S : Finset (Fin d)) :
    ∀e u,(e,u)∈D.connectionTerms i S→u.Nodup := by
  intro e u hu
  obtain ⟨T,hT,he⟩ := List.mem_map.mp hu
  exact (Prod.mk.inj he).2 ▸ Finset.nodup_toList T

/-- Differentiating one connection row and reducing the differentiated jets. -/
def connectionSecondTerms (i j : Fin d) (S : Finset (Fin d)) : List (LeibnizTerm d) :=
  (Finset.univ : Finset (Finset (Fin d))).toList.flatMap (fun U=>
    [((D.connectionCoefficient j S U).derivative i,U.toList)]++
      scaleTerms (D.connectionCoefficient j S U) (D.connectionTerms i U))

private theorem connection_step_reduction (i : Fin d) (a : Finset (Fin d) → RowExpr d)
    (l : List (Finset (Fin d))) :
    D.OperatorCongruent (stepTerms i (l.map (fun U=>(a U,U.toList))))
      (l.flatMap (fun U=>[((a U).derivative i,U.toList)]++scaleTerms (a U) (D.connectionTerms i U))) := by
  induction l with
  | nil=>exact OperatorCongruent.refl _
  | cons U l ih=>
    have hscaled : D.OperatorCongruent [(a U,i::U.toList)] (scaleTerms (a U) (D.connectionTerms i U)) := by
      apply OperatorCongruent.trans (us:=scaleTerms (a U) [(.const 1,i::U.toList)])
      · apply OperatorCongruent.of_identity
        intro f hf z hz
        simp [termSum,termSum_scaleTerms,eval]
      · exact (D.connectionTerms_certificate i U).scale (a U)
    exact ((OperatorCongruent.refl [((a U).derivative i,U.toList)]).append hscaled).append ih

theorem connectionSecondTerms_certificate (i j : Fin d) (S : Finset (Fin d)) :
    D.OperatorCongruent [(.const 1,i::j::S.toList)] (D.connectionSecondTerms i j S) := by
  apply OperatorCongruent.trans (us:=stepTerms i [(.const 1,j::S.toList)])
  · apply OperatorCongruent.of_identity
    intro f hf z hz
    simp [stepTerms,termSum,derivative,eval]
  · exact ((D.connectionTerms_certificate j S).step i).trans
      (D.connection_step_reduction i (D.connectionCoefficient j S) _)

theorem connectionSecondTerms_squareFree (i j : Fin d) (S : Finset (Fin d)) :
    ∀e u,(e,u)∈D.connectionSecondTerms i j S→u.Nodup := by
  intro e u hu
  obtain ⟨U,hU,hu⟩ := List.mem_flatMap.mp hu
  rcases List.mem_append.mp hu with hu|hu
  · have he := List.mem_singleton.mp hu
    exact (Prod.mk.inj he).2 ▸ Finset.nodup_toList U
  · obtain ⟨t,ht,he⟩ := List.mem_map.mp hu
    exact (Prod.mk.inj he).2 ▸ D.connectionTerms_squareFree i U t.1 t.2 ht

theorem coeff_connectionTerms (i : Fin d) (S T : Finset (Fin d)) (z : Point d) :
    MvPolynomial.coeff (wordIndex T.toList) (operatorSymbol (D.connectionTerms i S) z)=D.connection i z S T := by
  classical
  rw [coeff_operatorSymbol]
  simp only [connectionTerms,List.map_map,Function.comp_def,wordIndex_toList_injective,eval_connectionCoefficient]
  rw [←List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
  simp

private theorem coeff_connectionSecond_list (i j : Fin d) (S T : Finset (Fin d))
    (l : List (Finset (Fin d))) (z : Point d) :
    MvPolynomial.coeff (wordIndex T.toList) (operatorSymbol (l.flatMap (fun U=>
      [((D.connectionCoefficient j S U).derivative i,U.toList)]++
        scaleTerms (D.connectionCoefficient j S U) (D.connectionTerms i U))) z)=
    (l.map (fun U=>(if U=T then ((D.connectionCoefficient j S U).derivative i).eval z else 0)+
      D.connection j z S U*D.connection i z U T)).sum := by
  induction l with
  | nil=>simp [operatorSymbol]
  | cons U l ih=>
    simp only [List.flatMap_cons,operatorSymbol_append,MvPolynomial.coeff_add,operatorSymbol_scale,
      MvPolynomial.coeff_C_mul,D.coeff_connectionTerms,eval_connectionCoefficient,
      List.map_cons,List.sum_cons,ih]
    congr 1
    rw [coeff_operatorSymbol]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,wordIndex_toList_injective]

theorem coeff_connectionSecondTerms (i j : Fin d) (S T : Finset (Fin d))
    {z : Point d} (hz : z∈Regular d) :
    MvPolynomial.coeff (wordIndex T.toList) (operatorSymbol (D.connectionSecondTerms i j S) z)=
      coordDeriv i (fun w=>D.connection j w S T) z+
        ∑U : Finset (Fin d),D.connection j z S U*D.connection i z U T := by
  rw [connectionSecondTerms,D.coeff_connectionSecond_list]
  rw [←List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset,Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_pos]
  rw [←RowExpr.coordDeriv_eval _ (regular_collisionFree hz)]
  congr 1
  congr 1
  funext w
  exact D.eval_connectionCoefficient j S T w

/-- The actual induced connection is flat for the physical charges.
No PDE solution or invertible fundamental matrix is assumed. -/
theorem general_connection_flat (β : ℂ) (c : Fin d → ℂ)
    (hβ : β≠0) (hc : ∀i,c i= -1 ∨ c i=β/2)
    (i j : Fin d) (S T : Finset (Fin d)) {z : Point d} (hz : z∈Regular d) :
    coordDeriv i (fun w=>(general β c).connection j w S T) z-
      coordDeriv j (fun w=>(general β c).connection i w S T) z+
      (∑U : Finset (Fin d),(general β c).connection j z S U*(general β c).connection i z U T)-
      (∑U : Finset (Fin d),(general β c).connection i z S U*(general β c).connection j z U T)=0 := by
  let D := general β c
  have hperm : D.OperatorCongruent [(.const 1,i::j::S.toList)] [(.const 1,j::i::S.toList)] :=
    OperatorCongruent.word_perm (List.Perm.swap _ _ _) (.const 1)
  have he := ((D.connectionSecondTerms_certificate i j S).symm.trans
    (hperm.trans (D.connectionSecondTerms_certificate j i S))).squareFree_symbol β c hβ hc
    (D.connectionSecondTerms_squareFree i j S) (D.connectionSecondTerms_squareFree j i S) hz
  have hh := congrArg (MvPolynomial.coeff (wordIndex T.toList)) he
  rw [D.coeff_connectionSecondTerms i j S T hz,D.coeff_connectionSecondTerms j i S T hz] at hh
  change _-_+_-_=0
  linear_combination hh

end RankData
end

section
open RowExpr
set_option maxHeartbeats 1600000
variable {d : ℕ}

/-- Equality of square-free operator symbols acts on every analytic germ;
no global extension of that germ and no PDE solution is required. -/
theorem termSum_squareFree_symbol (ts : List (LeibnizTerm d))
    (hts : ∀e u,(e,u)∈ts→u.Nodup) {f : Point d → ℂ} {z : Point d}
    (hf : AnalyticAt ℂ f z) :
    termSum ts f z=∑S : Finset (Fin d),
      MvPolynomial.coeff (wordIndex S.toList) (operatorSymbol ts z)*squareFreeDerivative S f z := by
  induction ts with
  | nil=>simp [termSum,operatorSymbol]
  | cons t ts ih=>
    have ht : t.2.Nodup := hts t.1 t.2 (List.mem_cons_self ..)
    have hi := ih (fun e u h=>hts e u (List.mem_cons_of_mem _ h))
    have hindex (S : Finset (Fin d)) : wordIndex t.2=wordIndex S.toList ↔ t.2.toFinset=S := by
      have hword : wordIndex t.2=wordIndex t.2.toFinset.toList :=
        (wordIndex_eq_iff_perm _ _).mpr (List.toFinset_toList ht).symm
      rw [hword,wordIndex_toList_injective]
    have hderiv : wordDerivative t.2 f z=squareFreeDerivative t.2.toFinset f z :=
      wordDerivative_perm (List.toFinset_toList ht).symm (isOpen_analyticAt ℂ f)
        (fun _ h=>h) hf
    simp only [termSum,operatorSymbol,List.map_cons,List.sum_cons,MvPolynomial.coeff_add,
      MvPolynomial.coeff_C_mul,coeff_wordSymbol,hindex,add_mul,Finset.sum_add_distrib]
    change t.1.eval z*wordDerivative t.2 f z+termSum ts f z=_
    rw [hi,hderiv]
    congr 1
    simp [mul_ite,ite_mul]

theorem termSum_eq_of_squareFree_symbol {ts us : List (LeibnizTerm d)}
    (hts : ∀e u,(e,u)∈ts→u.Nodup) (hus : ∀e u,(e,u)∈us→u.Nodup)
    {f : Point d → ℂ} {z : Point d} (hf : AnalyticAt ℂ f z)
    (he : operatorSymbol ts z=operatorSymbol us z) : termSum ts f z=termSum us f z := by
  rw [termSum_squareFree_symbol ts hts hf,termSum_squareFree_symbol us hus hf,he]

namespace RankData
variable (D : RankData d)

/-- The finite system of actual coordinate derivatives. -/
def ConnectionSolutionOn (G : Point d → Finset (Fin d) → ℂ) (U : Set (Point d)) : Prop :=
  (∀S,AnalyticOnNhd ℂ (fun z=>G z S) U) ∧
    ∀z∈U,∀i S,coordDeriv i (fun w=>G w S) z=∑T,D.connection i z S T*G z T

theorem connectionSolution_wordDerivative {G : Point d → Finset (Fin d) → ℂ}
    {U : Set (Point d)} (hU : IsOpen U) (hG : D.ConnectionSolutionOn G U)
    (u : List (Fin d)) (hu : u.Nodup) :
    EqOn (wordDerivative u (fun z=>G z ∅)) (fun z=>G z u.toFinset) U := by
  induction u with
  | nil=>intro z hz;rfl
  | cons i u ih=>
    have hi : i∉u.toFinset := by simpa using (List.nodup_cons.mp hu).1
    have he := ih (List.nodup_cons.mp hu).2
    intro z hz
    change coordDeriv i (wordDerivative u (fun z=>G z ∅)) z=G z (i::u).toFinset
    rw [coordDeriv_congr_nhds (Filter.eventuallyEq_of_mem (hU.mem_nhds hz) he),hG.2 z hz i u.toFinset]
    simp [connection,hi]

/-- Every subset component really is the corresponding mixed derivative of
the empty component. -/
theorem connectionSolution_squareFreeDerivative {G : Point d → Finset (Fin d) → ℂ}
    {U : Set (Point d)} (hU : IsOpen U) (hG : D.ConnectionSolutionOn G U)
    (S : Finset (Fin d)) :
    EqOn (squareFreeDerivative S (fun z=>G z ∅)) (fun z=>G z S) U := by
  simpa only [squareFreeDerivative,Finset.toList_toFinset] using
    D.connectionSolution_wordDerivative hU hG S.toList S.nodup_toList

/-- The chosen singleton row agrees with the explicitly isolated defining
PDE, as an operator on any analytic germ. -/
theorem general_connection_singleton_row (β : ℂ) (c : Fin d → ℂ)
    (hβ : β≠0) (hc : ∀i,c i= -1 ∨ c i=β/2)
    (i : Fin d) {f : Point d → ℂ} {z : Point d}
    (hf : AnalyticAt ℂ f z) (hz : z∈Regular d) :
    (∑T,(general β c).connection i z {i} T*squareFreeDerivative T f z)=
      -((general β c).phase i)*coordDeriv i f z-
        termSum ((general β c).remainderTerms i) f z := by
  let D := general β c
  let ts := (.const (-(D.phase i)),[i])::scaleTerms (.const (-1)) (D.remainderTerms i)
  have heq : D.OperatorCongruent (D.connectionTerms i {i}) ts := by
    have hconn := (D.connectionTerms_certificate i {i}).symm
    simp only [Finset.toList_singleton] at hconn
    exact hconn.trans (OperatorCongruent.equation D i)
  have hts : ∀e u,(e,u)∈ts→u.Nodup := by
    intro e u hu
    rcases List.mem_cons.mp hu with he|he
    · have hw := (Prod.mk.inj he).2
      simp only [hw,List.nodup_cons,List.mem_nil_iff,not_false_eq_true,List.nodup_nil,and_self]
    · obtain ⟨t,ht,he⟩ := List.mem_map.mp he
      have hw := (Prod.mk.inj he).2
      rcases D.remainderTerms_spec i ht with ⟨j,_,h⟩|⟨_,h⟩
      · simpa only [←hw,h] using (show ([j]:List (Fin d)).Nodup by simp)
      · simpa only [←hw,h] using (show ([]:List (Fin d)).Nodup by simp)
  have hs := heq.squareFree_symbol β c hβ hc (D.connectionTerms_squareFree i {i}) hts hz
  have ht := termSum_eq_of_squareFree_symbol (D.connectionTerms_squareFree i {i}) hts hf hs
  rw [D.termSum_connectionTerms] at ht
  simpa only [ts,termSum,termSum_scaleTerms,RowExpr.eval,wordDerivative,add_zero,
    neg_one_mul,←sub_eq_add_neg] using ht

/-- A local holomorphic connection solution satisfies the actual defining
edge PDE. Confluence identifies the singleton row with that equation. -/
theorem general_connectionSolution_operator (β : ℂ) (c : Fin d → ℂ)
    (hβ : β≠0) (hc : ∀i,c i= -1 ∨ c i=β/2)
    {G : Point d → Finset (Fin d) → ℂ} {U : Set (Point d)}
    (hU : IsOpen U) (hsub : U⊆Regular d)
    (hG : (general β c).ConnectionSolutionOn G U) :
    ∀z∈U,∀i,(general β c).operator i (fun w=>G w ∅) z=0 := by
  let D := general β c
  have hj := D.connectionSolution_squareFreeDerivative hU hG
  intro z hz i
  have hfirst : EqOn (coordDeriv i (fun w=>G w ∅)) (fun w=>G w {i}) U := by
    simpa only [squareFreeDerivative,Finset.toList_singleton,wordDerivative] using hj {i}
  have hsecond : secondPartial i (fun w=>G w ∅) z=
      ∑T,D.connection i z {i} T*squareFreeDerivative T (fun w=>G w ∅) z := by
    unfold secondPartial
    rw [coordDeriv_congr_nhds (Filter.eventuallyEq_of_mem (hU.mem_nhds hz) hfirst),hG.2 z hz i {i}]
    apply Finset.sum_congr rfl
    intro T hT
    rw [hj T hz]
  rw [general_connection_singleton_row β c hβ hc i (hG.1 ∅ z hz) (hsub hz)] at hsecond
  rw [D.termSum_remainderTerms] at hsecond
  change secondPartial i (fun w=>G w ∅) z+D.phase i*coordDeriv i (fun w=>G w ∅) z+_+_=0
  linear_combination hsecond

end RankData
end

end BourgadeHuang.EdgeCMS.LocalRank
