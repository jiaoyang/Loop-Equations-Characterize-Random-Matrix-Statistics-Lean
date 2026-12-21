import BourgadeHuang.EdgeCMS.RankReduction
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Degrees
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
namespace RankData
variable {d : ℕ}

theorem operator_congr_nhds (D : RankData d) (i : Fin d)
    {f g : Point d → ℂ} {z : Point d} (hfg : f=ᶠ[𝓝 z] g) : D.operator i f z=D.operator i g z := by
  simp only [operator,secondPartial_congr_nhds hfg,coordDeriv_congr_nhds hfg,hfg.eq_of_nhds]

/-- Compatibility in the exact `RankData.operator` interface. -/
theorem general_operator_commutator (β : ℂ) (c : Fin d → ℂ)
    (i j : Fin d) {f : Point d → ℂ} {z : Point d}
    (hf : AnalyticAt ℂ f z) (hz : z∈Regular d) (hij : i≠j)
    (hβ : β≠0) (hc : ∀k,c k= -1 ∨ c k=β/2) :
    (general β c).operator i ((general β c).operator j f) z-
      (general β c).operator j ((general β c).operator i f) z=
      (4/β)/(z i-z j)^2*(c i^2*(general β c).operator j f z-
        c j^2*(general β c).operator i f z) := by
  simp only [operator_general]
  exact edgeOperator_commutator β c i j hf hz hij hβ hc

/-- The order-at-most-one part after removing the monic square derivative. -/
def lowerTerms (D : RankData d) (i : Fin d) : List (LeibnizTerm d) :=
  (.const (D.phase i),[i])::D.remainderTerms i

theorem termSum_lowerTerms (D : RankData d) (i : Fin d) (f : Point d → ℂ) (z : Point d) :
    termSum (D.lowerTerms i) f z=D.operator i f z-secondPartial i f z := by
  simp only [lowerTerms,termSum,RowExpr.eval,wordDerivative,D.termSum_remainderTerms,operator]
  ring

def liftResiduals (i : Fin d) (ts : List (LeibnizTerm d)) : List (DifferentialResidualTerm d) :=
  ts.map (fun t=>⟨t.1,t.2,i⟩)

theorem residualSum_liftResiduals (D : RankData d) (i : Fin d) (ts : List (LeibnizTerm d))
    (f : Point d → ℂ) (z : Point d) :
    D.residualSum (liftResiduals i ts) f z=termSum ts (D.operator i f) z := by
  induction ts with
  | nil=>rfl
  | cons t ts ih=>simp only [liftResiduals,List.map_cons,residualSum,termSum] at ih ⊢; rw [ih]

def criticalFactor (β : ℂ) (i j : Fin d) : RowExpr d :=
  .mul (.const (4/β)) (.mul (RowExpr.inverseGap i j) (RowExpr.inverseGap i j))

theorem eval_criticalFactor (β : ℂ) (i j : Fin d) (z : Point d) :
    (criticalFactor β i j).eval z=(4/β)/(z i-z j)^2 := by
  simp only [criticalFactor,RowExpr.eval,RowExpr.eval_inverseGap,div_eq_mul_inv]
  rw [←inv_pow]
  ring

/-- The degree-lowering replacement of a repeated-pair overlap. -/
def criticalResiduals (β : ℂ) (c : Fin d → ℂ) (i j : Fin d) :
    List (DifferentialResidualTerm d) :=
  liftResiduals j ((general β c).lowerTerms i)++
    scaleResiduals (.const (-1)) (liftResiduals i ((general β c).lowerTerms j))++
    [⟨.mul (criticalFactor β i j) (.const (c j^2)),[],i⟩,
     ⟨.mul (criticalFactor β i j) (.const (-(c i^2))),[],j⟩]

/-- Actual compatibility resolves the critical overlap into first-order
left multiples of the PDE rows. -/
theorem residualSum_criticalPair (β : ℂ) (c : Fin d → ℂ)
    (i j : Fin d) {f : Point d → ℂ} {z : Point d}
    (hf : AnalyticAt ℂ f z) (hz : z∈Regular d) (hij : i≠j)
    (hβ : β≠0) (hc : ∀k,c k= -1 ∨ c k=β/2) :
    (general β c).residualSum [⟨.const 1,[j,j],i⟩,⟨.const (-1),[i,i],j⟩] f z=
      (general β c).residualSum (criticalResiduals β c i j) f z := by
  have h := general_operator_commutator β c i j hf hz hij hβ hc
  simp only [criticalResiduals,residualSum_append,residualSum_liftResiduals,residualSum_scaleResiduals,
    residualSum,RowExpr.eval,wordDerivative,one_mul,add_zero,eval_criticalFactor,termSum_lowerTerms]
  simp only [secondPartial] at h ⊢
  linear_combination -h

/-- Equivalence of stored PDE residuals on all analytic tests. -/
def ResidualEquivalent (D : RankData d) (rs qs : List (DifferentialResidualTerm d)) : Prop :=
  ∀f,AnalyticOnNhd ℂ f (Regular d)→EqOn (D.residualSum rs f) (D.residualSum qs f) (Regular d)

theorem ResidualEquivalent.expand {D : RankData d} {rs qs : List (DifferentialResidualTerm d)}
    (h : D.ResidualEquivalent rs qs) (u : List (Fin d)) :
    D.ResidualEquivalent (expandResiduals u rs) (expandResiduals u qs) := by
  intro f hf z hz
  have hh := wordDerivative_congr u (regular_isOpen d) (h f hf) hz
  rw [D.wordDerivative_residualSum u rs hf hz,D.wordDerivative_residualSum u qs hf hz] at hh
  exact hh

/-- The compatibility identity remains certified after every outer word of
coordinate derivatives. -/
theorem criticalPair_equivalent (β : ℂ) (c : Fin d → ℂ)
    (i j : Fin d) (hij : i≠j) (hβ : β≠0) (hc : ∀k,c k= -1 ∨ c k=β/2)
    (u : List (Fin d)) :
    (general β c).ResidualEquivalent
      (expandResiduals u [⟨.const 1,[j,j],i⟩,⟨.const (-1),[i,i],j⟩])
      (expandResiduals u (criticalResiduals β c i j)) := by
  apply ResidualEquivalent.expand
  intro f hf z hz
  exact residualSum_criticalPair β c i j (hf z hz) hz hij hβ hc

/-- Differentiating a residual raises its left-operator order by at most one. -/
theorem stepResiduals_word_length_le (i : Fin d) (rs : List (DifferentialResidualTerm d)) (n : ℕ)
    (h : ∀t∈rs,t.word.length≤n) : ∀t∈stepResiduals i rs,t.word.length≤n+1 := by
  induction rs with
  | nil=>simp [stepResiduals]
  | cons r rs ih=>
    intro t ht
    simp only [stepResiduals,List.mem_cons] at ht
    rcases ht with rfl|rfl|ht
    · exact (h r (List.mem_cons_self ..)).trans (Nat.le_succ _)
    · simpa only [List.length_cons] using Nat.succ_le_succ (h r (List.mem_cons_self ..))
    · exact ih (fun q hq=>h q (List.mem_cons_of_mem _ hq)) t ht

theorem expandResiduals_word_length_le (u : List (Fin d)) (rs : List (DifferentialResidualTerm d)) (n : ℕ)
    (h : ∀t∈rs,t.word.length≤n) : ∀t∈expandResiduals u rs,t.word.length≤n+u.length := by
  induction u with
  | nil=>simpa only [expandResiduals,List.length_nil,Nat.add_zero] using h
  | cons i u ih=>
    simpa only [expandResiduals,List.length_cons,Nat.add_assoc] using
      stepResiduals_word_length_le i (expandResiduals u rs) (n+u.length) ih

theorem lowerTerms_word_length_le (D : RankData d) (i : Fin d) :
    ∀e v,(e,v)∈D.lowerTerms i→v.length≤1 := by
  intro e v hv
  simp only [lowerTerms,List.mem_cons,Prod.mk.injEq] at hv
  rcases hv with ⟨rfl,rfl⟩|hv
  · simp
  · rcases D.remainderTerms_spec i hv with ⟨j,rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

theorem criticalResiduals_word_length_le (β : ℂ) (c : Fin d → ℂ) (i j : Fin d) :
    ∀t∈criticalResiduals β c i j,t.word.length≤1 := by
  intro t ht
  simp only [criticalResiduals,List.mem_append] at ht
  rcases ht with (ht|ht)|ht
  · obtain ⟨⟨e,v⟩,hv,rfl⟩ := List.mem_map.mp ht
    exact lowerTerms_word_length_le _ _ e v hv
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    obtain ⟨⟨e,v⟩,hv,rfl⟩ := List.mem_map.mp hq
    exact lowerTerms_word_length_le _ _ e v hv
  · simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with rfl|rfl <;> simp

/-- Every differentiated overlap resolution strictly lowers its original
left-operator degree `u.length+2`. -/
theorem expanded_criticalResiduals_order_drop (β : ℂ) (c : Fin d → ℂ)
    (i j : Fin d) (u : List (Fin d)) :
    ∀t∈expandResiduals u (criticalResiduals β c i j),t.word.length<u.length+2 := by
  intro t ht
  have hh := expandResiduals_word_length_le u (criticalResiduals β c i j) 1
    (criticalResiduals_word_length_le β c i j) t ht
  omega

end RankData
end

section
open RowExpr
variable {d : ℕ}

def exponentialTest (a : Fin d → ℂ) (z : Point d) : ℂ := Complex.exp (∑i,a i*z i)

theorem analyticAt_exponentialTest (a : Fin d → ℂ) (z : Point d) :
    AnalyticAt ℂ (exponentialTest a) z :=
  (Finset.analyticAt_sum _ (fun i _=>analyticAt_const.mul ((ContinuousLinearMap.proj (R:=ℂ) i).analyticAt z))).cexp

theorem coordDeriv_exponentialTest (a : Fin d → ℂ) (i : Fin d) (z : Point d) :
    coordDeriv i (exponentialTest a) z=a i*exponentialTest a z := by
  have hlinear : AnalyticAt ℂ (fun w : Point d=>∑j,a j*w j) z :=
    Finset.analyticAt_sum _ (fun j _=>analyticAt_const.mul ((ContinuousLinearMap.proj (R:=ℂ) j).analyticAt z))
  have hproj (j : Fin d) : coordDeriv i (fun w : Point d=>w j) z=if j=i then 1 else 0 := by
    by_cases hji : j=i
    · subst j
      simp [coordDeriv]
    · simp [coordDeriv,Function.update_apply,hji,Ne.symm hji]
  change coordDeriv i (fun w=>Complex.exp (∑j,a j*w j)) z=_
  rw [coordDeriv_cexp hlinear]
  have he : coordDeriv i (fun w : Point d=>∑j,a j*w j) z=a i := by
    rw [coordDeriv_finset_sum_analytic _ (fun j w=>a j*w j)
      (fun j _=>analyticAt_const.mul ((ContinuousLinearMap.proj (R:=ℂ) j).analyticAt z))]
    have hcj (j : Fin d) : coordDeriv i (fun w : Point d=>a j*w j) z=a j*(if j=i then 1 else 0) := by
      rw [coordDeriv_const_mul_analytic (f:=fun w : Point d=>w j)
        ((ContinuousLinearMap.proj (R:=ℂ) j).analyticAt z),hproj]
    simp only [hcj]
    simp
  rw [he]
  rfl

theorem wordDerivative_exponentialTest (u : List (Fin d)) (a : Fin d → ℂ) (z : Point d) :
    wordDerivative u (exponentialTest a) z=(u.map a).prod*exponentialTest a z := by
  induction u generalizing z with
  | nil=>simp [wordDerivative]
  | cons i u ih=>
    change coordDeriv i (wordDerivative u (exponentialTest a)) z=_
    rw [show wordDerivative u (exponentialTest a)=(fun w=>(u.map a).prod*exponentialTest a w) from funext ih]
    rw [coordDeriv_const_mul_analytic (analyticAt_exponentialTest a z),coordDeriv_exponentialTest]
    simp only [List.map_cons,List.prod_cons]
    ring

/-- A derivative word has its commutative polynomial symbol. -/
def wordSymbol (u : List (Fin d)) : MvPolynomial (Fin d) ℂ :=
  (u.map MvPolynomial.X).prod

/-- The full finite symbol, including every lower-order coefficient. -/
def operatorSymbol (ts : List (LeibnizTerm d)) (z : Point d) : MvPolynomial (Fin d) ℂ :=
  (ts.map (fun t=>MvPolynomial.C (t.1.eval z)*wordSymbol t.2)).sum

@[simp] theorem eval_wordSymbol (u : List (Fin d)) (a : Fin d → ℂ) :
    MvPolynomial.eval a (wordSymbol u)=(u.map a).prod := by
  induction u with
  | nil=>simp [wordSymbol]
  | cons i u ih=>simp only [wordSymbol,List.map_cons,List.prod_cons,map_mul,MvPolynomial.eval_X] at ih ⊢;rw [ih]

theorem termSum_exponentialTest (ts : List (LeibnizTerm d)) (a : Fin d → ℂ) (z : Point d) :
    termSum ts (exponentialTest a) z=MvPolynomial.eval a (operatorSymbol ts z)*exponentialTest a z := by
  induction ts with
  | nil=>simp [termSum,operatorSymbol]
  | cons t ts ih=>
    simp only [termSum,operatorSymbol,List.map_cons,List.sum_cons,map_add,map_mul,MvPolynomial.eval_C,
      eval_wordSymbol,wordDerivative_exponentialTest] at ih ⊢
    rw [ih]
    ring

/-- Symbols of equal operators agree pointwise. The identity is tested on
entire exponentials, not on solutions of the PDE under study. -/
theorem operatorSymbol_eq_of_identity (ts us : List (LeibnizTerm d)) {z : Point d}
    (hz : z∈Regular d)
    (h : ∀f,AnalyticOnNhd ℂ f (Regular d)→EqOn (termSum ts f) (termSum us f) (Regular d)) :
    operatorSymbol ts z=operatorSymbol us z := by
  apply MvPolynomial.funext
  intro a
  have hh := h (exponentialTest a) (fun w _=>analyticAt_exponentialTest a w) hz
  rw [termSum_exponentialTest,termSum_exponentialTest] at hh
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) hh
end

section
open RowExpr
variable {d : ℕ}

def wordIndex (u : List (Fin d)) : Fin d →₀ ℕ := (u.map (fun i=>Finsupp.single i 1)).sum

@[simp] theorem wordIndex_nil : wordIndex ([]:List (Fin d))=0 := rfl
@[simp] theorem wordIndex_cons (i : Fin d) (u : List (Fin d)) :
    wordIndex (i::u)=Finsupp.single i 1+wordIndex u := by simp [wordIndex]

theorem wordIndex_append (u v : List (Fin d)) : wordIndex (u++v)=wordIndex u+wordIndex v := by
  simp [wordIndex]

theorem wordIndex_apply (u : List (Fin d)) (i : Fin d) : wordIndex u i=u.count i := by
  induction u with
  | nil=>simp [wordIndex]
  | cons j u ih=>
    rw [wordIndex_cons,Finsupp.add_apply,ih]
    by_cases hji : j=i
    · subst j; simp [List.count_cons,add_comm]
    · simp [Finsupp.single_apply,List.count_cons,hji,Ne.symm hji]

theorem wordIndex_eq_iff_perm (u v : List (Fin d)) : wordIndex u=wordIndex v ↔ u.Perm v := by
  constructor
  · intro h
    apply List.perm_iff_count.mpr
    intro i
    simpa only [wordIndex_apply] using congrArg (fun w=>w i) h
  · intro h
    ext i
    simpa only [wordIndex_apply] using h.count_eq i

theorem wordIndex_degree (u : List (Fin d)) : (wordIndex u).sum (fun _ n=>n)=u.length := by
  induction u with
  | nil=>simp
  | cons i u ih=>
    rw [wordIndex_cons,Finsupp.sum_add_index' (fun _=>rfl) (fun _ _ _=>rfl),Finsupp.sum_single_index (by rfl),ih]
    simp [Nat.add_comm]

theorem wordSymbol_eq_monomial (u : List (Fin d)) : wordSymbol u=MvPolynomial.monomial (wordIndex u) (1:ℂ) := by
  induction u with
  | nil=>simp [wordSymbol]
  | cons i u ih=>
    simp only [wordSymbol,List.map_cons,List.prod_cons] at ih ⊢
    rw [ih,MvPolynomial.X,wordIndex_cons,MvPolynomial.monomial_mul,one_mul]

theorem coeff_wordSymbol (u : List (Fin d)) (a : Fin d →₀ ℕ) :
    MvPolynomial.coeff a (wordSymbol u)=if wordIndex u=a then (1:ℂ) else 0 := by
  rw [wordSymbol_eq_monomial,MvPolynomial.coeff_monomial]

theorem coeff_operatorSymbol (ts : List (LeibnizTerm d)) (z : Point d) (a : Fin d →₀ ℕ) :
    MvPolynomial.coeff a (operatorSymbol ts z)=
      (ts.map (fun t=>if wordIndex t.2=a then t.1.eval z else 0)).sum := by
  induction ts with
  | nil=>simp [operatorSymbol]
  | cons t ts ih=>
    simp only [operatorSymbol,List.map_cons,List.sum_cons,MvPolynomial.coeff_add] at ih ⊢
    rw [ih,wordSymbol_eq_monomial,MvPolynomial.C_mul_monomial,MvPolynomial.coeff_monomial]
    split_ifs <;> simp

theorem totalDegree_wordSymbol (u : List (Fin d)) : (wordSymbol u).totalDegree=u.length := by
  rw [wordSymbol_eq_monomial,MvPolynomial.totalDegree_monomial _ (by norm_num),wordIndex_degree]

theorem totalDegree_operatorSymbol_le (ts : List (LeibnizTerm d)) (z : Point d) (n : ℕ)
    (h : ∀e u,(e,u)∈ts→u.length≤n) : (operatorSymbol ts z).totalDegree≤n := by
  induction ts with
  | nil=>simp [operatorSymbol]
  | cons t ts ih=>
    simp only [operatorSymbol,List.map_cons,List.sum_cons]
    apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le
    · apply (MvPolynomial.totalDegree_mul _ _).trans
      rw [MvPolynomial.totalDegree_C,totalDegree_wordSymbol,zero_add]
      exact h _ _ (List.mem_cons_self ..)
    · exact ih (fun e u hu=>h e u (List.mem_cons_of_mem _ hu))

/-- A square-free differential expression has no coefficient at any repeated
coordinate symbol. -/
theorem coeff_operatorSymbol_eq_zero_of_squareFree
    (ts : List (LeibnizTerm d)) (z : Point d) (a : Fin d →₀ ℕ)
    (h : ∀e u,(e,u)∈ts→u.Nodup) (ha : ∃i,2≤a i) :
    MvPolynomial.coeff a (operatorSymbol ts z)=0 := by
  rw [coeff_operatorSymbol]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨⟨e,u⟩,hu,rfl⟩ := List.mem_map.mp hx
  have hne : wordIndex u≠a := by
    intro he
    obtain ⟨i,hi⟩ := ha
    have hc := List.nodup_iff_count_le_one.mp (h e u hu) i
    rw [←wordIndex_apply,he] at hc
    omega
  simp [hne]
end

section
open RowExpr
variable {d : ℕ}

theorem stepTerms_word_length_le (i : Fin d) (ts : List (LeibnizTerm d)) (n : ℕ)
    (h : ∀e u,(e,u)∈ts→u.length≤n) : ∀e u,(e,u)∈stepTerms i ts→u.length≤n+1 := by
  induction ts with
  | nil=>simp [stepTerms]
  | cons t ts ih=>
    rcases t with ⟨a,v⟩
    intro e u hu
    simp only [stepTerms,List.mem_cons,Prod.mk.injEq] at hu
    rcases hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|hu
    · exact (h _ _ (List.mem_cons_self ..)).trans (Nat.le_succ _)
    · simpa only [List.length_cons] using Nat.succ_le_succ (h _ _ (List.mem_cons_self ..))
    · exact ih (fun e u hu=>h e u (List.mem_cons_of_mem _ hu)) e u hu

theorem leibnizTerms_word_length_le (e : RowExpr d) (u : List (Fin d)) :
    ∀a v,(a,v)∈leibnizTerms e u→v.length≤u.length := by
  induction u with
  | nil=>
    intro a v h
    simp only [leibnizTerms,List.mem_singleton,Prod.mk.injEq] at h
    simp only [h.2,List.length_nil,le_refl]
  | cons i u ih=>simpa only [leibnizTerms,List.length_cons] using
      stepTerms_word_length_le i (leibnizTerms e u) u.length ih

theorem expandTerms_word_length_le (u : List (Fin d)) (ts : List (LeibnizTerm d)) (n : ℕ)
    (h : ∀e v,(e,v)∈ts→v.length≤n) : ∀e v,(e,v)∈expandTerms u ts→v.length≤u.length+n := by
  intro e v hv
  obtain ⟨a,w,hw,t,ht,rfl⟩ := RowExpr.mem_expandTerms u ts hv
  rw [List.length_append]
  exact Nat.add_le_add (leibnizTerms_word_length_le a u e t ht) (h a w hw)

theorem operatorSymbol_append (ts us : List (LeibnizTerm d)) (z : Point d) :
    operatorSymbol (ts++us) z=operatorSymbol ts z+operatorSymbol us z := by simp [operatorSymbol]

theorem operatorSymbol_scale (a : RowExpr d) (ts : List (LeibnizTerm d)) (z : Point d) :
    operatorSymbol (scaleTerms a ts) z=MvPolynomial.C (a.eval z)*operatorSymbol ts z := by
  induction ts with
  | nil=>simp [scaleTerms,operatorSymbol]
  | cons t ts ih=>
    simp only [scaleTerms,List.map_cons,operatorSymbol,List.sum_cons,RowExpr.eval,map_mul] at ih ⊢
    rw [ih]
    ring

namespace RankData

/-- A residual row is expanded into its monic principal term and a lower-order
ordinary differential expression, retaining all coefficient derivatives. -/
def residualOperatorTerms (D : RankData d) : List (DifferentialResidualTerm d) → List (LeibnizTerm d)
  | []=>[]
  | t::ts=>(t.coefficient,t.word++[t.source,t.source])::
      (scaleTerms t.coefficient (expandTerms t.word (D.lowerTerms t.source))++D.residualOperatorTerms ts)

theorem termSum_residualOperatorTerms (D : RankData d) (rs : List (DifferentialResidualTerm d))
    {f : Point d → ℂ} (hf : AnalyticOnNhd ℂ f (Regular d)) :
    EqOn (termSum (D.residualOperatorTerms rs) f) (D.residualSum rs f) (Regular d) := by
  induction rs with
  | nil=>intro z hz; rfl
  | cons t rs ih=>
    intro z hz
    have hop : D.operator t.source f=secondPartial t.source f+termSum (D.lowerTerms t.source) f := by
      funext w
      change D.operator t.source f w=secondPartial t.source f w+termSum (D.lowerTerms t.source) f w
      rw [termSum_lowerTerms]
      ring
    have hsplit := wordDerivative_add t.word (regular_isOpen d)
      (f:=secondPartial t.source f) (g:=termSum (D.lowerTerms t.source) f)
      (fun w hw=>analyticAt_coordDeriv (analyticAt_coordDeriv (hf w hw) t.source) t.source)
      (fun w hw=>analyticAt_termSum (D.lowerTerms t.source) (hf w hw) (regular_collisionFree hw)) hz
    have hw : wordDerivative t.word (D.operator t.source f) z=
        wordDerivative (t.word++[t.source,t.source]) f z+
          termSum (expandTerms t.word (D.lowerTerms t.source)) f z := by
      rw [hop,hsplit]
      change wordDerivative t.word (secondPartial t.source f) z+
        wordDerivative t.word (termSum (D.lowerTerms t.source) f) z=_
      rw [wordDerivative_termSum _ _ (regular_isOpen d) (fun _ hw=>regular_collisionFree hw) hf hz,
        wordDerivative_append]
      rfl
    simp only [residualOperatorTerms,termSum,termSum_append,termSum_scaleTerms,residualSum,ih hz,hw]
    ring

/-- The correction in each left multiple has one fewer derivative than its
monic principal term. -/
theorem residual_lower_totalDegree (D : RankData d) (t : DifferentialResidualTerm d) (z : Point d) :
    (operatorSymbol (scaleTerms t.coefficient (expandTerms t.word (D.lowerTerms t.source))) z).totalDegree≤
      t.word.length+1 := by
  rw [operatorSymbol_scale]
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_C,zero_add]
  exact totalDegree_operatorSymbol_le _ z _
    (expandTerms_word_length_le t.word (D.lowerTerms t.source) 1 (D.lowerTerms_word_length_le t.source))

/-- At the largest possible row order only the monic repeated-coordinate
terms contribute; every differentiated lower coefficient drops out. -/
theorem coeff_residualOperatorTerms_top (D : RankData d) (rs : List (DifferentialResidualTerm d))
    (z : Point d) (n : ℕ) (a : Fin d →₀ ℕ)
    (ha : a.sum (fun _ m=>m)=n+2) (horder : ∀t∈rs,t.word.length≤n) :
    MvPolynomial.coeff a (operatorSymbol (D.residualOperatorTerms rs) z)=
      (rs.map (fun t=>if wordIndex (t.word++[t.source,t.source])=a then t.coefficient.eval z else 0)).sum := by
  induction rs with
  | nil=>simp [residualOperatorTerms,operatorSymbol]
  | cons t rs ih=>
    have hlow : MvPolynomial.coeff a
        (operatorSymbol (scaleTerms t.coefficient (expandTerms t.word (D.lowerTerms t.source))) z)=0 := by
      apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      change _<a.sum (fun _ m=>m)
      rw [ha]
      have ht := horder t (List.mem_cons_self ..)
      exact (D.residual_lower_totalDegree t z).trans_lt (by omega)
    have htail := ih (fun t ht=>horder t (List.mem_cons_of_mem _ ht))
    change MvPolynomial.coeff a
      (operatorSymbol ([(t.coefficient,t.word++[t.source,t.source])]++
        scaleTerms t.coefficient (expandTerms t.word (D.lowerTerms t.source))++D.residualOperatorTerms rs) z)=_
    rw [operatorSymbol_append,operatorSymbol_append,MvPolynomial.coeff_add,MvPolynomial.coeff_add,
      hlow,htail,coeff_operatorSymbol]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,zero_add]

/-- Leading coefficient cancellation is forced by a square-free ideal
identity. This uses all analytic tests through the faithful full symbol. -/
theorem principal_residual_cancellation (D : RankData d)
    (ts us : List (LeibnizTerm d)) (rs : List (DifferentialResidualTerm d))
    (hidentity : ∀f,AnalyticOnNhd ℂ f (Regular d)→∀z∈Regular d,
      termSum ts f z=termSum us f z+D.residualSum rs f z)
    (hts : ∀e u,(e,u)∈ts→u.Nodup) (hus : ∀e u,(e,u)∈us→u.Nodup)
    (n : ℕ) (horder : ∀t∈rs,t.word.length≤n)
    (a : Fin d →₀ ℕ) (ha : a.sum (fun _ m=>m)=n+2) (harep : ∃i,2≤a i)
    {z : Point d} (hz : z∈Regular d) :
    (rs.map (fun t=>if wordIndex (t.word++[t.source,t.source])=a then t.coefficient.eval z else 0)).sum=0 := by
  have he := operatorSymbol_eq_of_identity ts (us++D.residualOperatorTerms rs) hz (by
    intro f hf z hz
    rw [termSum_append,D.termSum_residualOperatorTerms rs hf hz]
    exact hidentity f hf z hz)
  have hc := congrArg (MvPolynomial.coeff a) he
  rw [operatorSymbol_append,MvPolynomial.coeff_add,
    coeff_operatorSymbol_eq_zero_of_squareFree ts z a hts harep,
    coeff_operatorSymbol_eq_zero_of_squareFree us z a hus harep,
    D.coeff_residualOperatorTerms_top rs z n a ha horder,zero_add] at hc
  exact hc.symm

end RankData
end

end BourgadeHuang.EdgeCMS.LocalRank
