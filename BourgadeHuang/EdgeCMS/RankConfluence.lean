import BourgadeHuang.EdgeCMS.RankSymbols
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

/-- Distinct repeated symbols in one commutative word leave a common prefix. -/
theorem repeated_word_overlap {α : Type*} [DecidableEq α] (u v : List α) (i j : α)
    (hij : i≠j) (h : (u++[i,i]).Perm (v++[j,j])) :
    ∃w,u.Perm (w++[j,j]) ∧ v.Perm (w++[i,i]) := by
  have hc := h.count_eq j
  simp [List.count_append,List.count_cons,hij,Ne.symm hij] at hc
  have huj : j∈u := List.count_pos_iff.mp (by omega)
  have huj' : j∈u.erase j := List.count_pos_iff.mp (by rw [List.count_erase_self];omega)
  let w := (u.erase j).erase j
  have hp : u.Perm ([j,j]++w) :=
    (List.perm_cons_erase huj).trans ((List.perm_cons_erase huj').cons j)
  have hu : u.Perm (w++[j,j]) := hp.trans List.perm_append_comm
  refine ⟨w,hu,?_⟩
  have h₁ := (hu.symm.append_right [i,i]).trans h
  have h₂ : ((w++[j,j])++[i,i]).Perm ((w++[i,i])++[j,j]) := by
    simp only [List.append_assoc]
    exact List.Perm.append_left w List.perm_append_comm
  exact ((List.perm_append_right_iff [j,j]).mp (h₂.symm.trans h₁)).symm

theorem wordDerivative_sub {d : ℕ} (u : List (Fin d)) {U : Set (Point d)}
    (hU : IsOpen U) {f g : Point d → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    EqOn (wordDerivative u (f-g)) (wordDerivative u f-wordDerivative u g) U := by
  have he : f-g=f+(fun w=>(-1:ℂ)*g w) := by funext w; simp [sub_eq_add_neg]
  intro z hz
  rw [he,wordDerivative_add u hU hf (analyticOnNhd_const.mul hg) hz]
  change wordDerivative u f z+wordDerivative u (fun w=>(-1:ℂ)*g w) z=_
  rw [wordDerivative_const_mul u (-1) hU hg hz]
  simp [sub_eq_add_neg]

namespace RankData
variable {d : ℕ}

/-- Every critical-pair relation holds after an arbitrary outer derivative
word, written without derivatives of the constant coefficients ±1. -/
theorem critical_word_identity (β : ℂ) (c : Fin d → ℂ)
    (i j : Fin d) (hij : i≠j) (hβ : β≠0) (hc : ∀k,c k= -1 ∨ c k=β/2)
    (u : List (Fin d)) {f : Point d → ℂ} (hf : AnalyticOnNhd ℂ f (Regular d))
    {z : Point d} (hz : z∈Regular d) :
    wordDerivative (u++[j,j]) ((general β c).operator i f) z-
      wordDerivative (u++[i,i]) ((general β c).operator j f) z=
      (general β c).residualSum (expandResiduals u (criticalResiduals β c i j)) f z := by
  let D := general β c
  have hop (a : Fin d) : AnalyticOnNhd ℂ (D.operator a f) (Regular d) :=
    fun w hw=>D.analyticAt_operator (hf w hw) (regular_collisionFree hw) a
  have he : EqOn (secondPartial j (D.operator i f)-secondPartial i (D.operator j f))
      (D.residualSum (criticalResiduals β c i j) f) (Regular d) := by
    intro w hw
    have hh := residualSum_criticalPair β c i j (hf w hw) hw hij hβ hc
    simpa only [residualSum,RowExpr.eval,wordDerivative,one_mul,neg_one_mul,add_zero,sub_eq_add_neg,secondPartial]
      using hh
  have hh := wordDerivative_congr u (regular_isOpen d) he hz
  rw [wordDerivative_sub u (regular_isOpen d)
      (f:=secondPartial j (D.operator i f)) (g:=secondPartial i (D.operator j f))
      (fun w hw=>analyticAt_coordDeriv (analyticAt_coordDeriv (hop i w hw) j) j)
      (fun w hw=>analyticAt_coordDeriv (analyticAt_coordDeriv (hop j w hw) i) i) hz,
    D.wordDerivative_residualSum u (criticalResiduals β c i j) hf hz] at hh
  simpa only [wordDerivative_append,wordDerivative,secondPartial,Pi.sub_apply] using hh

/-- Two residual terms with the same principal monomial admit a replacement
whose left derivative words are strictly shorter. -/
theorem residual_pair_order_drop (β : ℂ) (c : Fin d → ℂ)
    (hβ : β≠0) (hc : ∀k,c k= -1 ∨ c k=β/2)
    (a : RowExpr d) (u v : List (Fin d)) (i j : Fin d)
    (hkey : (u++[i,i]).Perm (v++[j,j])) :
    ∃rs : List (DifferentialResidualTerm d),(∀t∈rs,t.word.length<u.length) ∧
      (general β c).ResidualEquivalent
        [⟨a,u,i⟩,⟨.mul (.const (-1)) a,v,j⟩] rs := by
  by_cases hij : i=j
  · subst j
    have huv := (List.perm_append_right_iff [i,i]).mp hkey
    refine ⟨[],by simp,?_⟩
    intro f hf z hz
    have he := wordDerivative_perm huv (regular_isOpen d)
      (fun w hw=>(general β c).analyticAt_operator (hf w hw) (regular_collisionFree hw) i) hz
    simp only [residualSum,RowExpr.eval,he]
    ring
  · obtain ⟨w,huw,hvw⟩ := repeated_word_overlap u v i j hij hkey
    refine ⟨scaleResiduals a (expandResiduals w (criticalResiduals β c i j)),?_,?_⟩
    · intro t ht
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
      have hl := expanded_criticalResiduals_order_drop β c i j w s hs
      have he := huw.length_eq
      simp only [List.length_append,List.length_cons,List.length_nil] at he
      simpa only [←he] using hl
    · intro f hf z hz
      have hop (r : Fin d) : AnalyticOnNhd ℂ ((general β c).operator r f) (Regular d) :=
        fun w hw=>(general β c).analyticAt_operator (hf w hw) (regular_collisionFree hw) r
      rw [residualSum_scaleResiduals]
      simp only [residualSum,RowExpr.eval,add_zero]
      rw [wordDerivative_perm huw (regular_isOpen d) (hop i) hz,
        wordDerivative_perm hvw (regular_isOpen d) (hop j) hz,
        ←critical_word_identity β c i j hij hβ hc w hf hz]
      ring

end RankData
end

section
open RowExpr
variable {d : ℕ}

namespace DifferentialResidualTerm

def principalIndex (t : DifferentialResidualTerm d) : Fin d →₀ ℕ :=
  wordIndex (t.word++[t.source,t.source])

theorem principalIndex_degree (t : DifferentialResidualTerm d) :
    t.principalIndex.sum (fun _ n=>n)=t.word.length+2 := by
  simp [principalIndex,wordIndex_degree]

theorem length_eq_of_principalIndex_eq {t p : DifferentialResidualTerm d}
    (h : t.principalIndex=p.principalIndex) : t.word.length=p.word.length := by
  have hh := congrArg (fun a : Fin d →₀ ℕ=>a.sum (fun _ n=>n)) h
  dsimp only at hh
  rw [principalIndex_degree,principalIndex_degree] at hh
  omega

theorem principalIndex_repeated (t : DifferentialResidualTerm d) :
    ∃i,2≤t.principalIndex i := by
  refine ⟨t.source,?_⟩
  simp [principalIndex,wordIndex_apply,List.count_append]

end DifferentialResidualTerm

namespace RankData
variable (β : ℂ) (c : Fin d → ℂ)
variable (hβ : β≠0) (hc : ∀i,c i= -1 ∨ c i=β/2)

def pivotReplacement (p t : DifferentialResidualTerm d) : List (DifferentialResidualTerm d) :=
  if h : t.principalIndex=p.principalIndex then
    Classical.choose (residual_pair_order_drop β c hβ hc t.coefficient t.word p.word t.source p.source
      ((wordIndex_eq_iff_perm _ _).mp h))
  else [t]

theorem pivotReplacement_short (p t : DifferentialResidualTerm d)
    (h : t.principalIndex=p.principalIndex) :
    ∀s∈pivotReplacement β c hβ hc p t,s.word.length<t.word.length := by
  unfold pivotReplacement
  rw [dif_pos h]
  exact (Classical.choose_spec (residual_pair_order_drop β c hβ hc t.coefficient t.word p.word
    t.source p.source ((wordIndex_eq_iff_perm _ _).mp h))).1

theorem pivotReplacement_identity (p t : DifferentialResidualTerm d)
    {f : Point d → ℂ} (hf : AnalyticOnNhd ℂ f (Regular d))
    {z : Point d} (hz : z∈Regular d) :
    (general β c).residualSum [t] f z=
      (general β c).residualSum (pivotReplacement β c hβ hc p t) f z+
      (if t.principalIndex=p.principalIndex then t.coefficient.eval z else 0)*
        wordDerivative p.word ((general β c).operator p.source f) z := by
  classical
  by_cases h : t.principalIndex=p.principalIndex
  · have he := (Classical.choose_spec (residual_pair_order_drop β c hβ hc t.coefficient t.word p.word
      t.source p.source ((wordIndex_eq_iff_perm _ _).mp h))).2 f hf hz
    simp only [pivotReplacement,dif_pos h,if_pos h]
    simp only [residualSum,RowExpr.eval,add_zero] at he ⊢
    linear_combination he
  · simp [pivotReplacement,h]

def reduceAtPivot (p : DifferentialResidualTerm d) (rs : List (DifferentialResidualTerm d)) :=
  rs.flatMap (pivotReplacement β c hβ hc p)

theorem reduceAtPivot_identity (p : DifferentialResidualTerm d) (rs : List (DifferentialResidualTerm d))
    {f : Point d → ℂ} (hf : AnalyticOnNhd ℂ f (Regular d))
    {z : Point d} (hz : z∈Regular d) :
    (general β c).residualSum rs f z=
      (general β c).residualSum (reduceAtPivot β c hβ hc p rs) f z+
      (rs.map (fun t=>if t.principalIndex=p.principalIndex then t.coefficient.eval z else 0)).sum*
        wordDerivative p.word ((general β c).operator p.source f) z := by
  induction rs with
  | nil=>simp [reduceAtPivot,residualSum]
  | cons t rs ih=>
    have hh := pivotReplacement_identity β c hβ hc p t hf hz
    simp only [residualSum,add_zero] at hh
    simp only [reduceAtPivot,List.flatMap_cons,residualSum_append,List.map_cons,List.sum_cons,residualSum]
    rw [hh,ih]
    change _ = (general β c).residualSum (pivotReplacement β c hβ hc p t) f z +
      (general β c).residualSum (reduceAtPivot β c hβ hc p rs) f z + _
    ring

theorem reduceAtPivot_order (p : DifferentialResidualTerm d) (rs : List (DifferentialResidualTerm d))
    (n : ℕ) (horder : ∀t∈rs,t.word.length≤n) :
    ∀s∈reduceAtPivot β c hβ hc p rs,s.word.length≤n := by
  intro s hs
  obtain ⟨t,ht,hs⟩ := List.mem_flatMap.mp hs
  by_cases h : t.principalIndex=p.principalIndex
  · exact (pivotReplacement_short β c hβ hc p t h s hs).le.trans (horder t ht)
  · simp only [pivotReplacement,dif_neg h,List.mem_singleton] at hs
    exact hs ▸ horder t ht

/-- Number of terms at a specified left-derivative order. -/
def residualTopCount (n : ℕ) (rs : List (DifferentialResidualTerm d)) : ℕ :=
  (rs.filter (fun t=>t.word.length=n)).length

@[simp] theorem residualTopCount_nil (n : ℕ) : residualTopCount n ([] : List (DifferentialResidualTerm d))=0 := rfl
@[simp] theorem residualTopCount_cons (n : ℕ) (t : DifferentialResidualTerm d) (rs) :
    residualTopCount n (t::rs)=(if t.word.length=n then 1 else 0)+residualTopCount n rs := by
  classical
  by_cases h : t.word.length=n <;> simp [residualTopCount,h,Nat.add_comm]
@[simp] theorem residualTopCount_append (n : ℕ) (rs qs : List (DifferentialResidualTerm d)) :
    residualTopCount n (rs++qs)=residualTopCount n rs+residualTopCount n qs := by
  simp [residualTopCount]

theorem residualTopCount_eq_zero (n : ℕ) (rs : List (DifferentialResidualTerm d))
    (h : ∀t∈rs,t.word.length≠n) : residualTopCount n rs=0 := by
  induction rs with
  | nil=>rfl
  | cons t rs ih=>
    rw [residualTopCount_cons,if_neg (h t (List.mem_cons_self ..)),zero_add]
    exact ih (fun t ht=>h t (List.mem_cons_of_mem _ ht))

theorem pivotReplacement_topCount_le (p t : DifferentialResidualTerm d) (n : ℕ)
    (ht : t.word.length≤n) :
    residualTopCount n (pivotReplacement β c hβ hc p t)≤(if t.word.length=n then 1 else 0) := by
  classical
  by_cases h : t.principalIndex=p.principalIndex
  · rw [residualTopCount_eq_zero n _ (fun s hs=>by
      have hh := pivotReplacement_short β c hβ hc p t h s hs
      omega)]
    exact Nat.zero_le _
  · simp [pivotReplacement,h]

theorem reduceAtPivot_topCount_le (p : DifferentialResidualTerm d) (rs : List (DifferentialResidualTerm d))
    (n : ℕ) (horder : ∀t∈rs,t.word.length≤n) :
    residualTopCount n (reduceAtPivot β c hβ hc p rs)≤residualTopCount n rs := by
  induction rs with
  | nil=>simp [reduceAtPivot]
  | cons t rs ih=>
    simp only [reduceAtPivot,List.flatMap_cons,residualTopCount_append,residualTopCount_cons]
    exact Nat.add_le_add (pivotReplacement_topCount_le β c hβ hc p t n (horder t (List.mem_cons_self ..)))
      (ih (fun t ht=>horder t (List.mem_cons_of_mem _ ht)))

theorem reduceAtPivot_topCount_lt (p : DifferentialResidualTerm d) (rs : List (DifferentialResidualTerm d))
    (n : ℕ) (hp : p∈rs) (hpn : p.word.length=n) (horder : ∀t∈rs,t.word.length≤n) :
    residualTopCount n (reduceAtPivot β c hβ hc p rs)<residualTopCount n rs := by
  induction rs with
  | nil=>simp at hp
  | cons t rs ih=>
    have htail : ∀t∈rs,t.word.length≤n := fun t ht=>horder t (List.mem_cons_of_mem _ ht)
    simp only [reduceAtPivot,List.flatMap_cons,residualTopCount_append,residualTopCount_cons]
    rcases List.mem_cons.mp hp with rfl|hp
    · have he : residualTopCount n (pivotReplacement β c hβ hc p p)=0 :=
        residualTopCount_eq_zero n _ (fun s hs=>by
          have hh := pivotReplacement_short β c hβ hc p p rfl s hs
          omega)
      rw [he,if_pos hpn,zero_add]
      have hh := reduceAtPivot_topCount_le β c hβ hc p rs n htail
      change residualTopCount n (reduceAtPivot β c hβ hc p rs)<_
      omega
    · have hh := pivotReplacement_topCount_le β c hβ hc p t n (horder t (List.mem_cons_self ..))
      have hi := ih hp htail
      change residualTopCount n (pivotReplacement β c hβ hc p t)+
        residualTopCount n (reduceAtPivot β c hβ hc p rs)<_
      omega

end RankData
end

section
open RowExpr
namespace RankData
variable {d : ℕ}

/-- Highest-symbol cancellation and the critical-pair reductions eliminate
all residual rows, by induction on their order and then their finite number. -/
theorem squareFree_residual_zero (β : ℂ) (c : Fin d → ℂ)
    (hβ : β≠0) (hc : ∀i,c i= -1 ∨ c i=β/2)
    (ts us : List (LeibnizTerm d))
    (hts : ∀e u,(e,u)∈ts→u.Nodup) (hus : ∀e u,(e,u)∈us→u.Nodup)
    (n : ℕ) (rs : List (DifferentialResidualTerm d))
    (horder : ∀t∈rs,t.word.length≤n)
    (hidentity : ∀f,AnalyticOnNhd ℂ f (Regular d)→∀z∈Regular d,
      termSum ts f z=termSum us f z+(general β c).residualSum rs f z) :
    ∀f,AnalyticOnNhd ℂ f (Regular d)→∀z∈Regular d,
      (general β c).residualSum rs f z=0 := by
  classical
  induction n using Nat.strong_induction_on generalizing rs with
  | h n ihn=>
    generalize hk : residualTopCount n rs=k
    induction k using Nat.strong_induction_on generalizing rs with
    | h k ihk=>
      by_cases hex : ∃p∈rs,p.word.length=n
      · obtain ⟨p,hp,hpn⟩ := hex
        let qs := reduceAtPivot β c hβ hc p rs
        have hqorder : ∀t∈qs,t.word.length≤n := reduceAtPivot_order β c hβ hc p rs n horder
        have hqcount : residualTopCount n qs<k := by
          rw [←hk]
          exact reduceAtPivot_topCount_lt β c hβ hc p rs n hp hpn horder
        have heq : ∀f,AnalyticOnNhd ℂ f (Regular d)→∀z∈Regular d,
            (general β c).residualSum rs f z=(general β c).residualSum qs f z := by
          intro f hf z hz
          have hcancel := (general β c).principal_residual_cancellation ts us rs hidentity hts hus n horder
            p.principalIndex (by rw [DifferentialResidualTerm.principalIndex_degree,hpn])
            p.principalIndex_repeated hz
          change (rs.map (fun t=>if t.principalIndex=p.principalIndex then t.coefficient.eval z else 0)).sum=0 at hcancel
          have he := reduceAtPivot_identity β c hβ hc p rs hf hz
          change _=(general β c).residualSum qs f z+_ at he
          rw [hcancel,zero_mul,add_zero] at he
          exact he
        have hqidentity : ∀f,AnalyticOnNhd ℂ f (Regular d)→∀z∈Regular d,
            termSum ts f z=termSum us f z+(general β c).residualSum qs f z := by
          intro f hf z hz
          rw [←heq f hf z hz]
          exact hidentity f hf z hz
        intro f hf z hz
        rw [heq f hf z hz]
        exact ihk (residualTopCount n qs) hqcount qs hqorder hqidentity rfl f hf z hz
      · have hne : ∀t∈rs,t.word.length≠n := by
          intro t ht he
          exact hex ⟨t,ht,he⟩
        by_cases hn : n=0
        · have hrs : rs=[] := by
            cases rs with
            | nil=>rfl
            | cons t rs=>
              have h₁ := horder t (List.mem_cons_self ..)
              have h₂ := hne t (List.mem_cons_self ..)
              omega
          subst rs
          intro f hf z hz
          rfl
        · have hsmall : ∀t∈rs,t.word.length≤n-1 := by
            intro t ht
            have h₁ := horder t ht
            have h₂ := hne t ht
            omega
          exact ihn (n-1) (by omega) rs hsmall hidentity

/-- The certified square-free normal form is unique as an operator on all
analytic functions, rather than merely on already-constructed PDE solutions. -/
theorem OperatorCongruent.squareFree_identity (β : ℂ) (c : Fin d → ℂ)
    (hβ : β≠0) (hc : ∀i,c i= -1 ∨ c i=β/2)
    {ts us : List (LeibnizTerm d)}
    (h : (general β c).OperatorCongruent ts us)
    (hts : ∀e u,(e,u)∈ts→u.Nodup) (hus : ∀e u,(e,u)∈us→u.Nodup) :
    ∀f,AnalyticOnNhd ℂ f (Regular d)→EqOn (termSum ts f) (termSum us f) (Regular d) := by
  obtain ⟨rs,hidentity⟩ := h
  let n := (rs.map (fun t=>t.word.length)).sum
  have horder : ∀t∈rs,t.word.length≤n := by
    intro t ht
    change t.word.length≤(rs.map (fun t=>t.word.length)).sum
    clear hidentity n
    induction rs with
    | nil=>simp at ht
    | cons s rs ih=>
      simp only [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp ht with rfl|ht
      · omega
      · have hh := ih ht
        omega
  intro f hf z hz
  have hzro := squareFree_residual_zero β c hβ hc ts us hts hus n rs horder hidentity f hf z hz
  simpa only [hzro,add_zero] using hidentity f hf z hz

theorem OperatorCongruent.squareFree_symbol (β : ℂ) (c : Fin d → ℂ)
    (hβ : β≠0) (hc : ∀i,c i= -1 ∨ c i=β/2)
    {ts us : List (LeibnizTerm d)}
    (h : (general β c).OperatorCongruent ts us)
    (hts : ∀e u,(e,u)∈ts→u.Nodup) (hus : ∀e u,(e,u)∈us→u.Nodup)
    {z : Point d} (hz : z∈Regular d) : operatorSymbol ts z=operatorSymbol us z :=
  operatorSymbol_eq_of_identity ts us hz (fun f hf _ hz=>h.squareFree_identity β c hβ hc hts hus f hf hz)

end RankData
end

end BourgadeHuang.EdgeCMS.LocalRank
