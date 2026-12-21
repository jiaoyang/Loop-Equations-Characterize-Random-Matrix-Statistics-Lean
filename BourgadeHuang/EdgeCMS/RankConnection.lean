import BourgadeHuang.EdgeCMS.RankReduction
import BourgadeHuang.CMS.SectorialRows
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
theorem wordDerivative_eq_squareFreeDerivative {d : ℕ} {v : List (Fin d)} (hv : v.Nodup)
    {f : Point d → ℂ} (hf : AnalyticOnNhd ℂ f (Regular d)) :
    EqOn (wordDerivative v f) (squareFreeDerivative v.toFinset f) (Regular d) :=
  wordDerivative_perm (List.toFinset_toList hv).symm (regular_isOpen d) hf

theorem coordDeriv_squareFreeDerivative_of_not_mem {d : ℕ} (S : Finset (Fin d))
    {i : Fin d} (hi : i∉S) {f : Point d → ℂ}
    (hf : AnalyticOnNhd ℂ f (Regular d)) :
    EqOn (coordDeriv i (squareFreeDerivative S f)) (squareFreeDerivative (insert i S) f)
      (Regular d) := by
  have hv : (i::S.toList).Nodup := List.nodup_cons.mpr ⟨by simpa using hi,S.nodup_toList⟩
  have hh := wordDerivative_eq_squareFreeDerivative hv hf
  simpa only [List.toFinset_cons,Finset.toList_toFinset,wordDerivative,squareFreeDerivative] using hh

/-- The coefficient carries a formal differential weight. -/
structure RowTerm (d : ℕ) where
  coefficient : RowExpr d
  weight : ℕ
  target : Finset (Fin d)
  weighted : coefficient.RowWeight weight

namespace RowTerm

def evalSum {d : ℕ} (ts : List (RowTerm d)) (f : Point d → ℂ) (z : Point d) : ℂ :=
  (ts.map (fun t => t.coefficient.eval z*squareFreeDerivative t.target f z)).sum

@[simp] theorem evalSum_nil {d : ℕ} (f : Point d → ℂ) (z : Point d) :
    evalSum ([] : List (RowTerm d)) f z=0 := rfl

@[simp] theorem evalSum_cons {d : ℕ} (t : RowTerm d) (ts : List (RowTerm d))
    (f : Point d → ℂ) (z : Point d) : evalSum (t::ts) f z=
      t.coefficient.eval z*squareFreeDerivative t.target f z+evalSum ts f z := rfl


/-- The explicit differential-operator representation of a subset-indexed row. -/
def asTerms {d : ℕ} (ts : List (RowTerm d)) : List (RowExpr.LeibnizTerm d) :=
  ts.map (fun a => (a.coefficient,a.target.toList))

theorem termSum_asTerms {d : ℕ} (ts : List (RowTerm d))
    (f : Point d → ℂ) (z : Point d) :
    RowExpr.termSum (asTerms ts) f z=evalSum ts f z := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [asTerms,List.map_cons,RowExpr.termSum,evalSum_cons] at ih ⊢; rw [ih]; rfl

def IsCorrection {d : ℕ} (n : ℕ) (t : RowTerm d) : Prop :=
  1≤t.weight ∧ ((t.weight+t.target.card=n ∧ t.target.Nonempty) ∨ t.weight+t.target.card=n+1)

theorem IsCorrection.target_card_le {d n : ℕ} {t : RowTerm d}
    (ht : t.IsCorrection n) : t.target.card≤n := by obtain ⟨h,h'⟩ := ht; omega

theorem IsCorrection.target_card_lt_of_low {d n : ℕ} {t : RowTerm d}
    (ht : t.IsCorrection n) (hl : t.weight+t.target.card=n) : t.target.card<n := by
  obtain ⟨h,_⟩ := ht
  omega

end RowTerm

namespace RankData
open RowExpr

private theorem package_corrections {d n : ℕ} (ts : List (LeibnizTerm d))
    (hts : ∀a v,(a,v)∈ts→CorrectionTerm n a v) :
    ∃us : List (RowTerm d),(∀t∈us,t.IsCorrection n) ∧
      ∀f,AnalyticOnNhd ℂ f (Regular d)→
        EqOn (termSum ts f) (RowTerm.evalSum us f) (Regular d) := by
  induction ts with
  | nil => exact ⟨[],by simp,fun _ _ _ _ => rfl⟩
  | cons t ts ih =>
    rcases t with ⟨a,v⟩
    obtain ⟨hv,q,hq,hpos,hdeg⟩ := hts a v (List.mem_cons_self ..)
    obtain ⟨us,hus,heq⟩ := ih (fun a v hm => hts a v (List.mem_cons_of_mem _ hm))
    let t : RowTerm d := ⟨a,q,v.toFinset,hq⟩
    have ht : t.IsCorrection n := by
      change 1≤q ∧ ((q+v.toFinset.card=n ∧ v.toFinset.Nonempty) ∨ q+v.toFinset.card=n+1)
      simpa only [← Finset.card_pos,List.toFinset_card_of_nodup hv,List.ne_nil_iff_length_pos] using And.intro hpos hdeg
    refine ⟨t::us,?_,?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact ht
      · exact hus w hw
    · intro f hf z hz
      change a.eval z*wordDerivative v f z+termSum ts f z=
        a.eval z*squareFreeDerivative v.toFinset f z+RowTerm.evalSum us f z
      rw [wordDerivative_eq_squareFreeDerivative hv hf hz,heq f hf hz]

/-- The actual repeated-coordinate equation, with a finite subset-indexed row
and proved degrees of every coefficient. -/
theorem exists_squareFree_correction {d : ℕ} (D : RankData d)
    (S : Finset (Fin d)) (i : Fin d) (hi : i∈S) :
    ∃ts : List (RowTerm d),(∀t∈ts,t.IsCorrection S.card) ∧
      ∀f,D.IsSolution f→EqOn (coordDeriv i (squareFreeDerivative S f))
        (fun z => -(D.phase i)*squareFreeDerivative S f z-RowTerm.evalSum ts f z)
        (Regular d) := by
  obtain ⟨ts,hts,heq⟩ := D.exists_repeated_normalForm S.toList S.nodup_toList i
    (by simpa using hi)
  obtain ⟨us,hus,hueq⟩ := package_corrections ts hts
  refine ⟨us,by simpa using hus,?_⟩
  intro f hf z hz
  have hh := heq f hf hz
  dsimp only at hh
  change coordDeriv i (squareFreeDerivative S f) z=
    -(D.phase i)*squareFreeDerivative S f z-termSum ts f z at hh
  dsimp only
  rw [hh,hueq f hf.1 hz]



/-- The finite subset-indexed correction retains its explicit certificate on
all analytic tests, independently of existence of PDE solutions. -/
theorem exists_certified_squareFree_correction {d : ℕ} (D : RankData d)
    (S : Finset (Fin d)) (i : Fin d) (hi : i∈S) :
    ∃us : List (RowTerm d),(∀t∈us,t.IsCorrection S.card) ∧
      D.OperatorCongruent [(.const 1,i::S.toList)]
        ((.const (-(D.phase i)),S.toList)::scaleTerms (.const (-1)) (RowTerm.asTerms us)) := by
  obtain ⟨ts,hts,heq⟩ := D.exists_repeated_normalForm_certified S.toList S.nodup_toList i (by simpa using hi)
  obtain ⟨us,hus,hueq⟩ := package_corrections ts hts
  have hpack : D.OperatorCongruent ts (RowTerm.asTerms us) := by
    apply OperatorCongruent.of_identity
    intro f hf z hz
    rw [RowTerm.termSum_asTerms]
    exact hueq f hf hz
  exact ⟨us,by simpa using hus,heq.trans
    ((OperatorCongruent.refl [(.const (-(D.phase i)),S.toList)]).append (hpack.scale (.const (-1))))⟩

/-- A finite row chosen from the proved normal-form construction. -/
def correctionRow {d : ℕ} (D : RankData d) (S : Finset (Fin d)) (i : Fin d) :
    List (RowTerm d) :=
  if hi : i∈S then (D.exists_certified_squareFree_correction S i hi).choose else []

theorem correctionRow_spec {d : ℕ} (D : RankData d) (S : Finset (Fin d)) (i : Fin d) :
    ∀t∈D.correctionRow S i,t.IsCorrection S.card := by
  classical
  by_cases hi : i∈S
  · simpa only [correctionRow,dif_pos hi] using (D.exists_certified_squareFree_correction S i hi).choose_spec.1
  · simp [correctionRow,hi]

/-- The certificate retained by the selected finite correction row. -/
theorem correctionRow_certificate {d : ℕ} (D : RankData d)
    (S : Finset (Fin d)) {i : Fin d} (hi : i∈S) :
    D.OperatorCongruent [(.const 1,i::S.toList)]
      ((.const (-(D.phase i)),S.toList)::scaleTerms (.const (-1))
        (RowTerm.asTerms (D.correctionRow S i))) := by
  simpa only [correctionRow,dif_pos hi] using
    (D.exists_certified_squareFree_correction S i hi).choose_spec.2

theorem coordDeriv_squareFreeDerivative_of_mem {d : ℕ} (D : RankData d)
    (S : Finset (Fin d)) {i : Fin d} (hi : i∈S) {f : Point d → ℂ} (hf : D.IsSolution f) :
    EqOn (coordDeriv i (squareFreeDerivative S f))
      (fun z => -(D.phase i)*squareFreeDerivative S f z-
        RowTerm.evalSum (D.correctionRow S i) f z) (Regular d) := by
  intro z hz
  have hh := (D.correctionRow_certificate S hi).eqOn_solution hf hz
  simpa only [termSum,RowExpr.eval,one_mul,add_zero,wordDerivative,
    termSum_scaleTerms,RowTerm.termSum_asTerms,neg_one_mul,← sub_eq_add_neg,squareFreeDerivative] using hh

end RankData

namespace RowTerm

/-- Matrix entries of a finite correction row. -/
def matrixEntry {d : ℕ} (ts : List (RowTerm d)) (T : Finset (Fin d)) (z : Point d) : ℂ :=
  (ts.map (fun t => if t.target=T then t.coefficient.eval z else 0)).sum

theorem evalSum_eq_matrix {d : ℕ} (ts : List (RowTerm d))
    (f : Point d → ℂ) (z : Point d) :
    evalSum ts f z=∑T : Finset (Fin d),matrixEntry ts T z*squareFreeDerivative T f z := by
  classical
  induction ts with
  | nil => simp [evalSum,matrixEntry]
  | cons t ts ih =>
    simp only [evalSum_cons,matrixEntry,List.map_cons,List.sum_cons,add_mul,
      Finset.sum_add_distrib]
    simp only [matrixEntry] at ih
    rw [← ih]
    congr 1
    simp [ite_mul]

theorem analyticAt_matrixEntry {d : ℕ} (ts : List (RowTerm d))
    (T : Finset (Fin d)) {z : Point d} (hz : CollisionFree z) :
    AnalyticAt ℂ (matrixEntry ts T) z := by
  induction ts with
  | nil => exact analyticAt_const
  | cons t ts ih =>
    change AnalyticAt ℂ (fun w => (if t.target=T then t.coefficient.eval w else 0)+matrixEntry ts T w) z
    by_cases ht : t.target=T
    · simpa only [if_pos ht] using
        (RowExpr.analyticAt_eval t.coefficient hz).add ih
    · simpa only [if_neg ht,zero_add] using ih

end RowTerm

namespace RankData

/-- The actual first-order connection on the finite square-free jet vector. -/
def connection {d : ℕ} (D : RankData d) (i : Fin d) (z : Point d)
    (S T : Finset (Fin d)) : ℂ :=
  if i∈S then -(D.phase i)*(if T=S then 1 else 0)-
    RowTerm.matrixEntry (D.correctionRow S i) T z
  else if T=insert i S then 1 else 0

theorem analyticAt_connection {d : ℕ} (D : RankData d) (i : Fin d)
    (S T : Finset (Fin d)) {z : Point d} (hz : CollisionFree z) :
    AnalyticAt ℂ (fun w => D.connection i w S T) z := by
  unfold connection
  split
  · exact analyticAt_const.sub (RowTerm.analyticAt_matrixEntry _ _ hz)
  · exact analyticAt_const

/-- Every actual analytic solution satisfies the constructed finite first-order
system, with no separately supplied jet relation. -/
theorem coordDeriv_squareFreeDerivative_eq_connection {d : ℕ} (D : RankData d)
    {f : Point d → ℂ} (hf : D.IsSolution f) (S : Finset (Fin d)) (i : Fin d)
    {z : Point d} (hz : z∈Regular d) :
    coordDeriv i (squareFreeDerivative S f) z=
      ∑T : Finset (Fin d),D.connection i z S T*squareFreeDerivative T f z := by
  classical
  by_cases hi : i∈S
  · have hh := D.coordDeriv_squareFreeDerivative_of_mem S hi hf hz
    dsimp only at hh
    rw [hh,RowTerm.evalSum_eq_matrix]
    simp only [connection,if_pos hi,sub_mul,Finset.sum_sub_distrib]
    congr 1
    simp [ite_mul,Finset.mul_sum]
  · rw [coordDeriv_squareFreeDerivative_of_not_mem S hi hf.1 hz]
    simp [connection,hi,ite_mul]

end RankData
end

section
namespace RowTerm

/-- The explicit rational expression represented by a collected matrix entry. -/
def matrixExpression {d : ℕ} : List (RowTerm d) → Finset (Fin d) → RowExpr d
  | [],_ => .const 0
  | t::ts,T => .add (if t.target=T then t.coefficient else .const 0) (matrixExpression ts T)

@[simp] theorem eval_matrixExpression {d : ℕ} (ts : List (RowTerm d))
    (T : Finset (Fin d)) (z : Point d) : (matrixExpression ts T).eval z=matrixEntry ts T z := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      simp only [matrixExpression,RowExpr.eval,matrixEntry,List.map_cons,List.sum_cons]
      rw [ih]
      split <;> rfl

end RowTerm
namespace RankData
open RowExpr
variable {d : ℕ} (D : RankData d)

/-- A genuine rational expression for every connection coefficient. -/
def connectionCoefficient (i : Fin d) (S T : Finset (Fin d)) : RowExpr d :=
  if i∈S then .add (.const (-(D.phase i)*(if T=S then 1 else 0)))
    (.mul (.const (-1)) (RowTerm.matrixExpression (D.correctionRow S i) T))
  else .const (if T=insert i S then 1 else 0)

@[simp] theorem eval_connectionCoefficient (i : Fin d) (S T : Finset (Fin d)) (z : Point d) :
    (D.connectionCoefficient i S T).eval z=D.connection i z S T := by
  unfold connectionCoefficient connection
  split <;> simp only [eval,RowTerm.eval_matrixExpression,neg_one_mul,sub_eq_add_neg]

/-- The complete square-free row, including the explicit phase diagonal. -/
def connectionTerms (i : Fin d) (S : Finset (Fin d)) : List (LeibnizTerm d) :=
  (Finset.univ : Finset (Finset (Fin d))).toList.map
    (fun T => (D.connectionCoefficient i S T,T.toList))

private theorem termSum_map {ι : Type*} (l : List ι)
    (a : ι → RowExpr d) (w : ι → List (Fin d)) (f : Point d → ℂ) (z : Point d) :
    termSum (l.map (fun t => (a t,w t))) f z=
      (l.map (fun t => (a t).eval z*wordDerivative (w t) f z)).sum := by
  induction l with
  | nil => rfl
  | cons t l ih => simp only [List.map_cons,termSum,List.sum_cons,ih]

theorem termSum_connectionTerms (i : Fin d) (S : Finset (Fin d))
    (f : Point d → ℂ) (z : Point d) :
    termSum (D.connectionTerms i S) f z=
      ∑T : Finset (Fin d),D.connection i z S T*squareFreeDerivative T f z := by
  unfold connectionTerms
  rw [termSum_map]
  simp only [eval_connectionCoefficient,squareFreeDerivative]
  rw [← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]

/-- A certificate for the genuine row reduction, with no solution-existence
or confluence assumption. -/
theorem connectionTerms_certificate (i : Fin d) (S : Finset (Fin d)) :
    D.OperatorCongruent [(.const 1,i::S.toList)] (D.connectionTerms i S) := by
  classical
  by_cases hi : i∈S
  · apply (D.correctionRow_certificate S hi).trans
    apply OperatorCongruent.of_identity
    intro f hf z hz
    rw [D.termSum_connectionTerms]
    simp only [termSum,eval,termSum_scaleTerms,RowTerm.termSum_asTerms,
      neg_one_mul,← sub_eq_add_neg,squareFreeDerivative,connection,if_pos hi]
    rw [RowTerm.evalSum_eq_matrix]
    simp only [sub_mul,Finset.sum_sub_distrib]
    congr 1
    simp [ite_mul,Finset.mul_sum,squareFreeDerivative]
  · apply OperatorCongruent.of_identity
    intro f hf z hz
    rw [D.termSum_connectionTerms]
    simp only [termSum,eval,one_mul,add_zero,wordDerivative]
    rw [show wordDerivative S.toList f=squareFreeDerivative S f from rfl,
      coordDeriv_squareFreeDerivative_of_not_mem S hi hf hz]
    simp [connection,hi,ite_mul]

end RankData
end

end BourgadeHuang.EdgeCMS.LocalRank
