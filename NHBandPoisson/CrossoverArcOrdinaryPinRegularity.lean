module

public import NHBandPoisson.CrossoverArcOrdinaryCofactorPolynomial

/-! At fixed interpolation parameters, every restriction root is
almost surely a simple ordinary spectral pin for the shifted matrix. -/

@[expose] public noncomputable section

open Matrix Polynomial MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

variable {W l : ℕ}
local notation "I" => Site W l
local notation "M" => BandMatrix W l

private theorem crossoverArc_resultant_ne_zero_iff_no_common_root
    {p q : ℂ[X]} {m n : ℕ} (hp : p≠0) (hm : p.natDegree=m) (hn : q.natDegree≤n) :
    p.resultant q m n≠0 ↔ ∀ u : ℂ,p.eval u=0 → q.eval u≠0 := by
  rw [← hm,Polynomial.resultant_eq_prod_eval p q n hn (IsAlgClosed.splits p)]
  have hLead : p.leadingCoeff^n≠0 := pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hp)
  rw [show (p.leadingCoeff^n*(p.roots.map q.eval).prod≠0)↔(p.roots.map q.eval).prod≠0 from
    ⟨fun h h0 ↦ h (by rw [h0,mul_zero]),mul_ne_zero hLead⟩]
  change (p.roots.map q.eval).prod≠0 ↔ ∀ u : ℂ,p.IsRoot u → q.eval u≠0
  simp_rw [← Polynomial.mem_roots hp]
  generalize p.roots = T
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih => simp

private theorem crossoverArc_sum_principalMinor_diagonal_ne_zero
    (d : I→ℂ) (i : I) (hi : d i=0) (hj : ∀ j≠i,d j≠0) :
    (∑ k,(principalMinor (Matrix.diagonal d) k).det)≠0 := by
  have hMinor (k : I) : (principalMinor (Matrix.diagonal d) k).det=∏ j : DeletedSite k,d j.val := by
    rw [show principalMinor (Matrix.diagonal d) k=Matrix.diagonal (fun j : DeletedSite k ↦ d j.val) by
      ext j t
      have he : j.val=t.val ↔ j=t := Subtype.val_injective.eq_iff
      simp [principalMinor,Matrix.diagonal_apply,he],Matrix.det_diagonal]
  rw [Finset.sum_eq_single i]
  · rw [hMinor]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hj j.val j.property)
  · intro k _ hk
    rw [hMinor]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨i,Ne.symm hk⟩ : DeletedSite k)) hi
  · simp

set_option maxHeartbeats 3000000 in
theorem ae_crossoverWeightedPencil_ordinaryCofactor_ne_zero (hW : 0<W)
    (S : Finset I) (b v : I→ℂ) (hv : ∀ i∈S,v i≠0) :
    ∀ᵐ A ∂matrixLaw W l,∀ u : ℂ,
      (crossoverWeightedPencilPolynomial S (A+Matrix.diagonal b) v).eval u=0 →
      (crossoverWeightedPencilOrdinaryCofactorPolynomial S (A+Matrix.diagonal b) v).eval u≠0 := by
  let : NullSingletonClass (entryLaw W) := entryLaw_nullSingletonClass hW
  let K := MvPolynomial (DirectedEntry W l) ℂ
  let M₀ : Matrix I I K := symbolicBandMatrix W l+Matrix.diagonal (fun i ↦ MvPolynomial.C (b i))
  let P := crossoverWeightedPencilPolynomial S M₀ (fun i ↦ MvPolynomial.C (v i))
  let Q := crossoverWeightedPencilOrdinaryCofactorPolynomial S M₀ (fun i ↦ MvPolynomial.C (v i))
  let F := P.resultant Q S.card S.card
  let p (A : M) := crossoverWeightedPencilPolynomial S (A+Matrix.diagonal b) v
  let q (A : M) := crossoverWeightedPencilOrdinaryCofactorPolynomial S (A+Matrix.diagonal b) v
  have hM (x : DirectedEntry W l→ℂ) : M₀.map (MvPolynomial.eval x)=assemble x+Matrix.diagonal b := by
    unfold M₀
    ext i j
    simp only [Matrix.map_apply,Matrix.add_apply,map_add]
    have h := congrArg (fun B : BandMatrix W l ↦ B i j) (symbolicBandMatrix_map_eval x)
    change MvPolynomial.eval x (symbolicBandMatrix W l i j)=assemble x i j at h
    rw [h]
    by_cases h' : i=j
    · subst j
      simp
    · simp [Matrix.diagonal_apply_ne _ h']
  have hP (x : DirectedEntry W l→ℂ) : P.map (MvPolynomial.eval x)=p (assemble x) := by
    unfold P p
    rw [map_crossoverWeightedPencilPolynomial,hM]
    simp
  have hQ (x : DirectedEntry W l→ℂ) : Q.map (MvPolynomial.eval x)=q (assemble x) := by
    unfold Q q
    rw [map_crossoverWeightedPencilOrdinaryCofactorPolynomial,hM]
    simp
  have hF (x : DirectedEntry W l→ℂ) : MvPolynomial.eval x F=
      (p (assemble x)).resultant (q (assemble x)) S.card S.card := by
    unfold F
    rw [← Polynomial.resultant_map_map,hP,hQ]
  let e := Fintype.equivFin I
  let r (i : I) : ℂ := ((e i).val:ℂ)
  have hr : Function.Injective r := by
    intro i j h
    apply e.injective
    apply Fin.ext
    change ((e i).val:ℂ)=((e j).val:ℂ) at h
    exact_mod_cast h
  let d (i : I) := if i∈S then -v i*r i else 1
  obtain ⟨x,hx⟩ := diagonal_realizable (fun i ↦ d i-b i)
  have hDiag : assemble x+Matrix.diagonal b=Matrix.diagonal d := by
    rw [hx]
    ext i j
    by_cases h : i=j <;> simp [h]
  have hMin : (Matrix.diagonal d).submatrix (Subtype.val : (Sᶜ : Finset I)→I)
      (Subtype.val : (Sᶜ : Finset I)→I)=1 := by
    ext i j
    have hi : i.val∉S := Finset.mem_compl.mp i.property
    simp [Matrix.submatrix_apply,Matrix.diagonal_apply,Matrix.one_apply,Subtype.val_injective.eq_iff,d,hi]
  have hDeg : (p (assemble x)).natDegree=S.card := by
    unfold p
    rw [hDiag]
    exact natDegree_crossoverWeightedPencilPolynomial S _ v hv (by simp [hMin])
  have hp₀ : p (assemble x)≠0 := by
    have hCoeff : (p (assemble x)).coeff S.card≠0 := by
      unfold p
      rw [hDiag,coeff_crossoverWeightedPencilPolynomial_card,hMin,Matrix.det_one,mul_one]
      exact Finset.prod_ne_zero_iff.mpr hv
    exact fun h ↦ hCoeff (by simp [h])
  have hWitness (u : ℂ) (hu : (p (assemble x)).eval u=0) : (q (assemble x)).eval u≠0 := by
    let a (j : I) := if j∈S then v j*(u-r j) else 1
    have hA : (assemble x+Matrix.diagonal b)+Matrix.diagonal (fun j ↦ if j∈S then v j*u else 0)=
        Matrix.diagonal a := by
      rw [hDiag]
      ext i j
      by_cases h : i=j
      · subst j
        by_cases hi : i∈S <;> simp [a,d,hi,mul_sub] <;> ring
      · simp [Matrix.diagonal_apply_ne _ h]
    have hp : ∏ i,a i=0 := by
      change (crossoverWeightedPencilPolynomial S _ v).eval u=0 at hu
      rwa [eval_crossoverWeightedPencilPolynomial,hA,Matrix.det_diagonal] at hu
    obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hp
    have hiS : i∈S := by by_contra hn; simp [a,hn] at hi
    have hiProd : v i*(u-r i)=0 := by simpa only [a,ite_eq_left hiS] using hi
    have hiU : u=r i := sub_eq_zero.mp ((mul_eq_zero.mp hiProd).resolve_left (hv i hiS))
    have hNonzero (j : I) (hj : j≠i) : a j≠0 := by
      by_cases hjS : j∈S
      · simp only [a,ite_eq_left hjS]
        exact mul_ne_zero (hv j hjS) (sub_ne_zero.mpr (fun h ↦ hj (hr (h.symm.trans hiU))))
      · simp [a,hjS]
    unfold q
    rw [eval_crossoverWeightedPencilOrdinaryCofactorPolynomial,hA]
    exact crossoverArc_sum_principalMinor_diagonal_ne_zero a i hi hNonzero
  have hF₀ : F≠0 := by
    intro h
    have hDegQ := natDegree_crossoverWeightedPencilOrdinaryCofactorPolynomial_le S
      (assemble x+Matrix.diagonal b) v
    exact (crossoverArc_resultant_ne_zero_iff_no_common_root hp₀ hDeg hDegQ).mpr hWitness
      (by rw [← hF,h,map_zero])
  have hGeneric : ∀ᵐ A ∂matrixLaw W l,(p A).resultant (q A) S.card S.card≠0 := by
    rw [matrixLaw,(measurableEmbedding_assemble W l).ae_map_iff]
    filter_upwards [ae_eval_ne_zero_pi (entryLaw W) F hF₀] with y hy
    rwa [← hF]
  filter_upwards [hGeneric,ae_crossoverWeightedPencilPolynomial_degree_separable hW S b v hv] with A hA hDegree
  exact (crossoverArc_resultant_ne_zero_iff_no_common_root hDegree.2.ne_zero hDegree.1
    (natDegree_crossoverWeightedPencilOrdinaryCofactorPolynomial_le S _ v)).mp hA

set_option maxHeartbeats 2100000 in
theorem ae_crossoverArcRestrictionPencil_ordinaryCofactor_sum_ne
    (hW : 0<W) (U V : Finset I) (hVU : V⊆U) (H η : I→ℂ)
    {ε : ℂ} (hε : ε≠0) (s σ : ℂ) :
    ∀ᵐ A ∂matrixLaw W l,∀ u : ℂ,
      (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).eval u=0 →
      (∑ i,(principalMinor (crossoverArcRestrictionMatrix U V A H η ε s σ u) i).det)≠0 := by
  let G := crossoverArcRestrictionWeight U V s
  let S := if s=1 then V else U
  let b (i : I) := ε*(H i*G i+σ*η i)
  let v (i : I) := -ε*G i
  have hS (i : I) : i∈S ↔ G i≠0 := by
    by_cases hs : s=1
    · subst s
      by_cases hi : i∈V <;> simp [G,S,crossoverArcRestrictionWeight,hi]
    · by_cases hi : i∈V
      · simp [G,S,crossoverArcRestrictionWeight,hs,hi,hVU hi]
      · simp [G,S,crossoverArcRestrictionWeight,hs,hi,sub_ne_zero.mpr (Ne.symm hs)]
  have hv (i : I) (hi : i∈S) : v i≠0 := mul_ne_zero (neg_ne_zero.mpr hε) ((hS i).1 hi)
  have hMatrix (A : M) (u : ℂ) :
      (A+Matrix.diagonal b)+Matrix.diagonal (fun i ↦ if i∈S then v i*u else 0)=
        crossoverArcRestrictionMatrix U V A H η ε s σ u := by
    ext i j
    by_cases hij : i=j
    · subst j
      by_cases hi : i∈S
      · simp [crossoverArcRestrictionMatrix,b,v,G,hi]
        ring
      · have hG : G i=0 := not_ne_iff.mp (fun h ↦ hi ((hS i).2 h))
        simpa only [crossoverArcRestrictionMatrix,Matrix.add_apply,Matrix.diagonal_apply_eq,hi,ite_false,
          add_zero,b,G] using (show A i i+ε*(H i*G i+σ*η i)=A i i+ε*((H i-u)*G i+σ*η i)
            by rw [hG]; ring)
    · simp [crossoverArcRestrictionMatrix,Matrix.diagonal_apply_ne _ hij]
  filter_upwards [ae_crossoverWeightedPencil_ordinaryCofactor_ne_zero hW S b v hv] with A hA
  intro u hu
  have hu' : (crossoverWeightedPencilPolynomial S (A+Matrix.diagonal b) v).eval u=0 := by
    rwa [eval_crossoverWeightedPencilPolynomial,hMatrix,← eval_crossoverArcRestrictionPencilPolynomial U V hVU]
  have hQ := hA u hu'
  rw [eval_crossoverWeightedPencilOrdinaryCofactorPolynomial,hMatrix] at hQ
  exact hQ

theorem ae_crossoverArcRestrictionPencil_ordinaryPin_simple
    (hW : 0<W) (U V : Finset I) (hVU : V⊆U) (H η : I→ℂ)
    {ε : ℂ} (hε : ε≠0) (s σ : ℂ) :
    ∀ᵐ A ∂matrixLaw W l,∀ u : ℂ,
      (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).eval u=0 →
      (crossoverArcRestrictionMatrix U V A H η ε s σ u).charpoly.derivative.eval 0≠0 :=
  (ae_crossoverArcRestrictionPencil_ordinaryCofactor_sum_ne hW U V hVU H η hε s σ).mono
    fun A hA u hu ↦ crossoverArcCharpoly_derivative_zero_ne_of_cofactor_sum _ (hA u hu)

end NHBandPoisson
