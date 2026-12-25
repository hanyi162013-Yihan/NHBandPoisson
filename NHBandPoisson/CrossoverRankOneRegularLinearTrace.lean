module

public import NHBandPoisson.CrossoverRankOneRegularQuadraticDeterminant

/-! Contraction of the linear Taylor term against the flat inverse.
The pinned positive increments cancel, and the angular sum gives
the exact winding phase. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)

theorem trace_mul_crossoverRankOneRegularCoefficientMatrix (a : ℂ)
    (hG : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det) (f : J → Fin 9 → ℂ) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) a
    (G⁻¹*crossoverRankOneRegularCoefficientMatrix l f).trace =
      ∑ c : Fin 9, let t := crossoverRankOneRegularTermTemplate l c
        G⁻¹ (ginibreSiteEdgeLabel t.colSite t.offset) (ginibreSiteEdgeLabel t.rowSite 0)*(∑ i, f i c) := by
  intro G
  change (G⁻¹*(∑ c : Fin 9, ∑ i : J,
    let t := crossoverRankOneRegularTermTemplate l c
    Matrix.single (ginibreSiteEdgeLabel t.rowSite i) (ginibreSiteEdgeLabel t.colSite (i+t.offset)) (f i c))).trace=_
  rw [Matrix.mul_sum,Matrix.trace_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  let t := crossoverRankOneRegularTermTemplate l c
  rw [Matrix.mul_sum,Matrix.trace_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.trace_mul_single,ginibreFlatAugmentedSiteEdge_inv_offset a hG]
  rfl

private theorem crossoverRankOneRegularLinearCoefficients_angle (a : ℂ) (u : ℝ) :
    crossoverRankOneRegularLinearCoefficients a ![0,0,0,u,u] =
      ![0,0,0,(-star a)*(1/3:ℂ)*(-Complex.I*(u:ℂ)),0,
        (2/9:ℂ)*(-Complex.I*(u:ℂ)),0,(1/9:ℂ)*(-Complex.I*(u:ℂ)),0] := by
  let v : Fin 5 → ℝ := ![0,0,0,u,u]
  let d : Fin 9 → ℂ := ![0,0,0,(-star a)*(1/3:ℂ)*(-Complex.I*(u:ℂ)),0,
        (2/9:ℂ)*(-Complex.I*(u:ℂ)),0,(1/9:ℂ)*(-Complex.I*(u:ℂ)),0]
  have hg : HasDerivAt (fun t : ℝ ↦ (a,t • v)) (0,v) 0 := by
    simpa only [one_smul,id_eq] using (hasDerivAt_const (0:ℝ) a).prodMk
      ((hasDerivAt_id (0:ℝ)).smul_const v)
  have hf := (contDiffAt_crossoverRankOneRegularCoefficients (a,0) (by simp)).differentiableAt
    (by norm_num : (3:WithTop ℕ∞)≠0)
  have hLin : HasDerivAt (fun t : ℝ ↦ crossoverRankOneRegularCoefficients (a,t • v))
      (crossoverRankOneRegularLinearCoefficients a v) 0 := by
    have h := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hg (by simp)
    exact h
  have hExp (w : ℂ) : HasDerivAt (fun t : ℂ ↦ Complex.exp (w*t)) w 0 := by
    have h := (hasDerivAt_id (0:ℂ)).const_mul w
    simpa only [Function.comp_def,mul_zero,Complex.exp_zero,one_mul,mul_one,id_eq] using
      (Complex.hasDerivAt_exp (w*0)).comp (0:ℂ) h
  let T (t : ℂ) := (Complex.exp (Complex.I*(u:ℂ)*t)+1+
    Complex.exp (-Complex.I*(u:ℂ)*t))/3
  have hT : HasDerivAt T 0 0 := by
    unfold T
    simpa only [Pi.add_apply,Pi.div_apply,neg_mul,add_neg_cancel,zero_div] using
      (((hExp (Complex.I*(u:ℂ))).add_const 1).add (hExp (-Complex.I*(u:ℂ)))).div_const 3
  have hT₀ : T 0≠0 := by norm_num [T]
  have hRad : HasDerivAt (fun t : ℝ ↦ 1-(Complex.normSq a:ℂ)/T (t:ℂ)) 0 0 := by
    have h := ((hT.inv hT₀).const_mul (Complex.normSq a:ℂ)).const_sub 1
    simpa [div_eq_mul_inv] using h.comp_ofReal
  have hPhase : HasDerivAt (fun t : ℝ ↦ Complex.exp (-Complex.I*(u:ℂ)*(t:ℂ)))
      (-Complex.I*(u:ℂ)) 0 := by
    simpa using (hExp (-Complex.I*(u:ℂ))).comp_ofReal
  have hRead (t : ℝ) :
      crossoverRankOneRegularCoefficients (a,t • v) =
        ![1-(Complex.normSq a:ℂ)/T (t:ℂ),a*(1/3:ℂ),a*(-1/3:ℂ),
          ((-star a)*(1/3:ℂ))*Complex.exp (-Complex.I*(u:ℂ)*(t:ℂ)),
          (-star a)*(-1/3:ℂ),
          (2/9:ℂ)*Complex.exp (-Complex.I*(u:ℂ)*(t:ℂ)),(2/9:ℂ),
          (1/9:ℂ)*Complex.exp (-Complex.I*(u:ℂ)*(t:ℂ)),(1/9:ℂ)] := by
    ext j
    fin_cases j <;> norm_num [crossoverRankOneRegularCoefficients,v,crossoverRankOneRealLocalCoefficients,
      T,crossoverRankOneAngularFactor,Complex.ofReal_mul] <;> ring_nf <;> simp
  have hd : HasDerivAt (fun t : ℝ ↦ crossoverRankOneRegularCoefficients (a,t • v)) d 0 := by
    rw [hasDerivAt_pi]
    intro j
    simp only [hRead]
    fin_cases j
    · exact hRad
    · exact hasDerivAt_const ..
    · exact hasDerivAt_const ..
    · exact hPhase.const_mul _
    · exact hasDerivAt_const ..
    · exact hPhase.const_mul _
    · exact hasDerivAt_const ..
    · exact hPhase.const_mul _
    · exact hasDerivAt_const ..
  exact hLin.unique hd

theorem trace_crossoverRankOneRegularLinearMatrix_of_pinned (a : ℂ)
    (hG : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det) (b y : J → ℝ) (hb : (∑ i, b i)=0) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) a
    (G⁻¹*crossoverRankOneRegularLinearMatrix a b y).trace =
      (1/2:ℂ)*(-Complex.I)*(∑ i, (y i:ℂ)) := by
  intro G
  let u := ∑ i, y i
  let v (i : J) := crossoverRankOneLocalIncrement b y i
  let A : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 9 → ℂ) :=
    (fderiv ℝ crossoverRankOneRegularCoefficients (a,0)).toLinearMap ∘ₗ LinearMap.inr ℝ ℂ (Fin 5 → ℝ)
  have hB (w : J → ℝ) : (∑ i, w ((finRotate (l+1)).symm i))=∑ i, w i :=
    Equiv.sum_comp (finRotate (l+1)).symm w
  have hF : (∑ i, b (finRotate (l+1) i))=∑ i, b i := Equiv.sum_comp (finRotate (l+1)) b
  have hV : (∑ i, v i)=![0,0,0,u,u] := by
    ext j
    rw [Finset.sum_apply]
    fin_cases j
    · exact (hB b).trans hb
    · exact hb
    · exact hF.trans hb
    · exact hB y
    · rfl
  have hC (j : Fin 9) : (∑ i, crossoverRankOneRegularLinearCoefficients a (v i) j)=
      crossoverRankOneRegularLinearCoefficients a ![0,0,0,u,u] j := by
    change (∑ i, A (v i) j)=A ![0,0,0,u,u] j
    rw [← Finset.sum_apply,← map_sum,hV]
  rw [crossoverRankOneRegularLinearMatrix,trace_mul_crossoverRankOneRegularCoefficientMatrix a hG]
  change (∑ c : Fin 9, let t := crossoverRankOneRegularTermTemplate l c
    G⁻¹ (ginibreSiteEdgeLabel t.colSite t.offset) (ginibreSiteEdgeLabel t.rowSite 0)*
      (∑ i, crossoverRankOneRegularLinearCoefficients a (v i) c))=_
  simp only [hC,crossoverRankOneRegularLinearCoefficients_angle]
  rw [← Complex.ofReal_sum]
  change _=(1/2:ℂ)*(-Complex.I)*(u:ℂ)
  have hHalf : ginibreFlatAngularTraceCoefficient l 1 a=(1/2:ℂ) := by
    simpa only [Nat.cast_one] using ginibreFlatAngularTraceCoefficient_eq_half 1 a hG
  rw [← hHalf]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,crossoverRankOneRegularTermTemplate,ginibreRingScalarDeterminantTerms,
    ginibreSiteEdgeLabel,Matrix.cons_val_succ,Matrix.cons_val_zero,Bool.false_eq_true,ite_true,ite_false,
    mul_zero,zero_add,add_zero,ginibreFlatAngularTraceCoefficient,Nat.cast_one,mul_one,G]
  ring

theorem exp_trace_crossoverRankOneRegularLinearMatrix_of_winding (a : ℂ)
    (hG : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det) (b y : J → ℝ) (m : ℤ)
    (hb : (∑ i, b i)=0) (hy : (∑ i, y i)=2*Real.pi*(m:ℝ)) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) a
    Complex.exp (G⁻¹*crossoverRankOneRegularLinearMatrix a b y).trace=(-1:ℂ)^m := by
  intro G
  rw [trace_crossoverRankOneRegularLinearMatrix_of_pinned a hG b y hb]
  have h := crossoverRankOne_linearWindingPhase a hG y m hy
  simpa only [ginibreFlatAngularTraceCoefficient_eq_half 1 a hG,Nat.cast_one] using h

end NHBandPoisson
