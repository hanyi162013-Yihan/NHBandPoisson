module

public import NHBandPoisson.BandPairChartDerivative

/-! The derivative of the two residuals with respect to the pivot
entries is the product of their two-by-two row systems. -/

@[expose] public section

open scoped Matrix BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ} {G : BandPairSupport ℓ}

def bandPairResidualCoordinates (W ℓ : ℕ) :
    (BandVector W ℓ × BandVector W ℓ) ≃ₗ[ℂ] (Site W ℓ → Fin 2 → ℂ) where
  toFun p r := ![p.1 r,p.2 r]
  invFun p := (fun r ↦ p r 0,fun r ↦ p r 1)
  left_inv _ := rfl
  right_inv p := by
    funext r k
    fin_cases k <;> rfl
  map_add' p q := by
    funext r k
    fin_cases k <;> rfl
  map_smul' c p := by
    funext r k
    fin_cases k <;> rfl

def bandPairPivotBlock (q : BandPairPivots G W) (v w : BandVector W ℓ) (r : Site W ℓ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![v r, v (q r).val; w r, w (q r).val]

noncomputable def bandPairPivotAction (q : BandPairPivots G W) (v w : BandVector W ℓ) :
    (BandVector W ℓ × BandVector W ℓ) →ₗ[ℂ] (BandVector W ℓ × BandVector W ℓ) :=
  let T := bandPairResidualCoordinates W ℓ
  let L := LinearMap.pi (fun r : Site W ℓ ↦ (bandPairPivotBlock q v w r).toLin'.comp (LinearMap.proj r))
  T.symm.toLinearMap ∘ₗ L ∘ₗ T.toLinearMap

theorem det_bandPairPivotAction (q : BandPairPivots G W) (v w : BandVector W ℓ) :
    LinearMap.det (bandPairPivotAction q v w)=∏ r, bandPairChartDet q v w r := by
  let T := bandPairResidualCoordinates W ℓ
  let L := LinearMap.pi (fun r : Site W ℓ ↦ (bandPairPivotBlock q v w r).toLin'.comp (LinearMap.proj r))
  change LinearMap.det (T.symm.toLinearMap ∘ₗ L ∘ₗ T.toLinearMap)=_
  rw [show T.toLinearMap=T.symm.symm.toLinearMap by simp,LinearMap.det_conj]
  unfold L
  rw [LinearMap.det_pi]
  apply Finset.prod_congr rfl
  intro r _
  rw [LinearMap.det_toLin',bandPairPivotBlock,Matrix.det_fin_two_of]
  rfl

theorem bandPairPivotAction_apply (q : BandPairPivots G W) (v w : BandVector W ℓ)
    (p : BandVector W ℓ × BandVector W ℓ) :
    bandPairPivotAction q v w p =
      (fun r ↦ v r*p.1 r+v (q r).val*p.2 r,fun r ↦ w r*p.1 r+w (q r).val*p.2 r) := by
  apply Prod.ext <;> funext r
  · change (bandPairPivotBlock q v w r *ᵥ ![p.1 r,p.2 r]) 0=_
    simp [bandPairPivotBlock,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  · change (bandPairPivotBlock q v w r *ᵥ ![p.1 r,p.2 r]) 1=_
    simp [bandPairPivotBlock,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

theorem bandPairPivotAction_eq_matrixMulVec (q : BandPairPivots G W)
    (hq : ∀ r, q r≠bandPairDiagonalLabel G r) (v w : BandVector W ℓ)
    (p : BandVector W ℓ × BandVector W ℓ) :
    let A := assembleBandPairRows G (bandPairJoinRows q (p,0))
    bandPairPivotAction q v w p=(A *ᵥ v,A *ᵥ w) := by
  let A := assembleBandPairRows G (bandPairJoinRows q (p,0))
  have hSupp (r j : Site W ℓ) (h : ¬G.adjacent r.1 j.1) : A r j=0 := by
    simp only [A,assembleBandPairRows,dite_eq_right h]
  have hRow (r : Site W ℓ) : (fun j : BandPairActive G r ↦ A r j.val) =
      (Pi.single (bandPairDiagonalLabel G r) (p.1 r)+Pi.single (q r) (p.2 r) :
        BandPairActive G r → ℂ) := by
    funext j
    by_cases h : j=bandPairDiagonalLabel G r
    · subst j
      simp [A,assembleBandPairRows,(bandPairDiagonalLabel G r).property,bandPairJoinRows,Ne.symm (hq r)]
    by_cases h' : j=q r
    · subst j
      simp [A,assembleBandPairRows,(q r).property,bandPairJoinRows,hq r]
    · simp [A,assembleBandPairRows,bandPairJoinRows,h,h']
  rw [bandPairPivotAction_apply]
  have hformula (x : BandVector W ℓ) :
      (fun r ↦ x r*p.1 r+x (q r).val*p.2 r)=A *ᵥ x := by
    funext r
    rw [mulVec_apply_eq_bandPairRowAction G A x r (hSupp r),hRow,gaussianRowAction_add,
      gaussianRowAction_piSingle,gaussianRowAction_piSingle]
    rfl
  exact Prod.ext (hformula v) (hformula w)

end NHBandPoisson
