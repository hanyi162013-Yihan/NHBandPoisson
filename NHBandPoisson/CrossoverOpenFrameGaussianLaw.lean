module

public import NHBandPoisson.CrossoverOpenFrameGaussianColumns
public import NHBandPoisson.CrossoverOpenFrameRankComponents
public import NHBandPoisson.CrossoverOpenFrameGaussianRankStep

/-! The tensor-covariance Gaussian splits into independent leading,
diagonal and shear coordinates at each step of the rank recursion. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Kronecker

namespace NHBandPoisson

variable {L k : ℕ}
local notation "Sites" => Fin L
local notation "K[" k "]" => GinibreHermitianComponent k
local notation "H[" k "]" => (Sites → HermitianMatrixCoordinates k)
local notation "P[" U "]" => (U → EuclideanSpace ℝ Sites)
local notation "E[" U "]" => EuclideanSpace ℝ (Sites × U)
local notation "Z" => Fin k × Fin 2

def crossoverOpenFrameGaussianField (x : E[K[k]]) : H[k] :=
  fun i => ginibreHermitianTangentOfComponents (fun p => x (i,p))

theorem measurable_crossoverOpenFrameGaussianField :
    Measurable (crossoverOpenFrameGaussianField (L:=L) (k:=k)) := by
  have h : Measurable (crossoverGaussianSiteColumns (J:=Sites) (U:=K[k])) := by
    apply measurable_pi_iff.mpr
    intro p
    exact (euclideanCoordinateReadout (fun i : Sites => (i,p))).continuous.measurable
  exact measurable_crossoverOpenFrameTangentOfComponents.comp h

theorem crossoverOpenFrameTangentOfComponents_rank_assemble
    (x : P[K[k+1]]) (l : P[K[k]]) (a : P[Fin 1]) (z : P[Z])
    (hl : ∀ p, l p = x (crossoverOpenFrameLeadingComponent p))
    (ha : a 0 = x (.inl (Fin.last k)))
    (hz : ∀ p, z p = x (crossoverOpenFrameShearComponent p)) :
    ginibreFrameRankAssemble
      (fun i => ginibreHermitianTangentOfComponents (fun p => l p i))
      (crossoverOpenFrameGaussianDiagonal (crossoverGaussianSiteFromColumns (1/2) a))
      (crossoverOpenFrameGaussianShear (crossoverGaussianSiteFromColumns (1/Real.sqrt 2) z)) =
      (fun i => ginibreHermitianTangentOfComponents (fun p => x p i)) := by
  funext i
  apply (hermitianLastCoordinateSplitEquiv k).injective
  change (hermitianLastCoordinateSplitEquiv k)
    ((hermitianLastCoordinateSplitEquiv k).symm _) = _
  rw [MeasurableEquiv.apply_symm_apply,hermitianLastCoordinateSplitEquiv_tangentOfComponents]
  apply Prod.ext
  · change 2*((1/2)*a 0 i)=x (.inl (Fin.last k)) i
    rw [ha]
    ring
  apply Prod.ext
  · funext j
    apply Complex.ext
    · change (1/Real.sqrt 2)*z (j,0) i =
        x (crossoverOpenFrameShearComponent (j,0)) i/Real.sqrt 2
      rw [hz]
      simp only [div_eq_inv_mul,mul_one]
    · change (1/Real.sqrt 2)*z (j,1) i =
        x (crossoverOpenFrameShearComponent (j,1)) i/Real.sqrt 2
      rw [hz]
      simp only [div_eq_inv_mul,mul_one]
  · simp_rw [hl]
    rfl

set_option maxHeartbeats 2700000 in
theorem lintegral_crossoverOpenFrameGaussian_succ {S : Matrix Sites Sites ℝ}
    (hS : S.PosSemidef) {f : H[k+1] → ℝ≥0∞} (hf : Measurable f) :
    let μ := multivariateGaussian (0:E[K[k+1]]) (S ⊗ₖ (1:Matrix K[k+1] K[k+1] ℝ))
    let ν := multivariateGaussian (0:E[K[k]]) (S ⊗ₖ (1:Matrix K[k] K[k] ℝ))
    let α := multivariateGaussian (0:E[Fin 1]) ((1/2:ℝ)^2 • (S ⊗ₖ (1:Matrix (Fin 1) (Fin 1) ℝ)))
    let β := multivariateGaussian (0:E[Z]) ((1/Real.sqrt 2)^2 • (S ⊗ₖ (1:Matrix Z Z ℝ)))
    (∫⁻ x, f (crossoverOpenFrameGaussianField x) ∂μ) =
      ∫⁻ y, ∫⁻ a, ∫⁻ z, f (ginibreFrameRankAssemble (crossoverOpenFrameGaussianField y)
        (crossoverOpenFrameGaussianDiagonal a) (crossoverOpenFrameGaussianShear z)) ∂β ∂α ∂ν := by
  intro μ ν α β
  let γ := multivariateGaussian (0 : EuclideanSpace ℝ Sites) S
  let e := crossoverOpenFrameRankComponentEquiv k
  let E := MeasurableEquiv.piCongrLeft (fun _ : K[k] ⊕ (Fin 1 ⊕ Z) => EuclideanSpace ℝ Sites) e.symm
  let P := MeasurableEquiv.sumPiEquivProdPi (fun _ : K[k] ⊕ (Fin 1 ⊕ Z) => EuclideanSpace ℝ Sites)
  let Q := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 1 ⊕ Z => EuclideanSpace ℝ Sites)
  let D := E.trans (P.trans ((MeasurableEquiv.refl P[K[k]]).prodCongr Q))
  let X := P[K[k]] × (P[Fin 1] × P[Z])
  let V := E[K[k]] × (E[Fin 1] × E[Z])
  let M : X → V := fun x => (crossoverGaussianSiteFromColumns 1 x.1,
    (crossoverGaussianSiteFromColumns (1/2) x.2.1,
      crossoverGaussianSiteFromColumns (1/Real.sqrt 2) x.2.2))
  let A : V → H[k+1] := fun u => ginibreFrameRankAssemble (crossoverOpenFrameGaussianField u.1)
    (crossoverOpenFrameGaussianDiagonal u.2.1) (crossoverOpenFrameGaussianShear u.2.2)
  let ρ : Measure X := (Measure.pi fun _ : K[k] => γ).prod
    ((Measure.pi fun _ : Fin 1 => γ).prod (Measure.pi fun _ : Z => γ))
  have hD : MeasurePreserving D (Measure.pi fun _ : K[k+1] => γ) ρ := by
    have hE := measurePreserving_piCongrLeft (fun _ : K[k] ⊕ (Fin 1 ⊕ Z) => γ) e.symm
    have hP := measurePreserving_sumPiEquivProdPi (fun _ : K[k] ⊕ (Fin 1 ⊕ Z) => γ)
    have hQ := measurePreserving_sumPiEquivProdPi (fun _ : Fin 1 ⊕ Z => γ)
    exact ((MeasurePreserving.id _).prod hQ).comp (hP.comp hE)
  have hM : MeasurePreserving M ρ (ν.prod (α.prod β)) := by
    have hY := measurePreserving_crossoverGaussianSiteFromColumns (U:=K[k]) 1 hS
    simp only [one_pow,one_smul] at hY
    exact hY.prod ((measurePreserving_crossoverGaussianSiteFromColumns (U:=Fin 1) (1/2) hS).prod
      (measurePreserving_crossoverGaussianSiteFromColumns (U:=Z) (1/Real.sqrt 2) hS))
  have hA : Measurable A := by
    have hd : Measurable (crossoverOpenFrameGaussianDiagonal (L:=L)) := by
      apply measurable_pi_iff.mpr
      intro i
      exact (PiLp.continuous_apply 2 (fun _ : Sites × Fin 1 => ℝ) (i,0)).measurable.const_mul _
    have hz : Measurable (crossoverOpenFrameGaussianShear (L:=L) (k:=k)) := by
      apply measurable_pi_iff.mpr
      intro i
      apply measurable_pi_iff.mpr
      intro j
      simp only [crossoverOpenFrameGaussianShear,Complex.mk_eq_add_mul_I]
      let m (p : Sites × Z) := Complex.continuous_ofReal.measurable.comp
        (PiLp.continuous_apply 2 (fun _ : Sites × Z => ℝ) p).measurable
      exact (m (i,j,0)).add ((m (i,j,1)).mul_const _)
    have h := (measurePreserving_ginibreFrameRankAssemble (k:=k) (n:=L)).measurable
    exact h.comp ((measurable_crossoverOpenFrameGaussianField.comp measurable_fst).prodMk
      ((hd.comp measurable_snd.fst).prodMk (hz.comp measurable_snd.snd)))
  have hRead (x : P[K[k+1]]) (p : K[k] ⊕ (Fin 1 ⊕ Z)) : E x p = x (e p) := by
    have h := MeasurableEquiv.piCongrLeft_apply_apply e.symm
      (β := fun _ : K[k] ⊕ (Fin 1 ⊕ Z) => EuclideanSpace ℝ Sites) x (e p)
    simpa only [e.symm_apply_apply] using h
  have hAssemble (x : P[K[k+1]]) : A (M (D x)) =
      fun i => ginibreHermitianTangentOfComponents (fun p => x p i) := by
    have hLead (p : K[k]) : (D x).1 p = x (crossoverOpenFrameLeadingComponent p) :=
      hRead x (.inl p)
    have hDiag : (D x).2.1 0 = x (.inl (Fin.last k)) := hRead x (.inr (.inl 0))
    have hShear (p : Z) : (D x).2.2 p = x (crossoverOpenFrameShearComponent p) :=
      hRead x (.inr (.inr p))
    have hField (y : P[K[k]]) :
        crossoverOpenFrameGaussianField (crossoverGaussianSiteFromColumns 1 y) =
          fun i => ginibreHermitianTangentOfComponents (fun p => y p i) := by
      funext i
      unfold crossoverOpenFrameGaussianField
      congr 1
      funext p
      exact one_mul _
    unfold A M
    dsimp only
    rw [hField]
    exact crossoverOpenFrameTangentOfComponents_rank_assemble x _ _ _ hLead hDiag hShear
  let T := crossoverGaussianSiteColumns (J:=Sites) (U:=K[k+1])
  have hT : MeasurePreserving T μ (Measure.pi fun _ : K[k+1] => γ) :=
    measurePreserving_crossoverGaussianSiteColumns hS
  have hPush := hM.comp (hD.comp hT)
  let g := f ∘ A
  have hg : Measurable g := hf.comp hA
  calc
    _ = ∫⁻ u : V, g u ∂(ν.prod (α.prod β)) := by
      rw [← hPush.map_eq,lintegral_map (hf.comp hA) hPush.measurable]
      apply lintegral_congr
      intro x
      exact congrArg f (hAssemble (T x)).symm
    _ = _ := by
      rw [lintegral_prod g hg.aemeasurable]
      apply lintegral_congr
      intro y
      exact lintegral_prod _ (hg.comp (measurable_const.prodMk measurable_id)).aemeasurable

end NHBandPoisson
