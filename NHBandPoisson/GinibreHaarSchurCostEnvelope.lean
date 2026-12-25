module

public import NHBandPoisson.GinibreOutsideChartHaarIntegral

/-! The Haar Schur integral absorbs the fixed positive multiple of
the triangular cost present in the radial replacement error. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal NNReal ComplexOrder

namespace NHBandPoisson

set_option maxHeartbeats 9200000 in
theorem exists_lintegral_ginibreHaarSchurCostEnvelope_le {δ : ℝ} (hδ : 0<δ) (k : ℕ) :
    ∃ (W₀ : ℕ) (C : ℝ),0<W₀ ∧ 0≤C ∧
      ∀ {l n m : ℕ},3≤l+1 → 0<k → W₀≤k+n →
      4*(k:ℝ)/3+1≤((k+n:ℕ):ℝ) →
      ∀ (d : (Fin k⊕Fin m)≃Site (k+n) (l+1))
        (p : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
        (z : Fin k→ℂ),
      let W := k+n
      let q := ginibreSchurGeometricSquaredRadius z
      q≤1-δ →
      let v₀ := (W:ℝ)-(4*(k:ℝ)/3+1)
      let N := W*(l+1)
      let ρ (g : ComplexUnitary (Fin k⊕Fin m)) (v : FlagLowerEntry k→ℂ) :=
        schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) p
          ((6*(W:ℝ≥0))⁻¹) (schurFlagUnitaryColumns g) (schurFlagUpperOfSpectral z v)
      let α (g : ComplexUnitary (Fin k⊕Fin m)) (v : FlagLowerEntry k→ℂ) :=
        schurFlagRingSchurCost d (schurFlagUnitaryColumns g) (schurFlagUpperOfSpectral z v)
      (∫⁻ g : ComplexUnitary (Fin k⊕Fin m),
        (∫⁻ v,ρ g v*ENNReal.ofReal (Real.exp ((4*(k:ℝ)/3)*α g v))) ∂complexUnitaryHaar (Fin k⊕Fin m))≤
        ENNReal.ofReal (((W:ℝ)/Real.pi)^(k*(W*(l+1)))*Real.exp (-v₀*((k:ℝ)*(l+1:ℝ)*q)))*
          (ENNReal.ofReal Real.pi)^(Fintype.card (FlagLowerEntry k))*
          (((complexWishartDensityConstant k n)^(l+1)*(complexWishartDensityConstant k (N-k))⁻¹)*
            ENNReal.ofReal (ginibreFlatPositiveFrameGaussianVolume k (l+1) W*Real.exp (C*(l+1:ℝ)))) := by
  obtain ⟨W₀,C,hW₀,hC,H⟩ := exists_lintegral_ginibreHaarFrameActionCut_le hδ k
  refine ⟨W₀,C,hW₀,hC,?_⟩
  intro l n m hL hk hWide hWidth d p z W q hBulk v₀ N ρ α
  let R := Fin k⊕Fin m
  let Y := complexUnitaryHaar R
  let G (u : ComplexUnitary R) := schurFlagRingFrameAction d (schurFlagUnitaryColumns u)
  let K := ENNReal.ofReal (((W:ℝ)/Real.pi)^(k*(W*(l+1))))
  let P := (ENNReal.ofReal Real.pi)^(Fintype.card (FlagLowerEntry k))
  let M := ENNReal.ofReal (Real.exp (-v₀*((k:ℝ)*(l+1:ℝ)*q)))
  let f (u : ComplexUnitary R) := schurFlagHaarCovarianceReciprocal d u*
    (if 0≤G u then ENNReal.ofReal (Real.exp (v₀*q*G u)) else 0)
  have hW : 0<W := hk.trans_le (Nat.le_add_right k n)
  have hq : 0≤q := ginibreSchurGeometricSquaredRadius_nonneg z
  have hV₀ : 0≤v₀ := sub_nonneg.mpr hWidth
  have hV₁ : v₀≤W := sub_le_self _ (by positivity)
  have hDet : Complex.normSq (∏ i,z i)=q^k := (ginibreSchurGeometricSquaredRadius_pow hk z).symm
  have hFrame := H hL hWide d hq hBulk hV₁ 0
  simp only [mul_zero,zero_mul,zero_add] at hFrame
  have hLocal : ∀ᵐ u ∂Y,
      (∫⁻ v,ρ u v*ENNReal.ofReal (Real.exp ((4*(k:ℝ)/3)*α u v)))≤K*M*P*f u := by
    filter_upwards [ae_schurFlagRingBlockMass_posDef d hW (Nat.le_add_right k n),
      ae_haarFlag_rowPivots_ne_zero (schurFlagSupportedPivotEmbedding _ p)] with u hMass hPivot
    let S := schurFlagUnitaryColumns u
    let B := schurFlagHaarCovarianceReciprocal d u
    have hCov (i : Fin (l+1)) : (schurFlagRingBlockCovariance d S i).PosDef := by
      rw [schurFlagRingBlockCovariance_eq_threePointAverage hL]
      exact frameMassThreePointAverage_posDef _ _ hMass i
    have hG : 0≤G u := schurFlagRingFrameAction_nonneg hL d S hMass
    have hPiv (v : FlagLowerEntry k→ℂ) : ρ u v=K*B*ENNReal.ofReal (Real.exp (-(W:ℝ)*α u v)) := by
      unfold ρ
      rw [schurFlagRowConstraintDensity_eq_ringBlockTrace d p hW _ _ hPivot]
      unfold K B schurFlagHaarCovarianceReciprocal
      rw [div_eq_mul_inv,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),mul_right_comm]
      rw [Nat.mul_comm (l+1) (k+n)]
    have hE (v : FlagLowerEntry k→ℂ) :
        ρ u v*ENNReal.ofReal (Real.exp ((4*(k:ℝ)/3)*α u v))=
          (K*B*ENNReal.ofReal (Real.exp ((W:ℝ)*G u)))*
            ENNReal.ofReal (Real.exp (-(v₀+1)*α u v-(W:ℝ)*G u)) := by
      rw [hPiv,mul_assoc (K*B),mul_assoc (K*B),← ENNReal.ofReal_mul (Real.exp_nonneg _),
        ← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,← Real.exp_add]
      congr 3
      unfold v₀
      ring
    simp_rw [hE]
    have hB : B≠⊤ := ENNReal.ofReal_ne_top
    have hKB : K*B*ENNReal.ofReal (Real.exp ((W:ℝ)*G u))≠⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB) ENNReal.ofReal_ne_top
    rw [lintegral_const_mul' _ _ hKB]
    have hSource := lintegral_schurFlagRing_source_cost_le_frame d p hW S z
      (schurFlagUnitaryColumns_gram u) hPivot hMass hCov hq hV₀ hDet
    simp only [Nat.cast_succ] at hSource
    refine (mul_le_mul' le_rfl hSource).trans_eq ?_
    unfold f
    rw [ite_eq_left hG]
    let r := (W:ℝ)*G u
    let s := -v₀*((k:ℝ)*(l+1:ℝ)*q)-((W:ℝ)-v₀*q)*G u
    have hExp : ENNReal.ofReal (Real.exp r)*ENNReal.ofReal (Real.exp s)=
        M*ENNReal.ofReal (Real.exp (v₀*q*G u)) := by
      unfold M r s
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← ENNReal.ofReal_mul (Real.exp_nonneg _),
        ← Real.exp_add,← Real.exp_add]
      congr 2
      ring
    change (K*B*ENNReal.ofReal (Real.exp r))*(ENNReal.ofReal (Real.exp s)*P) =
      K*M*P*(B*ENNReal.ofReal (Real.exp (v₀*q*G u)))
    calc
      _ = K*B*P*(ENNReal.ofReal (Real.exp r)*ENNReal.ofReal (Real.exp s)) := by ac_rfl
      _ = _ := by rw [hExp]; ac_rfl
  refine (lintegral_mono_ae hLocal).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))]
  refine (mul_le_mul' le_rfl hFrame).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity : 0≤((W:ℝ)/Real.pi)^(k*(W*(l+1))))]

end NHBandPoisson
