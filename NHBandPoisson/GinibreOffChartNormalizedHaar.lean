module

public import NHBandPoisson.GinibreOutsideChartHaarIntegral
public import NHBandPoisson.GinibreOffChartNormalizedEnvelope

/-! The off-chart exclusion for the redistributed Schur integral,
including the Haar frame law and the Schur reference-volume factor. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal NNReal ComplexOrder BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k l n m : ℕ}

/-- Absolute off-chart mass with an optional lower cut on the frame action. -/
def ginibreSchurOutsideSiteHaarMass
    (d : (Fin k⊕Fin m)≃Site (k+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
    (z : Fin k→ℂ)
    (Q : ComplexUnitary (Fin k⊕Fin m)→Matrix (Fin (l+1)×Fin k) (Fin k) ℂ)
    (V : ComplexUnitary (Fin k⊕Fin m)→Matrix (Fin (l+1)×Fin k) (Fin (k*l)) ℂ)
    (q θ t : ℝ) (B₁ : Set (Matrix (Fin k) (Fin k) ℂ)) : ℝ≥0∞ :=
  ENNReal.ofReal (schurFlagReferenceVolumeFactor ((k+n)*(l+1)) k)*
    (∫⁻ u : ComplexUnitary (Fin k⊕Fin m),
      if t≤schurFlagRingFrameAction d (schurFlagUnitaryColumns u) then
        ∫⁻ v : FlagLowerEntry k→ℂ,
          schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) p
            ((6*((k+n:ℕ):ℝ≥0))⁻¹) (schurFlagUnitaryColumns u) (schurFlagUpperOfSpectral z v)*
          ginibreRingRedistributedOutsideSiteIntegral z (schurFlagUpperOfSpectral z v)
            (Q u) (V u) q θ B₁ n
      else 0 ∂complexUnitaryHaar (Fin k⊕Fin m))

/-- Absolute off-chart mass with an optional lower cut on the frame action. -/
def ginibreSchurOutsideHaarMass
    (d : (Fin k⊕Fin m)≃Site (k+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
    (z : Fin k→ℂ)
    (Q : ComplexUnitary (Fin k⊕Fin m)→Matrix (Fin (l+1)×Fin k) (Fin k) ℂ)
    (V : ComplexUnitary (Fin k⊕Fin m)→Matrix (Fin (l+1)×Fin k) (Fin (k*l)) ℂ)
    (q δ θ t : ℝ) : ℝ≥0∞ :=
  ginibreSchurOutsideSiteHaarMass d p z Q V q θ t (ginibreWishartRadialFailure (q+δ))

set_option maxHeartbeats 2600000 in
theorem exists_ginibreSchurOutsideSiteHaarMass_le
    (k : ℕ) {δ₀ c ε θ : ℝ} (hδ₀ : 0<δ₀) (hc : 0<c) (hε : 0<ε) (hε₁ : ε<1) (hθ : 0≤θ) :
    ∃ (W₀ : ℕ) (C : ℝ), 0<W₀ ∧ 0≤C ∧
      ∀ {l n m : ℕ}, 3≤l+1 → 0<k → 0<n → k≤n → W₀≤k+n →
      ∀ (d : (Fin k⊕Fin m)≃Site (k+n) (l+1))
        (p : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
        (B₀ : ComplexUnitary (Fin k⊕Fin m)→Fin (l+1)→Matrix (Fin k) (Fin k) ℂ)
        (Q : ComplexUnitary (Fin k⊕Fin m)→Matrix (Fin (l+1)×Fin k) (Fin k) ℂ)
        (V : ComplexUnitary (Fin k⊕Fin m)→Matrix (Fin (l+1)×Fin k) (Fin (k*l)) ℂ),
      (∀ u, ∀ i,(schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef →
        (B₀ u i).PosDef ∧ B₀ u i*B₀ u i=schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i ∧
          ∀ a b,Q u (i,a) b=B₀ u i a b) →
      (∀ u,(V u)ᴴ*V u=1) →
      ∀ (z : Fin k→ℂ) {e δ qMax : ℝ}, 0≤e → e≤1 → e^2≤1-δ₀ →
      (∀ i,‖z i‖≤e) → 0<δ → e^2≤qMax → c≤ginibreRingRadialAngularRate k δ qMax →
      ∀ B₁ : Set (Matrix (Fin k) (Fin k) ℂ), MeasurableSet B₁ →
      (∀ S : Matrix (Fin k) (Fin k) ℂ,S.IsHermitian →
        S∈ginibreWishartRadialFailure (e^2+δ) → S∈B₁) →
      (ginibreScaledWishartLaw ((k+n:ℕ):ℝ) (k+n) k B₁ ≤
        ENNReal.ofReal (4*(k:ℝ)^2*Real.exp (-ginibreWishartTwoSidedRate ε*((k+n:ℕ):ℝ)))) →
      2*(c*(n:ℝ)*(8*(k:ℝ)^2))≤ginibreWishartTwoSidedRate ε*((k+n:ℕ):ℝ)/2 →
      4*(2*ginibreRingSpecialDimension k l)≤k+n → 4*(k:ℝ)/3+1≤((k+n:ℕ):ℝ) →
      ∀ t : ℝ,
        let W := ((k+n:ℕ):ℝ)
        let L := ((l+1:ℕ):ℝ)
        let u := min (ginibreWishartTwoSidedRate ε/4) (c*θ/2)
        ginibreSchurOutsideSiteHaarMass d p z Q V (e^2) θ t B₁≤
          ENNReal.ofReal ((W*L)^(k*k)*Real.exp (-(u+(δ₀/2)*t)*W+
            C*L+(k:ℝ)*(W*L)*(e^2-ginibreSchurGeometricSquaredRadius z))) := by
  obtain ⟨W₀,C₂,hW₀,_,hHaar⟩ := exists_lintegral_ginibreRingRedistributedOutsideSiteHaar_le k hδ₀
  obtain ⟨C₁,_,hAngular⟩ := exists_ginibreOutsideChartAngularRadialEnvelope_le k hc hε hε₁ hθ
  obtain ⟨C,hC,hNorm⟩ := exists_ginibreOffChart_normalized_envelope_le k C₁ C₂
  refine ⟨W₀,C,hW₀,hC,?_⟩
  intro l n m hL hk hn hKn hWidth₀ d p B₀ Q V hB hV z e δ qMax he he₁ hBulk hz hδ hqMax
    hc' B₁ hMeas hInclude hRadialMass hPenalty hWidth hWidthSource t
  dsimp only
  have hRaw := hHaar hL hk hn hWidth₀ d p B₀ Q V hB hV z (θ:=θ) he he₁ hBulk hz
    hδ hqMax hc hc' hε hε₁ B₁ hMeas hInclude hRadialMass hPenalty hWidth hWidthSource t
  have hStep := hAngular l n hn hKn
  dsimp only at hRaw hStep
  have hE : e^2≤(1:ℝ) := by
    simpa only [one_pow] using pow_le_pow_left₀ he he₁ 2
  have hq : ginibreSchurGeometricSquaredRadius z≤1 :=
    ((ginibreSchurGeometricSquaredRadius_bounds hk z
      (show (0:ℝ)≤0 by norm_num) (sq_nonneg e) (fun i ↦ ⟨sq_nonneg ‖z i‖,
        pow_le_pow_left₀ (norm_nonneg _) (hz i) _⟩)).2).trans hE
  have hScale := hNorm l n (Nat.add_pos_right k hn) hq (sq_nonneg e) hE
    (min (ginibreWishartTwoSidedRate ε/4) (c*θ/2)) t δ₀
  dsimp only at hScale
  unfold ginibreSchurOutsideSiteHaarMass
  refine (mul_le_mul' le_rfl hRaw).trans ?_
  refine le_trans ?_ hScale
  simp only [Nat.mul_comm (l+1) (k+n),Nat.cast_succ] at hScale ⊢
  let Z := ENNReal.ofReal (schurFlagReferenceVolumeFactor ((k+n)*(l+1)) k)
  let X := ENNReal.ofReal (((((k+n:ℕ):ℝ)/Real.pi)^(k*((k+n)*(l+1))))*
    (ginibreRingSpecialEnvelopeBase k^(ginibreRingSpecialDimension k l)*
      (1+e^2)^(2*ginibreRingSpecialDimension k l))*
    Real.exp (-(((k+n:ℕ):ℝ)-(4*(k:ℝ)/3+1))*((k:ℝ)*(l+1:ℝ)*ginibreSchurGeometricSquaredRadius z)))*
      (ENNReal.ofReal Real.pi)^(Fintype.card (FlagLowerEntry k))*
      (ginibreAlignedWishartMass ((k+n:ℕ):ℝ) (e^2) k n)^(l+1)
  let Y := (((complexWishartDensityConstant k n)^(l+1)*
      (complexWishartDensityConstant k ((k+n)*(l+1)-k))⁻¹)*
      ENNReal.ofReal (ginibreFlatPositiveFrameGaussianVolume k (l+1) (k+n)*
        Real.exp (-(δ₀/2)*t*((k+n:ℕ):ℝ)+C₂*(l+1:ℝ))))
  have hStep' : ginibreOutsideChartAngularRadialEnvelope k (l+1) (k+n)
      (2*ginibreRingSpecialDimension k l) (c*(n:ℝ)) ε θ≤
      ENNReal.ofReal ((((k+n:ℕ):ℝ)^(-((k:ℝ)^2/2)))^l*
        Real.exp (-min (ginibreWishartTwoSidedRate ε/4) (c*θ/2)*((k+n:ℕ):ℝ)+C₁*(l+1:ℝ))) := by
    simpa only [Nat.cast_mul,pow_two] using hStep
  refine (mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' (le_refl X) hStep') (le_refl Y))).trans_eq ?_
  change Z*(X*_*Y)=_
  unfold X Y Z
  ac_rfl

theorem exists_ginibreSchurOutsideHaarMass_le
    (k : ℕ) {δ₀ c ε θ : ℝ} (hδ₀ : 0<δ₀) (hc : 0<c) (hε : 0<ε) (hε₁ : ε<1) (hθ : 0≤θ) :
    ∃ (W₀ : ℕ) (C : ℝ), 0<W₀ ∧ 0≤C ∧
      ∀ {l n m : ℕ}, 3≤l+1 → 0<k → 0<n → k≤n → W₀≤k+n →
      ∀ (d : (Fin k⊕Fin m)≃Site (k+n) (l+1))
        (p : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
        (B₀ : ComplexUnitary (Fin k⊕Fin m)→Fin (l+1)→Matrix (Fin k) (Fin k) ℂ)
        (Q : ComplexUnitary (Fin k⊕Fin m)→Matrix (Fin (l+1)×Fin k) (Fin k) ℂ)
        (V : ComplexUnitary (Fin k⊕Fin m)→Matrix (Fin (l+1)×Fin k) (Fin (k*l)) ℂ),
      (∀ u, ∀ i,(schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef →
        (B₀ u i).PosDef ∧ B₀ u i*B₀ u i=schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i ∧
          ∀ a b,Q u (i,a) b=B₀ u i a b) →
      (∀ u,(V u)ᴴ*V u=1) →
      ∀ (z : Fin k→ℂ) {e δ qMax : ℝ}, 0≤e → e≤1 → e^2≤1-δ₀ →
      (∀ i,‖z i‖≤e) → 0<δ → e^2≤qMax → c≤ginibreRingRadialAngularRate k δ qMax →
      (k:ℝ)*(4*ε)≤1-(e^2+δ) →
      2*(c*(n:ℝ)*(8*(k:ℝ)^2))≤ginibreWishartTwoSidedRate ε*((k+n:ℕ):ℝ)/2 →
      4*(2*ginibreRingSpecialDimension k l)≤k+n → 4*(k:ℝ)/3+1≤((k+n:ℕ):ℝ) →
      ∀ t : ℝ,
        let W := ((k+n:ℕ):ℝ)
        let L := ((l+1:ℕ):ℝ)
        let u := min (ginibreWishartTwoSidedRate ε/4) (c*θ/2)
        ginibreSchurOutsideHaarMass d p z Q V (e^2) δ θ t≤
          ENNReal.ofReal ((W*L)^(k*k)*Real.exp (-(u+(δ₀/2)*t)*W+
            C*L+(k:ℝ)*(W*L)*(e^2-ginibreSchurGeometricSquaredRadius z))) := by
  obtain ⟨W₀,C,hW₀,hC,H⟩ := exists_ginibreSchurOutsideSiteHaarMass_le k hδ₀ hc hε hε₁ hθ
  refine ⟨W₀,C,hW₀,hC,?_⟩
  intro l n m hL hk hn hKn hW d p B₀ Q V hB hV z e δ qMax he he₁ hBulk hz hδ hqMax hc'
    hCone hPenalty hWidth hWidthSource t
  exact H hL hk hn hKn hW d p B₀ Q V hB hV z he he₁ hBulk hz hδ hqMax hc'
    (ginibreWishartRadialFailure (e^2+δ)) (measurableSet_ginibreWishartRadialFailure _)
    (fun _ _ hx ↦ hx)
    (measure_ginibreWishartRadialFailure_le (k+n) (Nat.add_pos_left hk n) hε hε₁ hCone)
    hPenalty hWidth hWidthSource t

end NHBandPoisson
