module

public import NHBandPoisson.GinibreOutsideChartSourceCombination
public import NHBandPoisson.GinibreHaarFrameActionTail
public import NHBandPoisson.SchurFlagRingBlockNormalization

/-! The absolute off-chart Schur integral is bounded in the Gaussian
frame units, with the original Wishart and source constants. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal NNReal ComplexOrder BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin k
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "I" => J×F
local notation "P" => Fin (k*l)
local notation "Haar" => ComplexUnitary F

def ginibreRingRedistributedOutsideSiteIntegral (z : F→ℂ) (B : M)
    (Q : Matrix I F ℂ) (V : Matrix I P ℂ)
    (q θ : ℝ) (B₁ : Set M) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ Y : J→Haar,∫⁻ X : J→M,
    {X | (∃ i,ginibreShiftedRadialField q X i∈B₁) ∨
      Y∈ginibreAngularFieldFailure θ}.indicator
      (fun X ↦ ENNReal.ofReal ‖ginibreRingRedistributedIntegrand z B Q V X Y n‖) X
        ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (k+n:ℝ) k k)
    ∂Measure.pi (fun _ : J ↦ complexUnitaryHaar F)

def ginibreRingRedistributedOutsideIntegral (z : F→ℂ) (B : M)
    (Q : Matrix I F ℂ) (V : Matrix I P ℂ)
    (q δ θ : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ginibreRingRedistributedOutsideSiteIntegral z B Q V q θ (ginibreWishartRadialFailure (q+δ)) n

set_option maxHeartbeats 4200000 in
theorem exists_lintegral_ginibreRingRedistributedOutsideSiteHaar_le
    (k : ℕ) {δ₀ : ℝ} (hδ₀ : 0<δ₀) :
    ∃ (W₀ : ℕ) (C : ℝ), 0<W₀ ∧ 0≤C ∧
      ∀ {l n m : ℕ}, 3≤l+1 → 0<k → 0<n → W₀≤k+n →
      ∀ (d : (Fin k⊕Fin m)≃Site (k+n) (l+1))
        (p : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d)),
      ∀ (B₀ : (ComplexUnitary (Fin k⊕Fin m))→(Fin (l+1))→Matrix (Fin k) (Fin k) ℂ)
        (Q : (ComplexUnitary (Fin k⊕Fin m))→Matrix ((Fin (l+1))×Fin k) (Fin k) ℂ) (V : (ComplexUnitary (Fin k⊕Fin m))→Matrix ((Fin (l+1))×Fin k) (Fin (k*l)) ℂ),
      (∀ u, ∀ i,(schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef →
        (B₀ u i).PosDef ∧ B₀ u i*B₀ u i=schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i ∧
          ∀ a b,Q u (i,a) b=B₀ u i a b) →
      (∀ u,(V u)ᴴ*V u=1) →
      ∀ (z : Fin k→ℂ) {e δ qMax c ε θ : ℝ}, 0≤e → e≤1 → e^2≤1-δ₀ →
      (∀ i,‖z i‖≤e) → 0<δ → e^2≤qMax → 0<c → c≤ginibreRingRadialAngularRate k δ qMax →
      0<ε → ε<1 → ∀ B₁ : Set (Matrix (Fin k) (Fin k) ℂ), MeasurableSet B₁ →
      (∀ S : Matrix (Fin k) (Fin k) ℂ,S.IsHermitian →
        S∈ginibreWishartRadialFailure (e^2+δ) → S∈B₁) →
      (ginibreScaledWishartLaw ((k+n:ℕ):ℝ) (k+n) k B₁ ≤
        ENNReal.ofReal (4*(k:ℝ)^2*Real.exp (-ginibreWishartTwoSidedRate ε*((k+n:ℕ):ℝ)))) →
      2*(c*(n:ℝ)*(8*(k:ℝ)^2))≤ginibreWishartTwoSidedRate ε*((k+n:ℕ):ℝ)/2 →
      4*(2*ginibreRingSpecialDimension k l)≤k+n → 4*(k:ℝ)/3+1≤((k+n:ℕ):ℝ) →
      ∀ t : ℝ,
      let W := k+n
      let N := W*(l+1)
      let q := ginibreSchurGeometricSquaredRadius z
      let v₀ := (W:ℝ)-(4*(k:ℝ)/3+1)
      let B := ginibreRingSpecialEnvelopeBase k^(ginibreRingSpecialDimension k l)*
        (1+e^2)^(2*ginibreRingSpecialDimension k l)
      let H := ginibreOutsideChartAngularRadialEnvelope k (l+1) W
        (2*ginibreRingSpecialDimension k l) (c*(n:ℝ)) ε θ
      let G (u : (ComplexUnitary (Fin k⊕Fin m))) := schurFlagRingFrameAction d (schurFlagUnitaryColumns u)
      let S (_ : ComplexUnitary (Fin k⊕Fin m)) (v : FlagLowerEntry k→ℂ) := schurFlagUpperOfSpectral z v
      (∫⁻ u : (ComplexUnitary (Fin k⊕Fin m)), if t≤G u then
        ∫⁻ v : FlagLowerEntry k→ℂ,
          schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) p
            ((6*(W:ℝ≥0))⁻¹) (schurFlagUnitaryColumns u) (S u v)*
          ginibreRingRedistributedOutsideSiteIntegral z (S u v) (Q u) (V u) (e^2) θ B₁ n
        else 0 ∂complexUnitaryHaar (Fin k⊕Fin m))≤
        ENNReal.ofReal (((W:ℝ)/Real.pi)^(k*((l+1)*W))*B*Real.exp (-v₀*((k:ℝ)*(l+1:ℝ)*q)))*
        (ENNReal.ofReal Real.pi)^(Fintype.card (FlagLowerEntry k))*
        (ginibreAlignedWishartMass (W:ℝ) (e^2) k n)^(l+1)*H*
        (((complexWishartDensityConstant k n)^(l+1)*(complexWishartDensityConstant k (N-k))⁻¹)*
          ENNReal.ofReal (ginibreFlatPositiveFrameGaussianVolume k (l+1) W*
            Real.exp (-(δ₀/2)*t*(W:ℝ)+C*(l+1:ℝ)))) := by
  obtain ⟨W₀,C,hW₀,hC,H₀⟩ := exists_lintegral_ginibreHaarFrameActionCut_le hδ₀ k
  refine ⟨W₀,C,hW₀,hC,?_⟩
  intro l n m hL hk hn hW₀' d p B₀ Q V hB hV z e δ qMax c ε θ he he₁ hBulk hz hδ
    heq hc hc' hε hε₁ B₁ hMeas hInclude hRadialMass hPenalty hWidth hWidthSource t W N q v₀ B H G S
  let R := (ginibreAlignedWishartMass (W:ℝ) (e^2) k n)^(l+1)
  let P₀ := (ENNReal.ofReal Real.pi)^(Fintype.card (FlagLowerEntry k))
  let K := ENNReal.ofReal (((W:ℝ)/Real.pi)^(k*((l+1)*W)))
  let E := ENNReal.ofReal (B*Real.exp (-v₀*((k:ℝ)*(l+1:ℝ)*q)))*P₀*R*H
  let g (u : (ComplexUnitary (Fin k⊕Fin m))) := schurFlagHaarCovarianceReciprocal d u*
    (if t≤G u then ENNReal.ofReal (Real.exp (v₀*q*G u)) else 0)
  have hW : 0<W := Nat.add_pos_right k hn
  have hK : K≠⊤ := ENNReal.ofReal_ne_top
  have hE : E≠⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
    (ENNReal.pow_ne_top (ginibreAlignedWishartMass_ne_top _ _ _ _)))
    (ginibreOutsideChartAngularRadialEnvelope_ne_top _ _ _ _ _ _ _)
  have hq₀ : 0≤q := ginibreSchurGeometricSquaredRadius_nonneg z
  have hq₁ : q≤1-δ₀ := ((ginibreSchurGeometricSquaredRadius_bounds hk z
    (show (0:ℝ)≤0 by norm_num) (sq_nonneg e) (fun i ↦ ⟨sq_nonneg ‖z i‖,
      pow_le_pow_left₀ (norm_nonneg _) (hz i) _⟩)).2).trans hBulk
  have hv : v₀≤(W:ℝ) := sub_le_self _ (by positivity)
  have hg := H₀ hL hW₀' d hq₀ hq₁ hv t
  let J₀ (u : (ComplexUnitary (Fin k⊕Fin m))) := if t≤G u then ∫⁻ v : (FlagLowerEntry k→ℂ),
      schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) p
        ((6*(W:ℝ≥0))⁻¹) (schurFlagUnitaryColumns u) (S u v)*
      ginibreRingRedistributedOutsideSiteIntegral z (S u v) (Q u) (V u) (e^2) θ B₁ n
    else 0
  have hLocal : ∀ᵐ u ∂complexUnitaryHaar (Fin k⊕Fin m),J₀ u≤(K*E)*g u := by
    filter_upwards [ae_schurFlagRingBlockMass_posDef d hW (Nat.le_add_right k n),
      ae_haarFlag_rowPivots_ne_zero (schurFlagSupportedPivotEmbedding _ p)] with u hu hPivot
    let C₀ := schurFlagHaarCovarianceReciprocal d u
    let α (v : (FlagLowerEntry k→ℂ)) := schurFlagRingSchurCost d (schurFlagUnitaryColumns u) (S u v)
    have hC₀ : C₀≠⊤ := ENNReal.ofReal_ne_top
    have hCov (i : (Fin (l+1))) : (schurFlagRingBlockCovariance d (schurFlagUnitaryColumns u) i).PosDef := by
      rw [schurFlagRingBlockCovariance_eq_threePointAverage hL]
      exact frameMassThreePointAverage_posDef _ _ hu i
    have hSrc := lintegral_ginibreRingRedistributed_outsideSite_source_le hL hk hn d p u
      (Q u) (V u) (B₀ u) (hV u) (fun i ↦ hB u i (hu i)) hPivot hCov z
      (δAngle := θ) he he₁ hz hδ heq hc hc' hε hε₁ B₁ hMeas hInclude hRadialMass hPenalty hWidth hWidthSource
    let D (v : (FlagLowerEntry k→ℂ)) := ginibreRingRedistributedOutsideSiteIntegral z (S u v) (Q u) (V u) (e^2) θ B₁ n
    have hSrc' : (∫⁻ v,ENNReal.ofReal (Real.exp (-(W:ℝ)*α v-(W:ℝ)*G u))*D v)≤
        ENNReal.ofReal (B*Real.exp (-v₀*((k:ℝ)*(l+1:ℝ)*q)-((W:ℝ)-v₀*q)*G u))*P₀*R*H := by
      simpa only [W,Nat.cast_add,ginibreRingRedistributedOutsideSiteIntegral,D,S,α,G,
        B,P₀,R,H,q,v₀] using hSrc
    have hD : (∫⁻ v,ENNReal.ofReal (Real.exp (-(W:ℝ)*α v))*D v)≤
        ENNReal.ofReal (Real.exp ((W:ℝ)*G u))*
          (ENNReal.ofReal (B*Real.exp (-v₀*((k:ℝ)*(l+1:ℝ)*q)-((W:ℝ)-v₀*q)*G u))*P₀*R*H) := by
      refine le_trans ?_ (mul_le_mul' le_rfl hSrc')
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun v ↦ ?_
      dsimp only
      rw [← mul_assoc,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
      have h : (W:ℝ)*G u+(-(W:ℝ)*α v-(W:ℝ)*G u)=-(W:ℝ)*α v := by ring
      rw [h]
    have hRow (v : (FlagLowerEntry k→ℂ)) :
        schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) p
          ((6*(W:ℝ≥0))⁻¹) (schurFlagUnitaryColumns u) (S u v) =
            (K*C₀)*ENNReal.ofReal (Real.exp (-(W:ℝ)*α v)) := by
      rw [schurFlagRowConstraintDensity_eq_ringBlockTrace d p hW _ _ hPivot]
      unfold K C₀ schurFlagHaarCovarianceReciprocal
      rw [div_eq_mul_inv,ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity),mul_right_comm]
    by_cases hu₀ : t≤G u
    · unfold J₀ g
      rw [ite_eq_left hu₀,ite_eq_left hu₀]
      simp_rw [hRow,mul_assoc (K*C₀)]
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hK hC₀)]
      refine (mul_le_mul' le_rfl hD).trans_eq ?_
      have hE' : ENNReal.ofReal (Real.exp ((W:ℝ)*G u))*
          (ENNReal.ofReal (B*Real.exp (-v₀*((k:ℝ)*(l+1:ℝ)*q)-((W:ℝ)-v₀*q)*G u))*P₀*R*H)=
          E*ENNReal.ofReal (Real.exp (v₀*q*G u)) := by
        have hB' : 0≤B := by unfold B ginibreRingSpecialEnvelopeBase; positivity
        unfold E
        simp only [ENNReal.ofReal_mul hB']
        have hEx : ENNReal.ofReal (Real.exp ((W:ℝ)*G u))*
            ENNReal.ofReal (Real.exp (-v₀*((k:ℝ)*(l+1:ℝ)*q)-((W:ℝ)-v₀*q)*G u)) =
              ENNReal.ofReal (Real.exp (-v₀*((k:ℝ)*(l+1:ℝ)*q)))*
                ENNReal.ofReal (Real.exp (v₀*q*G u)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← ENNReal.ofReal_mul (Real.exp_nonneg _),
            ← Real.exp_add,← Real.exp_add]
          congr 2
          ring
        calc
          _ = ENNReal.ofReal B*(P₀*R*H)*
              (ENNReal.ofReal (Real.exp ((W:ℝ)*G u))*
                ENNReal.ofReal (Real.exp (-v₀*((k:ℝ)*(l+1:ℝ)*q)-((W:ℝ)-v₀*q)*G u))) := by ac_rfl
          _ = _ := by rw [hEx]; ac_rfl
      rw [hE']
      change (K*C₀)*(E*_)=(K*E)*(C₀*_)
      ac_rfl
    · unfold J₀ g
      rw [ite_eq_right hu₀,ite_eq_right hu₀,mul_zero,mul_zero]
  change (∫⁻ u : (ComplexUnitary (Fin k⊕Fin m)),J₀ u ∂complexUnitaryHaar (Fin k⊕Fin m))≤_
  refine (lintegral_mono_ae hLocal).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hK hE)]
  refine (mul_le_mul' le_rfl hg).trans_eq ?_
  unfold K E P₀ R
  rw [mul_assoc (((W:ℝ)/Real.pi)^(k*((l+1)*W))) B,
    ENNReal.ofReal_mul (by positivity : 0≤((W:ℝ)/Real.pi)^(k*((l+1)*W)))]
  have hB' : 0≤B := by unfold B ginibreRingSpecialEnvelopeBase; positivity
  simp only [ENNReal.ofReal_mul hB']
  ac_rfl

theorem exists_lintegral_ginibreRingRedistributedOutsideHaar_le
    (k : ℕ) {δ₀ : ℝ} (hδ₀ : 0<δ₀) :
    ∃ (W₀ : ℕ) (C : ℝ), 0<W₀ ∧ 0≤C ∧
      ∀ {l n m : ℕ}, 3≤l+1 → 0<k → 0<n → W₀≤k+n →
      ∀ (d : (Fin k⊕Fin m)≃Site (k+n) (l+1))
        (p : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d)),
      ∀ (B₀ : (ComplexUnitary (Fin k⊕Fin m))→(Fin (l+1))→Matrix (Fin k) (Fin k) ℂ)
        (Q : (ComplexUnitary (Fin k⊕Fin m))→Matrix ((Fin (l+1))×Fin k) (Fin k) ℂ) (V : (ComplexUnitary (Fin k⊕Fin m))→Matrix ((Fin (l+1))×Fin k) (Fin (k*l)) ℂ),
      (∀ u, ∀ i,(schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef →
        (B₀ u i).PosDef ∧ B₀ u i*B₀ u i=schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i ∧
          ∀ a b,Q u (i,a) b=B₀ u i a b) →
      (∀ u,(V u)ᴴ*V u=1) →
      ∀ (z : Fin k→ℂ) {e δ qMax c ε θ : ℝ}, 0≤e → e≤1 → e^2≤1-δ₀ →
      (∀ i,‖z i‖≤e) → 0<δ → e^2≤qMax → 0<c → c≤ginibreRingRadialAngularRate k δ qMax →
      0<ε → ε<1 → (k:ℝ)*(4*ε)≤1-(e^2+δ) →
      2*(c*(n:ℝ)*(8*(k:ℝ)^2))≤ginibreWishartTwoSidedRate ε*((k+n:ℕ):ℝ)/2 →
      4*(2*ginibreRingSpecialDimension k l)≤k+n → 4*(k:ℝ)/3+1≤((k+n:ℕ):ℝ) →
      ∀ t : ℝ,
      let W := k+n
      let N := W*(l+1)
      let q := ginibreSchurGeometricSquaredRadius z
      let v₀ := (W:ℝ)-(4*(k:ℝ)/3+1)
      let B := ginibreRingSpecialEnvelopeBase k^(ginibreRingSpecialDimension k l)*
        (1+e^2)^(2*ginibreRingSpecialDimension k l)
      let H := ginibreOutsideChartAngularRadialEnvelope k (l+1) W
        (2*ginibreRingSpecialDimension k l) (c*(n:ℝ)) ε θ
      let G (u : (ComplexUnitary (Fin k⊕Fin m))) := schurFlagRingFrameAction d (schurFlagUnitaryColumns u)
      let S (_ : ComplexUnitary (Fin k⊕Fin m)) (v : FlagLowerEntry k→ℂ) := schurFlagUpperOfSpectral z v
      (∫⁻ u : (ComplexUnitary (Fin k⊕Fin m)), if t≤G u then
        ∫⁻ v : FlagLowerEntry k→ℂ,
          schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) p
            ((6*(W:ℝ≥0))⁻¹) (schurFlagUnitaryColumns u) (S u v)*
          ginibreRingRedistributedOutsideIntegral z (S u v) (Q u) (V u) (e^2) δ θ n
        else 0 ∂complexUnitaryHaar (Fin k⊕Fin m))≤
        ENNReal.ofReal (((W:ℝ)/Real.pi)^(k*((l+1)*W))*B*Real.exp (-v₀*((k:ℝ)*(l+1:ℝ)*q)))*
        (ENNReal.ofReal Real.pi)^(Fintype.card (FlagLowerEntry k))*
        (ginibreAlignedWishartMass (W:ℝ) (e^2) k n)^(l+1)*H*
        (((complexWishartDensityConstant k n)^(l+1)*(complexWishartDensityConstant k (N-k))⁻¹)*
          ENNReal.ofReal (ginibreFlatPositiveFrameGaussianVolume k (l+1) W*
            Real.exp (-(δ₀/2)*t*(W:ℝ)+C*(l+1:ℝ)))) := by
  obtain ⟨W₀,C,hW₀,hC,H⟩ := exists_lintegral_ginibreRingRedistributedOutsideSiteHaar_le k hδ₀
  refine ⟨W₀,C,hW₀,hC,?_⟩
  intro l n m hL hk hn hW d p B₀ Q V hB hV z e δ qMax c ε θ he he₁ hBulk hz hδ
    heq hc hc' hε hε₁ hCone hPenalty hWidth hWidthSource t
  exact H hL hk hn hW d p B₀ Q V hB hV z (θ:=θ) he he₁ hBulk hz hδ
    heq hc hc' hε hε₁ (ginibreWishartRadialFailure (e^2+δ))
    (measurableSet_ginibreWishartRadialFailure _) (fun _ _ hx ↦ hx)
    (measure_ginibreWishartRadialFailure_le (k+n) (Nat.add_pos_left hk n) hε hε₁ hCone)
    hPenalty hWidth hWidthSource t

end NHBandPoisson
