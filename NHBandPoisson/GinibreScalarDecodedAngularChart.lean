module

public import NHBandPoisson.GinibreClosedAngularSpectralComparison
public import NHBandPoisson.GinibreWeightedAngularChartMoments
public import NHBandPoisson.GinibreReconstructedAngularEnergy
public import NHBandPoisson.GinibreHeatChartAngularWinding
public import NHBandPoisson.GinibreMicroscopicExponentialError

/-! The closed angular comparison can choose the same decoded path for
its transport identity and for the scalar determinant moment estimates. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped Matrix.Norms.Operator ENNReal BigOperators

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

set_option maxHeartbeats 9000000 in
theorem exists_ginibreScalarDecodedAngularChart_with_source (k : ℕ) (hk : 0<k) (j : ℕ) (hj : 2≤j)
    {δ d₀ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hd₀ : 0<d₀)
    {vMax : ℝ} (hvMax : 0≤vMax) :
    ∃ R ε T D B AHeight AWind CAngular η : ℝ,
      0<R ∧ R≤d₀ ∧ 0<ε ∧ 0<T ∧ 0<D ∧ 0<B ∧ 0<AHeight ∧ 0<AWind ∧ 0<CAngular ∧ 0<η ∧
      ∀ l : ℕ, 1≤l → ∀ q ∈ Icc (0:ℝ) (1-δ), ∀ W : ℝ, 0<W →
      let τ := 3/(2*W*(1-q))
      let t := (l+1:ℝ)*τ
      let h := (l+1:ℝ)/W
      t≤T →
      let p := (finRotate (l+1)).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      let A := ginibreCyclicCoordinateTransfer (k:=k) p β₀ β₁
      let E := @ginibreProductExponential k (Fin (l+1)) _
      let S := ginibreCyclicTransferDomain (k:=k) (J:=Fin (l+1)) R
      let d := (β₁^(l+1)-(-β₀)^(l+1))^(k*k)
      let ν := ginibreSpectralHeatBridge k τ l
      let Ω := Fin (l+1) → G[k]
      ∃ (ξ : Ω → Fin (l+1) → M[k]) (v ψ : Ω → ℝ) (hHerm : ∀ x i, (ξ x i).IsHermitian),
        Measurable ξ ∧ Measurable v ∧ Measurable ψ ∧
        (∀ x i, ginibreMatrixOperatorNorm (ξ x i)≤d₀) ∧
        (∀ x, (∑ i, (ginibreMatrixOperatorNorm (ξ x i))^2)≤D*ginibreTotalStepEnergy x) ∧
        let γ (x : Ω) (i : Fin (l+1)) := ginibreHermitianExponential (ξ x i) (hHerm x i)
        let S₀ : Set Ω := {x | ∀ i, ginibreAngularStepEnergy (x i)<ε}
        let w := ginibreAngularAbsoluteLikelihood (ginibreAngularHeatCutoff ε) v
        Measurable γ ∧
        (∀ᵐ x ∂ν.restrict S₀, ginibreOrderedFinProduct (γ x)=1) ∧
        (∫⁻ x, (w x)^2 ∂ν)≤ENNReal.ofReal B ∧
        eLpNorm (fun x ↦ ginibreHeatPrefixMaximum (γ x)) ((2*j:ℕ):ℝ≥0∞) (ν.restrict S₀)≤
          ENNReal.ofReal (AHeight*Real.sqrt h) ∧
        ν.restrict S₀ {x | (∑ i, (ξ x i).trace.re)≠0}≤ENNReal.ofReal (AWind*h^j) ∧
        let M (x : Ω) := (ginibreAngularHeatCutoff ε x:ℂ)*ginibreComplexAngularMultiplier (v x) (ψ x)
        Integrable M ν ∧
        (∫ x,‖M x-1‖ ∂ν)≤CAngular*(t+Real.sqrt h) ∧
        (∫ x,|(M x).re-1| ∂ν)≤CAngular*(t+h) ∧
        (∫⁻ x,ENNReal.ofReal (Real.exp (4*|v x|)) ∂ν)≤ENNReal.ofReal B ∧
        (3≤l+1 → ∀ (a : ℂ) (u : Fin k→ℂ), ‖a‖≤1 → ‖u‖≤vMax →
          (l+1:ℝ)/W≤η →
          ∀ U₀ : G[k],
          let r (x : Ω) := ginibreCenteredMicroscopicTrace a u W
            (ginibreClosedHeightReadout U₀ (γ x))-ginibreOrbitalTrace (Matrix.diagonal u) U₀
          (∫⁻ x in S₀, ENNReal.ofReal (‖r x‖^2) ∂ν)≤ENNReal.ofReal (B*h) ∧
          (∫⁻ x in S₀, ENNReal.ofReal (Real.exp (4*‖r x‖)) ∂ν)≤ENNReal.ofReal B) ∧
        ∀ mark : Ω → ℂ, ContinuousOn mark (E '' S) →
        ∃ F : Ω → ℂ, Continuous F ∧ F.support⊆E '' S ∧
          (∀ x∈S, F (E x)=(ginibreAngularHeatCutoff ε (E (A x)):ℂ)*
            Complex.exp (ginibreCyclicOrdinaryAngularAction p W q (ginibreCyclicCoordinateMatrix x))*mark (E x)) ∧
          (∫ x : Fin l → G[k], F (ginibreClosedIncrements x) ∂Measure.pi (fun _ : Fin l ↦ H[k])) =
            (ginibreUnitarySpectralHeatPeak k t/(d*(ginibreHeatGaussianPrefactor k τ)^(l+1)):ℝ)*
              (∫ x, M x*mark (E (ginibreCyclicCoordinateEncode (ξ x))) ∂ν) := by
  have hq₀ : 0≤1-δ := sub_nonneg.mpr hδ'
  have hq₁ : 1-δ<1 := by linarith only [hδ]
  obtain ⟨R₁,s₁,hR₁,hs₁,Hheight⟩ := exists_ginibreHeatChart_original_maximum_le k hk hq₀ hq₁
  obtain ⟨R₂,s₂,hR₂,hs₂,Hwind⟩ := exists_ginibreHeatChart_angular_winding_tail k hk hq₀ hq₁
  let Aτ : ℝ := 3/(2*δ)
  have hAτ : 0<Aτ := by unfold Aτ; positivity
  obtain ⟨R₃,s₃,hR₃,hs₃,Hsource⟩ := exists_ginibreMicroscopicSource_heat_comparison_uniform
    k hk hq₀ hq₁ hAτ (show 0<(4:ℝ) by norm_num) (show 0≤(1:ℝ) by norm_num) hvMax
  let Rmax := min d₀ (min R₁ (min R₂ R₃))
  let smax := min (Real.pi/(k:ℝ)) (min s₁ (min s₂ s₃))
  have hRmax : 0<Rmax := lt_min hd₀ (lt_min hR₁ (lt_min hR₂ hR₃))
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have hsmax : 0<smax := lt_min (div_pos Real.pi_pos hk') (lt_min hs₁ (lt_min hs₂ hs₃))
  obtain ⟨R,ε,T₀,C,b,D,ζ,hR,hRmax',hε,hT₀,hC,hb,hb₁,hD,hζ,hζN,hζExp,hζZero,H⟩ :=
    exists_ginibreClosedAngularSpectralTestComparison k hk hq₀ hq₁ (P:=4) (by norm_num) hRmax hsmax
  obtain ⟨T₁,hT₁,Hheight⟩ := Hheight b D hb hb₁ hD
  obtain ⟨T₂,hT₂,Hwind⟩ := Hwind b D hb hb₁ hD
  obtain ⟨C₁,hC₁,Hheight⟩ := Hheight j hj
  obtain ⟨C₂,hC₂,Hwind⟩ := Hwind j hj
  obtain ⟨T₃,η,CS,hT₃,hη,hCS,Hsource⟩ := Hsource b D hb hb₁ hD
  let T := min T₀ (min T₁ (min T₂ T₃))
  let D₀ := ((D/(1-b))*((k:ℝ)*(Real.pi/2)))^2
  have hD₀ : 0<D₀ := by have hb' : 0<1-b := sub_pos.mpr hb₁; unfold D₀; positivity
  let B := 1+C*T₀+CS
  refine ⟨R,ε,T,D₀,B,C₁*Real.sqrt Aτ,C₂*Aτ^j,C,η,hR,hRmax'.trans (min_le_left _ _),hε,
    lt_min hT₀ (lt_min hT₁ (lt_min hT₂ hT₃)),hD₀,by unfold B; positivity,by positivity,
    by positivity,hC,hη,?_⟩
  intro l hl q hq W hW τ t h hTime p β₀ β₁ A E S d ν Ω
  have hqδ : δ≤1-q := by linarith only [hq.2]
  have hqPos : 0<1-q := hδ.trans_le hqδ
  have hτ : 0<τ := by unfold τ; positivity
  have hτW : τ≤Aτ/W := by
    have hden : 2*δ≤2*(1-q) := by linarith only [hqδ]
    have hdiv : (3:ℝ)/(2*(1-q))≤3/(2*δ) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    have he : τ=(3/(2*(1-q)))/W := by
      unfold τ
      rw [div_div]
      congr 1
      ring
    rw [he]
    exact div_le_div_of_nonneg_right hdiv hW.le
  have htA : t≤Aτ*h := by
    have hL : 0≤(l+1:ℝ) := by positivity
    calc
      t ≤ (l+1:ℝ)*(Aτ/W) := mul_le_mul_of_nonneg_left hτW hL
      _ = Aτ*h := by unfold h; ring
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_ginibreSpectralHeatBridge k hτ l
  obtain ⟨ξ,v,ψ,hξ,hNorm,hTrans,hMem,_,hv,hψ,hExp,hIntegrable,hErr,hReal,hTest⟩ :=
    H l hl q hq W hW (hTime.trans (min_le_left _ _))
  let hHerm (x : Ω) (i : Fin (l+1)) := (hNorm x i).1
  have hξD (x : Ω) (i : Fin (l+1)) : ginibreMatrixOperatorNorm (ξ x i)≤d₀ :=
    (hNorm x i).2.trans ((by linarith only [hR] : R/2≤R).trans (hRmax'.trans (min_le_left _ _)))
  have hζ₁ (x : G[k]) : (ζ x).IsHermitian ∧ ‖ζ x‖≤s₁ := ⟨(hζN x).1,
    (hζN x).2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hζ₂ (x : G[k]) : (ζ x).IsHermitian ∧ ‖ζ x‖≤s₂ := ⟨(hζN x).1,
    (hζN x).2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hX₁ (x : Ω) (i : Fin (l+1)) : ‖ξ x i‖≤R₁ := (hNorm x i).2.trans
    ((by linarith only [hR] : R/2≤R).trans (hRmax'.trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hX₂ (x : Ω) (i : Fin (l+1)) : ‖ξ x i‖≤R₂ := (hNorm x i).2.trans
    ((by linarith only [hR] : R/2≤R).trans (hRmax'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hEnergy (x : Ω) := sum_norm_sq_ginibreReconstructedAngular_le hk p hb hb₁ hD.le x ζ (ξ x)
    (fun y ↦ ⟨(hζN y).1,(hζN y).2.trans (min_le_left _ _)⟩) hζExp hζZero (hMem x)
  obtain ⟨hγ,hClosed,hHeight⟩ := Hheight τ hτ l hl (hTime.trans ((min_le_right _ _).trans (min_le_left _ _)))
    q hq ε ζ hζ hζ₁ hζExp hζZero ξ hξ hHerm hX₁ hTrans hMem
  have hWinding := Hwind τ hτ l hl (hTime.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    q hq ε ζ hζ hζ₂ hζExp hζZero ξ hξ hHerm hX₂ hTrans hMem
  have hw := lintegral_ginibreAngularAbsoluteLikelihood_sq_le ν (ginibreAngularHeatCutoff ε) v
    (ginibreAngularHeatCutoff_mem_Icc ε) (by norm_num : (2:ℝ)≤4) hExp.1 hExp.2
  refine ⟨ξ,v,ψ,hHerm,hξ,hv,hψ,hξD,hEnergy,hγ,hClosed,?_,?_,?_,hIntegrable,hErr,hReal,?_,?_,hTest⟩
  · have hBt : 1+C*t≤B := by
      unfold B
      exact (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (hTime.trans (min_le_left _ _)) hC.le)).trans
        (le_add_of_nonneg_right hCS.le)
    exact hw.trans (ENNReal.ofReal_le_ofReal hBt)
  · refine hHeight.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc,← Real.sqrt_mul hAτ.le]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htA) hC₁.le
  · refine hWinding.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold t; positivity) htA _) hC₂.le
  · have hI : Integrable (fun x : Ω ↦ Real.exp (4*|v x|)) ν :=
      (hExp.1.add (integrable_const (1:ℝ))).congr (ae_of_all _ fun _ ↦ sub_add_cancel _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hEq : (∫ x : Ω,Real.exp (4*|v x|) ∂ν)=(∫ x : Ω,Real.exp (4*|v x|)-1 ∂ν)+1 := by
      rw [integral_sub hI (integrable_const _)]
      simp
    rw [hEq]
    have hBound := mul_le_mul_of_nonneg_left (hTime.trans (min_le_left _ _)) hC.le
    unfold B
    linarith only [hExp.2,hBound,hCS]
  · intro hl' a u ha hu hWidth U₀ r
    have hSz : ∀ x : G[k],(ζ x).IsHermitian ∧ ‖ζ x‖≤s₃ := fun x ↦
      ⟨(hζN x).1,(hζN x).2.trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))⟩
    have hX (x : Ω) (i : Fin (l+1)) : ‖ξ x i‖≤R₃ := (hNorm x i).2.trans
      ((by linarith only [hR] : R/2≤R).trans (hRmax'.trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
    obtain ⟨_,_,hSq,hMoment⟩ := Hsource a u ha hu τ W hτ hW hτW l hl'
      (hTime.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      hWidth q hq ε ζ hζ hSz hζExp hζZero ξ hξ hHerm hX hTrans hMem U₀
    have hBCS : CS≤B := le_add_of_nonneg_left (show 0≤1+C*T₀ by positivity)
    exact ⟨hSq.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hBCS (by positivity))),
      hMoment.trans (ENNReal.ofReal_le_ofReal hBCS)⟩

set_option maxHeartbeats 7000000 in
theorem exists_ginibreScalarDecodedAngularChart (k : ℕ) (hk : 0<k) (j : ℕ) (hj : 2≤j)
    {δ d₀ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hd₀ : 0<d₀) :
    ∃ R ε T D B AHeight AWind CAngular : ℝ,
      0<R ∧ R≤d₀ ∧ 0<ε ∧ 0<T ∧ 0<D ∧ 0<B ∧ 0<AHeight ∧ 0<AWind ∧ 0<CAngular ∧
      ∀ l : ℕ, 1≤l → ∀ q ∈ Icc (0:ℝ) (1-δ), ∀ W : ℝ, 0<W →
      let τ := 3/(2*W*(1-q))
      let t := (l+1:ℝ)*τ
      let h := (l+1:ℝ)/W
      t≤T →
      let p := (finRotate (l+1)).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      let A := ginibreCyclicCoordinateTransfer (k:=k) p β₀ β₁
      let E := @ginibreProductExponential k (Fin (l+1)) _
      let S := ginibreCyclicTransferDomain (k:=k) (J:=Fin (l+1)) R
      let d := (β₁^(l+1)-(-β₀)^(l+1))^(k*k)
      let ν := ginibreSpectralHeatBridge k τ l
      let Ω := Fin (l+1) → G[k]
      ∃ (ξ : Ω → Fin (l+1) → M[k]) (v ψ : Ω → ℝ) (hHerm : ∀ x i, (ξ x i).IsHermitian),
        Measurable ξ ∧ Measurable v ∧ Measurable ψ ∧
        (∀ x i, ginibreMatrixOperatorNorm (ξ x i)≤d₀) ∧
        (∀ x, (∑ i, (ginibreMatrixOperatorNorm (ξ x i))^2)≤D*ginibreTotalStepEnergy x) ∧
        let γ (x : Ω) (i : Fin (l+1)) := ginibreHermitianExponential (ξ x i) (hHerm x i)
        let S₀ : Set Ω := {x | ∀ i, ginibreAngularStepEnergy (x i)<ε}
        let w := ginibreAngularAbsoluteLikelihood (ginibreAngularHeatCutoff ε) v
        Measurable γ ∧
        (∀ᵐ x ∂ν.restrict S₀, ginibreOrderedFinProduct (γ x)=1) ∧
        (∫⁻ x, (w x)^2 ∂ν)≤ENNReal.ofReal B ∧
        eLpNorm (fun x ↦ ginibreHeatPrefixMaximum (γ x)) ((2*j:ℕ):ℝ≥0∞) (ν.restrict S₀)≤
          ENNReal.ofReal (AHeight*Real.sqrt h) ∧
        ν.restrict S₀ {x | (∑ i, (ξ x i).trace.re)≠0}≤ENNReal.ofReal (AWind*h^j) ∧
        let M (x : Ω) := (ginibreAngularHeatCutoff ε x:ℂ)*ginibreComplexAngularMultiplier (v x) (ψ x)
        Integrable M ν ∧
        (∫ x,‖M x-1‖ ∂ν)≤CAngular*(t+Real.sqrt h) ∧
        (∫ x,|(M x).re-1| ∂ν)≤CAngular*(t+h) ∧
        ∀ mark : Ω → ℂ, ContinuousOn mark (E '' S) →
        ∃ F : Ω → ℂ, Continuous F ∧ F.support⊆E '' S ∧
          (∀ x∈S, F (E x)=(ginibreAngularHeatCutoff ε (E (A x)):ℂ)*
            Complex.exp (ginibreCyclicOrdinaryAngularAction p W q (ginibreCyclicCoordinateMatrix x))*mark (E x)) ∧
          (∫ x : Fin l → G[k], F (ginibreClosedIncrements x) ∂Measure.pi (fun _ : Fin l ↦ H[k])) =
            (ginibreUnitarySpectralHeatPeak k t/(d*(ginibreHeatGaussianPrefactor k τ)^(l+1)):ℝ)*
              (∫ x, M x*mark (E (ginibreCyclicCoordinateEncode (ξ x))) ∂ν) := by
  obtain ⟨R,ε,T,D,B,AH,AW,C,η,hR,hRd,hε,hT,hD,hB,hAH,hAW,hC,hη,H⟩ :=
    exists_ginibreScalarDecodedAngularChart_with_source k hk j hj hδ hδ' hd₀ (vMax:=0) le_rfl
  refine ⟨R,ε,T,D,B,AH,AW,C,hR,hRd,hε,hT,hD,hB,hAH,hAW,hC,?_⟩
  intro l hl q hq W hW τ t h hTime p β₀ β₁ A E S d ν Ω
  obtain ⟨ξ,v,ψ,hHerm,hξ,hv,hψ,hξO,hEnergy,hγ,hClosed,hw,hHeight,hWind,hI,hL,hReal,_,_,hTest⟩ :=
    H l hl q hq W hW hTime
  exact ⟨ξ,v,ψ,hHerm,hξ,hv,hψ,hξO,hEnergy,hγ,hClosed,hw,hHeight,hWind,hI,hL,hReal,hTest⟩


end NHBandPoisson
