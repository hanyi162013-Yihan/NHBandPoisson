module

public import NHBandPoisson.GinibreHaarTubeOrbitalAssembly
public import NHBandPoisson.GinibreMicroscopicHaarTubeDivided
public import NHBandPoisson.GinibreTranslatedSchurSupportBounds
public import NHBandPoisson.GinibreRetainedMicroscopicParameters
public import NHBandPoisson.GinibreTangentGramChartMass
public import NHBandPoisson.GinibreMicroscopicCalibrationError
public import NHBandPoisson.GinibreMicroscopicDividedErrorAssembly

/-! The actual finite Schur divided density has the Ginibre orbital
asymptotic uniformly on microscopic bulk windows. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "U[" k "," l "]" => (J[l]→ComplexUnitary F[k])
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))
local notation "M[" k "]" => Matrix F[k] F[k] ℂ

attribute [local irreducible] schurFlagFiniteDividedDensity ginibreSchurHaarTranslatedTubeDividedValue
  ginibreRingRadialReplacementPrefactor ginibreCanonicalShiftedSchurIntegral

set_option maxHeartbeats 7500000 in
theorem exists_ginibreMicroscopicDividedDensity_le
    {δ V : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hV : 0≤V) (k : ℕ) :
    ∃ (C η : ℝ) (W₀ : ℕ),0<C ∧ 0<η ∧ ∀ {l n m : ℕ},3≤l+1 →
      let W := k+1+n
      W₀≤W → (l+1:ℝ)/W≤η →
      ∀ (d : (F[k]⊕Fin m)≃Site W (l+1))
        (p : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
        (a : ℂ),δ≤1-‖a‖^2 → ∀ u : F[k]→ℂ,‖u‖≤V →
        let z (i : F[k]) := crossoverMicroscopicTestPoint (l+1) W a (u i)
        ‖((schurFlagFiniteDividedDensity d p z).toReal:ℂ)/
          (ginibreMicroscopicDividedScale (k+1) (W*(l+1)):ℂ)-ginibreOrbitalDiagonalIntegral u‖≤
          C*Real.sqrt ((l+1:ℝ)/W) := by
  obtain ⟨Θ₁,hΘ₁,HContour⟩ := exists_ginibreMicroscopicHaarTranslatedTubeDivided_le hδ hδ' hV k
  obtain ⟨Θ₂,hΘ₂,HSupport⟩ := exists_ginibreTranslatedSchur_supportBounds (sub_lt_self 1 hδ) (k+1) (Nat.succ_pos k)
  let Θ := (min Θ₁ Θ₂)^2
  have hΘ : 0<Θ := sq_pos_of_pos (lt_min hΘ₁ hΘ₂)
  have hΘ₁' : Θ≤Θ₁^2 := pow_le_pow_left₀ (le_of_lt (lt_min hΘ₁ hΘ₂)) (min_le_left _ _) _
  have hΘ₂' : Θ≤Θ₂^2 := pow_le_pow_left₀ (le_of_lt (lt_min hΘ₁ hΘ₂)) (min_le_right _ _) _
  obtain ⟨r,rGram,η₂,θ,C₂,W₂,hr,hGram,hη₂,hθ,hC₂,HDense⟩ :=
    exists_ginibreDenseGramOrbitalEstimate hδ hδ' hV k hΘ
  obtain ⟨η₁,W₁,hη₁,hW₁,HContour⟩ := HContour hGram hθ hr
  obtain ⟨W₃,HM⟩ := exists_ginibreRetainedMicroscopicParameters hδ hΘ₂ hV (k+1)
  obtain ⟨W₄,η₄,C₄,hη₄,hC₄,HMass⟩ := exists_ginibreGramWishartReferenceMass_sub_one_le hδ hδ' hGram hr k
  obtain ⟨W₅,η₅,hη₅,HTrue⟩ := exists_ginibreFrameTrueTangentMeasure_univ_bounds hδ hδ' k
  obtain ⟨η₆,C₆,hη₆,hC₆,HCal⟩ := exists_ginibreMicroscopicCalibration_abs_sub_one_le (k+1) (Nat.succ_pos k)
  obtain ⟨W₇,hW₇⟩ := exists_nat_ge (max W₁ (max (4*(k+1:ℝ)/3+1) (2*(k+1:ℝ))))
  let ws : Finset ℕ := {W₂,W₃,W₄,W₅,W₇}
  have hws : ws.Nonempty := ⟨W₇,by simp [ws]⟩
  let W₀ := ws.max' hws
  let η := min 1 (min (min η₁ η₂) (min (min η₄ η₅) η₆))
  let κ := Real.pi^(k+1)*∏ j : F[k],(j.val.factorial:ℝ)
  let C := 4*κ+(1+C₆)*(C₂+C₄)+C₆
  refine ⟨C,η,W₀,by unfold C κ; positivity,
    lt_min zero_lt_one (lt_min (lt_min hη₁ hη₂) (lt_min (lt_min hη₄ hη₅) hη₆)),?_⟩
  intro l n m hL W hWide hRatio d p a ha u hu z
  let q := ‖a‖^2
  let N := W*(l+1)
  let h := (l+1:ℝ)/(W:ℝ)
  have hW : 0<W := by unfold W; omega
  have hWR : 0<(W:ℝ) := Nat.cast_pos.mpr hW
  have hN : 0<N := Nat.mul_pos hW (Nat.succ_pos l)
  have hq : 0≤q := sq_nonneg _
  have hBulk : q≤1-δ := by unfold q; linarith only [ha]
  have hWidth (w : ℕ) (hw : w∈ws) : w≤W := (Finset.le_max' ws w hw).trans hWide
  have hLarge := hW₇.trans (Nat.cast_le.mpr (hWidth W₇ (by simp [ws])))
  have hW₁' : W₁≤(W:ℝ) := (le_max_left _ _).trans hLarge
  have hWcast : 1≤(W:ℝ) := hW₁.trans hW₁'
  have hCalWidth : k+1≤n := by
    have h' : (2*((k+1:ℕ):ℝ))≤(W:ℝ) := by
      rw [Nat.cast_succ]
      exact (le_max_right _ _).trans ((le_max_right _ _).trans hLarge)
    have h'' : 2*(k+1)≤W := by exact_mod_cast h'
    unfold W at h''
    omega
  have hTriWidth : 4*(k+1:ℝ)/3+1≤(W:ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hLarge)
  have hRA : h≤min η₁ η₂ := hRatio.trans ((min_le_left _ _).trans' (min_le_right _ _))
  have hRB : h≤min (min η₄ η₅) η₆ := hRatio.trans ((min_le_right _ _).trans' (min_le_right _ _))
  have hRC : h≤min η₄ η₅ := hRB.trans (min_le_left _ _)
  have hRatio1 : h≤1 := hRatio.trans (min_le_left _ _)
  have hInv : (W:ℝ)⁻¹≤h := by
    unfold h
    rw [← one_div]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg l)) hWR.le
  obtain ⟨_,hG,hU,χ,hχ,hRange,hOne,hCut,hIntegrable,hOrb⟩ :=
    HDense (n:=n) hL (hWidth W₂ (by simp [ws])) (hRA.trans (min_le_right _ _)) a ha u hu
  obtain ⟨hρ,hρΘ,hzNat,hNear,_,_,_,_,_⟩ :=
    HM (L:=l+1) (W:=W) (Nat.succ_le_succ (Nat.zero_le l)) (hWidth W₃ (by simp [ws])) hW a ha u hu
  have hz (i : F[k]) : ‖z i‖≤1 := by simpa only [Nat.cast_succ,z] using hzNat i
  obtain ⟨hMass₀,hMass₁⟩ := HTrue hL (hWidth W₅ (by simp [ws])) hW
    (hRC.trans (min_le_right _ _)) hq hBulk
  have hν₀ : ginibreFrameTrueTangentMeasure k l W q univ≠0 :=
    ((by norm_num : (0:ℝ≥0∞)<(2:ℝ≥0∞)⁻¹).trans_le hMass₀).ne'
  let ρ := (Real.sqrt ((l+1:ℝ)*(W:ℝ)))⁻¹*V
  let c := (ginibreWishartTiltMass (W:ℝ) (k+1) n).toReal^(l+1)*Real.exp
    (((l+1:ℕ):ℝ)*((W:ℝ)*(((k+1:ℕ):ℝ)*q+4*((k+1:ℕ):ℝ)^5*ρ)+((k+1:ℕ):ℝ)*Real.log 2))
  have hSupp (Y : U[k,l]) (hY : χ Y≠0) :
      (∀ i,‖ginibreRingRadialShift z Y i‖≤2) ∧
      ‖ginibreRingRadialReplacementPrefactor (W:ℝ) n z Y‖≤c := by
    have hNear' (i : F[k]) : ‖z i-a‖≤min Θ₂ ρ := by
      rw [min_eq_right (show ρ≤Θ₂ from by simpa only [ρ,Nat.cast_succ] using hρΘ)]
      simpa only [z,ρ,Nat.cast_succ] using hNear i
    have h₀ : 0≤ρ := by simpa only [ρ,Nat.cast_succ] using hρ
    exact HSupport (l:=l) (n:=n) hL z a hz hBulk h₀ hNear' hΘ₂' Y (fun hy ↦ hY (hCut Y hy))
  have hc : 0≤c := by unfold c; positivity
  let T := ginibreSchurHaarTranslatedTubeDividedValue d p z rGram r χ
  let J₀ : ℂ := (schurFlagFiniteDividedDensity d p z).toReal
  have hErr : ‖J₀-T‖≤4*(W:ℝ)⁻¹ := by
    let z' (i : F[k]) := crossoverMicroscopicTestPoint ((l+1:ℕ):ℝ) (W:ℝ) a (u i)
    have hZ : z'=z := by
      funext i
      unfold z' z
      rw [Nat.cast_succ]
    have hVal : ‖((schurFlagFiniteDividedDensity d p z').toReal:ℂ)-
        ginibreSchurHaarTranslatedTubeDividedValue d p z' rGram r χ‖ₑ≤4*ENNReal.ofReal ((W:ℝ)⁻¹) :=
      HContour (l:=l) (n:=n) hL hW₁' (hRA.trans (min_le_left _ _)) d p a ha u hu Θ hΘ₁' χ hχ hRange hOne hCut
    rw [hZ] at hVal
    have hVal' := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hVal
    rw [← ofReal_norm,ENNReal.toReal_ofReal (norm_nonneg _),ENNReal.toReal_mul,
      ENNReal.toReal_ofNat,ENNReal.toReal_ofReal (inv_nonneg.mpr hWR.le)] at hVal'
    exact hVal'
  let μ := (ginibreFrameNormalizedTrueTangentMeasure k l W q).restrict (ginibreTangentGramIncrementChart k l rGram)
  let ν := ginibreTranslatedWishartTubeMeasure k l n r
  let ω := Measure.pi (fun _ : J[l] ↦ complexUnitaryHaar F[k])
  let f (x : (X[k,l]×(J[l]→M[k]))×U[k,l]) := (χ x.2:ℂ)*ginibreRingOrdinaryAngularFactor (W:ℝ) n q x.2*
    Complex.exp (ginibreCenteredMicroscopicTrace a u (W:ℝ) x.2)*
    ginibreCanonicalShiftedSchurIntegral a z (W:ℝ) x.1.1 x.1.2 x.2
  let I := ∫ x,f x ∂(μ.prod ν).prod ω
  let P := (ginibrePositiveFramePartition (k:=k+1) (n:=l) W q).toReal
  let G := ginibreFlatPositiveFrameGaussianVolume (k+1) (l+1) W
  let A := (ginibreFlatCompactNormalization (l+1) (k+1) n).re
  let Δ := ginibreTangentFourierDeterminant l q^((k+1)*(k+1))
  let M := (ginibreWishartTiltMass (W:ℝ) (k+1) n).toReal
  let F := (ginibreFlatPositiveFramePartition (k:=k+1) (n:=l) W).toReal
  let K := (complexWishartDensityConstant (k+1) n)^(l+1)*
    (complexWishartDensityConstant (k+1) (N-(k+1)))⁻¹
  let S := schurFlagReferenceVolumeFactor N (k+1)*((W:ℝ)/Real.pi)^((k+1)*N)*K.toReal
  let c₀ := ((N:ℝ)/Real.pi)^(Fintype.card (FlagLowerEntry (k+1)))
  let b := (G/F)*(ginibreDenseMoment (n*(l+1)) (k+1) N/ginibreDenseMoment (N-(k+1)) (k+1) N)
  let Q : ℂ := (((P/G)*(1/A)*Δ:ℝ):ℂ)*I
  let O := ginibreOrbitalDiagonalIntegral u
  have hRaw := ginibreHaarTranslatedTubeDividedValue_eq_orbital d p hL a u hδ hδ' hBulk
    hTriWidth rGram r hr χ hχ hRange hν₀ hMass₁ hc hz (fun Y hY ↦ (hSupp Y hY).1)
    (fun Y hY ↦ (hSupp Y hY).2) hIntegrable
  dsimp only at hRaw
  let c₁ := ((W:ℝ)*(l+1:ℝ)/Real.pi)^(Fintype.card (FlagLowerEntry (k+1)))
  let Δ₁ : ℂ := (ginibreTangentFourierDeterminant l q:ℂ)^(Fintype.card (F[k]×F[k]))
  have hR : (c₁:ℂ)*T = ((S*P:ℝ):ℂ)*Δ₁*(M:ℂ)^(l+1)*I := hRaw
  have hC₁ : c₁=c₀ := by
    unfold c₁ c₀ N
    rw [Nat.cast_mul,Nat.cast_succ]
  have hΔ₁ : Δ₁=(Δ:ℂ) := by
    simp only [Δ₁,Δ,Complex.ofReal_pow,Fintype.card_prod,Fintype.card_fin]
  have hRaw' : (c₀:ℂ)*T = ((S*P:ℝ):ℂ)*(Δ:ℂ)*(M:ℂ)^(l+1)*I := by
    rwa [hC₁,hΔ₁] at hR
  have hUnits := ginibreMicroscopicDividedScale_eq_retained_units (k+1) l n hW
  have hc₀ : 0<c₀ := by unfold c₀; positivity
  have hUnits' : (S:ℂ)*(G:ℂ)*((M:ℂ)^(l+1)*(A:ℂ))=
      (ginibreMicroscopicDividedScale (k+1) N:ℂ)*(b:ℂ)*(c₀:ℂ) := by
    have he : S*G*(M^(l+1)*A)/c₀=ginibreMicroscopicDividedScale (k+1) N*b := hUnits
    exact_mod_cast (div_eq_iff hc₀.ne').mp he
  have hT : T=(ginibreMicroscopicDividedScale (k+1) N:ℂ)*(b:ℂ)*Q := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hc₀.ne')
    calc
      _ = ((S*P:ℝ):ℂ)*(Δ:ℂ)*(M:ℂ)^(l+1)*I := hRaw'
      _ = ((S:ℂ)*(G:ℂ)*((M:ℂ)^(l+1)*(A:ℂ)))*Q := by
        unfold Q
        push_cast
        have hg : (G:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (show 0<G from hG).ne'
        have ha : (A:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (show 0<A from hU).ne'
        field_simp [hg,ha]
      _ = _ := by rw [hUnits']; ring
  have hMass : |(μ.prod ν).real univ-1|≤C₄*h :=
    HMass hL (hWidth W₄ (by simp [ws])) hW (hRC.trans (min_le_left _ _)) hq hBulk
  have hCal : |b-1|≤C₆*h := HCal l n hCalWidth (hRB.trans (min_le_right _ _))
  exact norm_ginibreMicroscopicDividedError_le hN hWcast (by positivity) hRatio1 hInv
    (by norm_num) hC₄.le hT hErr hOrb hMass hCal hC₆.le (norm_ginibreOrbitalDiagonalIntegral_le_one u)

end NHBandPoisson
