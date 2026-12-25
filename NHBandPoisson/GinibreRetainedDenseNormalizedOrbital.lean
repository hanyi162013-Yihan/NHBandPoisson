module

public import NHBandPoisson.GinibreRetainedPhysicalOrbital
public import NHBandPoisson.GinibreRetainedReferenceBound
public import NHBandPoisson.GinibreRetainedPrefactorCancellation
public import NHBandPoisson.GinibreOrbitalDividedDensity

/-! In the paper's dense normalization the physical retained integral
approximates the orbital kernel with an error of order sqrt(L/W). -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "U[" k "," l "]" => (J[l]→G[k])
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))

attribute [local irreducible] ginibreCanonicalShiftedSchurIntegral

theorem norm_ginibreOrbitalDiagonalIntegral_le_one {k : ℕ} (u : Fin k→ℂ) :
    ‖ginibreOrbitalDiagonalIntegral u‖≤1 := by
  unfold ginibreOrbitalDiagonalIntegral
  simpa only [probReal_univ,mul_one] using
    (norm_integral_le_of_norm_le_const (μ:=complexUnitaryHaar (Fin k)) (C:=1)
      (ae_of_all _ (norm_ginibreOrbitalInsertion_le_one (Matrix.diagonal u))))

private theorem ginibreOrbitalDiagonalIntegral_eq_centered {k : ℕ} (u : Fin k→ℂ) :
    ginibreOrbitalDiagonalIntegral u =
      (∫ U₀,Complex.exp (ginibreOrbitalTrace (Matrix.diagonal u) U₀)
        ∂complexUnitaryHaar (Fin k))*(Real.exp (-ginibreHilbertSchmidtSq (Matrix.diagonal u)):ℂ) := by
  unfold ginibreOrbitalDiagonalIntegral
  rw [← integral_mul_const]
  apply integral_congr_ae
  apply ae_of_all
  intro U₀
  dsimp only
  rw [ginibreOrbitalInsertion,ginibreOrbitalExponent_eq_trace_sub,ginibreHilbertSchmidtSq_diagonal,
    trace_ginibreDiagonal_conj_mul,Complex.ofReal_exp,← Complex.exp_add,Complex.ofReal_neg,sub_eq_add_neg]
  rfl

set_option maxHeartbeats 16700000 in
theorem exists_ginibreRetainedDenseNormalizedOrbitalEstimate {δ V θMax : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (hV : 0≤V) (k : ℕ) (hθMax : 0<θMax) :
    ∃ (d ε₀ η θ C : ℝ) (W₀ : ℕ),
      0<d ∧ 0<ε₀ ∧ 0<η ∧ 0<θ ∧ 0<C ∧
    ∀ {l n : ℕ}, 3≤l+1 →
      let W : ℕ := k+1+n
      let h := (l+1:ℝ)/W
      W₀≤W → h≤η →
      ∀ {ε : ℝ}, 0<ε → ε≤ε₀ →
      ∀ a : ℂ, δ≤1-‖a‖^2 → ∀ u : F[k]→ℂ, ‖u‖≤V →
      ∀ AFrame : Set X[k,l],
      let q := ‖a‖^2
      let z (i : F[k]) := crossoverMicroscopicTestPoint (l+1) W a (u i)
      let P := ginibrePositiveFramePartition (k:=k+1) (n:=l) W q
      let G := ginibreFlatPositiveFrameGaussianVolume (k+1) (l+1) W
      let U := (ginibreFlatCompactNormalization (l+1) (k+1) n).re
      let Δ := ginibreTangentFourierDeterminant l q
      let μ := ((ginibreFrameNormalizedTrueTangentMeasure k l W q).restrict
        (ginibreFrameClippingBox (k:=k) (n:=l) ε)).restrict AFrame
      let ν := (Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))).restrict
        (ginibreScalarWishartTube (k:=k) (l:=l) d)
      let H := complexUnitaryHaar F[k]
      let μH := (Measure.pi (fun _ : Fin l ↦ H)).map ginibreClosedIncrements
      let μν := μ.prod ν
      let Ω := G[k]×((X[k,l]×(J[l]→M[k]))×U[k,l])
      let ρ := H.prod (μν.prod μH)
      P≠⊤ ∧ 0<G ∧ 0<U ∧ ∃ χ : G[k]×U[k,l]→ℝ,
      Measurable χ ∧ (∀ y,χ y∈Icc (0:ℝ) 1) ∧
      (∀ (U₀ : G[k]) (y : U[k,l]), ginibreOrderedFinProduct y=1 →
        ((∀ i,ginibreAngularStepEnergy (y i)<θ) → χ (U₀,y)=1) ∧
        (χ (U₀,y)≠0 → ∀ i,ginibreAngularStepEnergy (y i)<θMax)) ∧
      let f (x : Ω) :=
        let Y := ginibreClosedHeightReadout x.1 x.2.2
        (χ (x.1,x.2.2):ℂ)*ginibreRingOrdinaryAngularFactor W n q Y*
          Complex.exp (ginibreCenteredMicroscopicTrace a u W Y)*
          ginibreCanonicalShiftedSchurIntegral a z W x.2.1.1 x.2.1.2 Y
      Integrable f ρ ∧
      ‖(((P.toReal/G)*(1/U)*Δ^((k+1)*(k+1)):ℝ):ℂ)*(∫ x,f x ∂ρ)-
        ((μν.real univ:ℝ):ℂ)*ginibreOrbitalDiagonalIntegral u‖≤C*Real.sqrt h := by
  obtain ⟨d,ε₀,η,θ,CA,CS,W₀,C,hd,hε₀,hη,hθ,hCA,hCS,hC,Horb⟩ :=
    exists_ginibreRetainedPhysicalOrbitalEstimate hδ hδ' hV k hθMax
  obtain ⟨W₁,η₁,CP,hη₁,hCP,Hpref⟩ := exists_ginibreRetainedPrefactor_relative_error_le hδ hδ' k
  let γ := 3/(2*δ)
  have hγ : 0<γ := by unfold γ; positivity
  let B := Real.exp (2*(((k+1:ℕ):ℝ)^4)*V^2)
  have hB : 0<B := Real.exp_pos _
  let E := B*(C.toReal+3*CS+CA*(γ+1))
  have hE : 0<E := by unfold E; positivity
  refine ⟨d,ε₀,min 1 (min η η₁),θ,(1+CP)*E+CP,max W₀ W₁,hd,hε₀,
    lt_min zero_lt_one (lt_min hη hη₁),hθ,by positivity,?_⟩
  intro l n hL W h hWide hh ε hε hε' a ha u hu AFrame q z P G U Δ μ ν H μH μν Ω ρ
  have hq : 0≤q := sq_nonneg _
  have hq' : q≤1-δ := by change ‖a‖^2≤1-δ; linarith only [ha]
  have hqδ : δ≤1-q := by linarith only [hq']
  have hW : 0<(W:ℝ) := Nat.cast_pos.mpr (by unfold W; omega)
  have hh₀ : 0≤h := by unfold h; positivity
  have hh₁ : h≤1 := hh.trans (min_le_left _ _)
  have hSqrt : h≤Real.sqrt h :=
    Real.le_sqrt_of_sq_le (by nlinarith only [mul_nonneg hh₀ (sub_nonneg.mpr hh₁)])
  let τ : ℝ := 3/(2*(W:ℝ)*(1-q))
  let t := (l+1:ℝ)*τ
  let β := ginibreAngularIncrementWeight q
  let D := ((1-β)^(l+1)-(-β)^(l+1))^((k+1)*(k+1))
  let cH := ginibreUnitarySpectralHeatPeak (k+1) t/
    (D*(ginibreHeatGaussianPrefactor (k+1) τ)^(l+1))
  have ht₀ : 0≤t := by unfold t τ; have := hδ.trans_le hqδ; positivity
  have ht : t≤γ*h := by
    have ht' : t = (3/(2*(1-q)))*h := by
      unfold t τ h
      field_simp
    rw [ht']
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hqδ])) hh₀
  obtain ⟨hcH,χ,hχ,hχI,hOne,hI,hErr⟩ := Horb (n:=n) hL ((le_max_left _ _).trans hWide)
    (hh.trans ((min_le_right _ _).trans (min_le_left _ _))) hε hε' a ha u hu AFrame
  obtain ⟨hP,hG,hU,hPref⟩ := Hpref l W hL ((le_max_right _ _).trans hWide) hq hq'
    (hh.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hWn : W-(k+1)=n := by unfold W; omega
  rw [hWn] at hU hPref
  refine ⟨hP,hG,hU,χ,hχ,hχI,hOne,hI,?_⟩
  dsimp only
  let f (x : Ω) :=
    let Y := ginibreClosedHeightReadout x.1 x.2.2
    (χ (x.1,x.2.2):ℂ)*ginibreRingOrdinaryAngularFactor W n q Y*
      Complex.exp (ginibreCenteredMicroscopicTrace a u W Y)*
      ginibreCanonicalShiftedSchurIntegral a z W x.2.1.1 x.2.1.2 Y
  let J := ∫ x,f x ∂ρ
  let b := Real.exp (-ginibreHilbertSchmidtSq (Matrix.diagonal u))
  let c : ℂ := ((μν.real univ:ℝ):ℂ)*ginibreOrbitalDiagonalIntegral u
  let α := (P.toReal/G)*(cH/U)*Δ^((k+1)*(k+1))
  have hα : |α-1|≤CP*h := hPref
  have hα' : |α|≤1+CP := calc
    |α| = |(α-1)+1| := by rw [sub_add_cancel]
    _ ≤ |α-1|+1 := by simpa only [abs_one] using abs_add_le (α-1) 1
    _ ≤ _ := by
      exact add_le_add hα (le_refl _) |>.trans (by
        rw [add_comm 1 CP]
        exact add_le_add_left (mul_le_of_le_one_right hCP.le hh₁) _)
  let _ : IsProbabilityMeasure (ginibreScaledWishartLaw (W:ℝ) W (k+1)) :=
    isProbabilityMeasure_ginibreScaledWishartLaw_self (k+1) W
  let _ : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hm : μν univ≤1 :=
    (Measure.prod_mono (Measure.restrict_le_self (s:=AFrame)) (le_rfl (a:=ν)) univ).trans
      (ginibreRetainedReferenceMeasure_univ_le_one k l W q d ε)
  have hb : ‖(b:ℂ)‖ₑ≤1 := by
    rw [← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.exp_zero,Real.exp_le_exp,neg_nonpos]
    rw [ginibreHilbertSchmidtSq_diagonal]
    positivity
  have hc : ‖c‖≤1 := by
    unfold c Measure.real
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ENNReal.toReal_nonneg]
    refine (mul_le_mul ?_ (norm_ginibreOrbitalDiagonalIntegral_le_one u) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hm
  have hCe : (∫ U₀,Complex.exp (ginibreOrbitalTrace (Matrix.diagonal u) U₀) ∂H)*
        (((μν.real univ:ℝ):ℂ)*(b:ℂ))=c := by
    unfold c
    rw [ginibreOrbitalDiagonalIntegral_eq_centered]
    change _= _ * ((_ : ℂ)*(b:ℂ))
    ring
  have hErr' : ‖J/(cH:ℂ)-c‖ₑ≤ENNReal.ofReal B*
      (C*(ENNReal.ofReal h)^(1/2:ℝ)+μν univ*‖(b:ℂ)‖ₑ*
        (ENNReal.ofReal (3*CS*Real.sqrt h)+ENNReal.ofReal (CA*(t+Real.sqrt h)))) := by
    rw [← hCe]
    exact hErr
  have hHead : (ENNReal.ofReal h)^(1/2:ℝ)=ENNReal.ofReal (Real.sqrt h) := by
    rw [Real.sqrt_eq_rpow,ENNReal.ofReal_rpow_of_nonneg hh₀ (by norm_num)]
  have hTerm : CA*(t+Real.sqrt h)≤CA*(γ+1)*Real.sqrt h := by
    have hts := ht.trans (mul_le_mul_of_nonneg_left hSqrt hγ.le)
    exact (mul_le_mul_of_nonneg_left (add_le_add_left hts (Real.sqrt h)) hCA.le).trans_eq (by ring)
  have hBase : ‖J/(cH:ℂ)-c‖≤E*Real.sqrt h := by
    have h0 : 0≤E*Real.sqrt h := by positivity
    rw [← ENNReal.ofReal_le_ofReal_iff h0,ofReal_norm]
    apply hErr'.trans
    rw [hHead]
    refine (mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul'
      ((mul_le_mul' hm hb).trans_eq (one_mul _))
      (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hTerm))))).trans_eq ?_
    rw [one_mul,← ENNReal.ofReal_toReal hC,← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul hB.le]
    congr 1
    unfold E
    ring
  have hFinal : ‖(α:ℂ)*(J/(cH:ℂ))-c‖≤((1+CP)*E+CP)*Real.sqrt h := by
    rw [show (α:ℂ)*(J/(cH:ℂ))-c=(α:ℂ)*(J/(cH:ℂ)-c)+((α:ℂ)-1)*c by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    have hA := mul_le_mul hα' hBase (norm_nonneg _) (by positivity : 0≤1+CP)
    have hD := mul_le_mul hα hc (norm_nonneg _) (mul_nonneg hCP.le hh₀)
    rw [mul_one] at hD
    exact (add_le_add hA (hD.trans (mul_le_mul_of_nonneg_left hSqrt hCP.le))).trans_eq (by ring)
  have hEq : (α:ℂ)*(J/(cH:ℂ)) =
      (((P.toReal/G)*(1/U)*Δ^((k+1)*(k+1)):ℝ):ℂ)*J := by
    unfold α
    push_cast
    have hcH' : (cH:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (show 0<cH from hcH).ne'
    calc
      _ = ((P.toReal:ℂ)/(G:ℂ)*((1:ℂ)/(U:ℂ))*(Δ:ℂ)^((k+1)*(k+1))*J)*
          ((cH:ℂ)*(cH:ℂ)⁻¹) := by simp only [div_eq_mul_inv]; ring
      _ = _ := by rw [mul_inv_cancel₀ hcH',mul_one]
  rw [hEq] at hFinal
  exact hFinal

end NHBandPoisson
