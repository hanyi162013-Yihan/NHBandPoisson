module

public import NHBandPoisson.EigenvectorEnvelopeFromSum
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Markov's inequality gives one event on which all bulk left and
right eigenvectors satisfy their spatial envelopes. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal Matrix BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

def HasBulkEigenvectorEnvelopes (d : Site W ℓ → Site W ℓ → ℕ) (δ B c : ℝ)
    (A : BandMatrix W ℓ) : Prop :=
  ∀ z∈bulk δ, ∀ r s : BandVector W ℓ, totalMass r=1 → totalMass s=1 →
    (RightEigenpair A z r ∨ LeftEigenpair A z r) →
    (RightEigenpair A z s ∨ LeftEigenpair A z s) →
    ∀ center y : Site W ℓ, (∀ b,blockMass r b≤blockMass r center.1) →
      ‖s y‖≤B*Real.exp (-c*d center y/(W:ℝ)^2)

private theorem exists_oriented_unitEigenpair (A : BandMatrix W ℓ) (z : ℂ) (v : BandVector W ℓ)
    (hv : totalMass v=1) (he : RightEigenpair A z v ∨ LeftEigenpair A z v) :
    ∃ side : Bool, ∃ w : BandVector W ℓ, totalMass w=1 ∧
      RightEigenpair (eigenvectorSideMatrix side A) z w ∧
      (∀ b,blockMass w b=blockMass v b) ∧ (∀ x,‖w x‖=‖v x‖) := by
  rcases he with hr | hl
  · exact ⟨false,v,hv,hr,fun _ ↦ rfl,fun _ ↦ rfl⟩
  · let w := star v
    have hNorm (x : Site W ℓ) : ‖w x‖=‖v x‖ := by change ‖star (v x)‖=‖v x‖; simp
    have hb (b : Fin ℓ) : blockMass w b=blockMass v b := by unfold blockMass; simp_rw [hNorm]
    have hw : totalMass w=1 := by unfold totalMass; simp_rw [hb]; exact hv
    have he : RightEigenpair (eigenvectorSideMatrix true A) z w := by
      change Aᵀ *ᵥ w=z • w
      rw [Matrix.mulVec_transpose]
      exact (leftEigenpair_iff_row A z v).mp hl
    exact ⟨true,w,hw,he,hb,hNorm⟩

theorem volume_bulk_le_pi {δ : ℝ} (hδ : 0≤δ) : (volume : Measure ℂ) (bulk δ)≤ENNReal.ofReal Real.pi := by
  have h : bulk δ⊆closedBall (0:ℂ) 1 := by
    intro z hz
    change ‖z‖^2≤1-δ at hz
    rw [mem_closedBall,dist_zero_right]
    nlinarith only [hz,hδ,norm_nonneg z]
  refine (measure_mono h).trans_eq ?_
  rw [Complex.volume_closedBall,ENNReal.ofReal_one,one_pow,one_mul,← NNReal.coe_real_pi,
    ENNReal.ofReal_coe_nnreal]

set_option maxHeartbeats 1800000 in
theorem exists_simultaneousEigenvectorEnvelope_event
    (hW : 0<W) (hℓ : 0<ℓ) (i : Site W ℓ)
    (d : Site W ℓ → Site W ℓ → ℕ)
    (hTri : ∀ x y z,d x z≤d x y+d y z) (hSame : ∀ x y,x.1=y.1 → d x y≤W)
    (μ : Measure (BandMatrix W ℓ))
    (hSep : ∀ᵐ A ∂μ,A.charpoly.Separable)
    (hMinor : ∀ᵐ A ∂μ,∀ a,IsCoprime A.charpoly (principalMinor A a).charpoly)
    {δ p C c D : ℝ} (hδ : 0≤δ) (hC : 0≤C) (hc : 0≤c) (hD : 0<D)
    (hCorr : BoxSpatialCorrelationBound μ i d δ p C c) (M : ℕ) (hM : W*ℓ≤M) :
    ∃ E : Set (BandMatrix W ℓ), MeasurableSet E ∧
      μ Eᶜ≤ENNReal.ofReal (4*C*Real.pi*(M:ℝ)^(-D)) ∧
      ∀ A∈E,HasBulkEigenvectorEnvelopes d δ (Real.exp (c/2)*(M:ℝ)^(D+389)) (c/2) A := by
  let S := weightedBulkCorrelationSum i d δ c
  let N := W*ℓ
  let T : ℝ := (M:ℝ)^(D+388)
  let R : Set (BandMatrix W ℓ) :=
    {A | ∀ j : Fin (Fintype.card (Site W ℓ)),(orderedEigenvalues A j,A)∈boxSpectralRegularSet W ℓ}
  let E : Set (BandMatrix W ℓ) := R∩{A | S A≤ENNReal.ofReal T}
  have hR : MeasurableSet R := by
    have hEq : R=⋂ j : Fin (Fintype.card (Site W ℓ)),
        (fun A : BandMatrix W ℓ ↦ (orderedEigenvalues A j,A)) ⁻¹' boxSpectralRegularSet W ℓ := by
      ext A
      simp [R]
    rw [hEq]
    exact MeasurableSet.iInter fun j ↦ (measurableSet_boxSpectralRegularSet W ℓ).preimage
      ((measurable_orderedEigenvalues.eval (a := j)).prodMk measurable_id)
  have hReg : ∀ᵐ A ∂μ,A∈R := by
    filter_upwards [hSep,hMinor] with A hSa hMa
    exact fun j ↦ mem_boxSpectralRegularSet_orderedEigenvalues A hSa hMa j
  have hS : Measurable S := measurable_weightedBulkCorrelationSum i d δ c
  have hM₀ : 0<(M:ℝ) := by exact_mod_cast (Nat.mul_pos hW hℓ).trans_le hM
  have hT : 0<T := Real.rpow_pos_of_pos hM₀ _
  have hN : (N:ℝ)≤M := by exact_mod_cast hM
  have hWM : (W:ℝ)≤M := by
    exact_mod_cast (Nat.le_mul_of_pos_right W hℓ).trans hM
  have hMoment : (∫⁻ A,S A ∂μ)≤ENNReal.ofReal (4*C*Real.pi*(M:ℝ)^388) := by
    refine (lintegral_weightedBulkCorrelationSum_le μ i d hC hc hCorr).trans ?_
    refine (mul_le_mul' le_rfl (volume_bulk_le_pi hδ)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hN' : (N:ℝ)^2*(W:ℝ)^386≤(M:ℝ)^388 := by
      calc
        _ ≤ (M:ℝ)^2*(M:ℝ)^386 := by gcongr
        _ = _ := by rw [← pow_add]
    change 4*C*(N:ℝ)^2*(W:ℝ)^386*Real.pi≤_
    nlinarith only [mul_le_mul_of_nonneg_left hN' (by positivity : 0≤4*C*Real.pi)]
  have hBad : μ Eᶜ≤ENNReal.ofReal (4*C*Real.pi*(M:ℝ)^(-D)) := by
    have hNull : μ Rᶜ=0 := hReg
    have hSubset : {A | S A≤ENNReal.ofReal T}ᶜ⊆{A | ENNReal.ofReal T≤S A} :=
      fun A h ↦ by
        change ¬S A≤ENNReal.ofReal T at h
        exact (lt_of_not_ge h).le
    calc
      _ ≤ μ Rᶜ + μ {A | S A≤ENNReal.ofReal T}ᶜ := by unfold E; rw [compl_inter]; exact measure_union_le _ _
      _ ≤ μ {A | ENNReal.ofReal T≤S A} := by rw [hNull,zero_add]; exact measure_mono hSubset
      _ ≤ (∫⁻ A,S A ∂μ)/ENNReal.ofReal T :=
        meas_ge_le_lintegral_div hS.aemeasurable (ENNReal.ofReal_pos.mpr hT).ne' ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (4*C*Real.pi*(M:ℝ)^388)/ENNReal.ofReal T :=
        ENNReal.div_le_div_right hMoment _
      _ = _ := by
        rw [← ENNReal.ofReal_div_of_pos hT]
        congr 1
        unfold T
        rw [Real.rpow_add hM₀,Real.rpow_ofNat,Real.rpow_neg hM₀.le]
        field_simp [pow_ne_zero _ hM₀.ne', (Real.rpow_pos_of_pos hM₀ D).ne']
  refine ⟨E,hR.inter (measurableSet_le hS measurable_const),hBad,?_⟩
  intro A hEA z hz r s hr hs hRe hSe center y hMax
  obtain ⟨u,r',hr',hRe',hBr,hNr⟩ := exists_oriented_unitEigenpair A z r hr hRe
  obtain ⟨v,s',hs',hSe',_,hNs⟩ := exists_oriented_unitEigenpair A z s hs hSe
  have hRoot := (exists_unit_rightEigenpair_iff_isRoot (eigenvectorSideMatrix u A) z).mp ⟨r',hr',hRe'⟩
  rw [eigenvectorSideMatrix_charpoly] at hRoot
  obtain ⟨j,hj⟩ := (mem_roots_iff_exists_orderedEigenvalues A z).mp
    ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr hRoot)
  have hRz := hEA.1 j
  rw [hj] at hRz
  have hE := eigenvector_envelope_of_weightedBulkCorrelationSum_le hW hℓ i d hTri hSame hc hT.le A
    hEA.2 hz hRz u v hr' hs' hRe' hSe' center y (fun b ↦ by rw [hBr,hBr]; exact hMax b)
  rw [hNs] at hE
  have hTN : T*(N:ℝ)≤(M:ℝ)^(D+389) := by
    calc
      _ ≤ T*(M:ℝ) := mul_le_mul_of_nonneg_left hN hT.le
      _ = (M:ℝ)^(D+388)*(M:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hM₀]; congr 1; ring
  exact hE.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hTN (Real.exp_nonneg _)) (Real.exp_nonneg _)).trans_eq (by ring))

end NHBandPoisson
