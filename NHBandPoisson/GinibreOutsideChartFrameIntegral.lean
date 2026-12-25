module

public import NHBandPoisson.GinibreFrameTailComparison

/-! The frame action left after source integration has a real
coefficient. Its action tail has the same Gaussian volume scale. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal ComplexOrder

namespace NHBandPoisson

variable {k n : ℕ}
local notation "X" => HermitianMatrixCoordinates k
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "A" => (Fin (n+1) → M)

def ginibreCyclicFrameAction (F : A) : ℝ :=
  frameMassAction F (frameMassThreePointAverage (finRotate (n+1)) F)

theorem measurable_ginibreCyclicFrameAction (k n : ℕ) :
    Measurable (ginibreCyclicFrameAction (k:=k) (n:=n)) := by
  let H := ginibrePositiveFrameConeWeight (k:=k) (n:=n) 1 0
  have h : Measurable H := measurable_ginibrePositiveFrameConeWeight 1 0
  have he : ginibreCyclicFrameAction (k:=k) (n:=n)=fun x ↦ -Real.log (H x).toReal := by
    funext x
    unfold H ginibrePositiveFrameConeWeight ginibreCyclicFrameAction frameMassMarkedAction
    simp [ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  rw [he]
  exact (Real.measurable_log.comp h.ennreal_toReal).neg

theorem ginibreCyclicFrameAction_congruence {T : M} (hT : T.PosDef) (F : A)
    (hF : ∀ i, (F i).PosDef) :
    ginibreCyclicFrameAction (fun i ↦ T*F i*Tᴴ)=ginibreCyclicFrameAction F := by
  let e := finRotate (n+1)
  have hC : frameMassThreePointAverage e (fun i ↦ T*F i*Tᴴ) =
      fun i ↦ T*frameMassThreePointAverage e F i*Tᴴ := by
    funext i
    simp only [frameMassThreePointAverage,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul]
  unfold ginibreCyclicFrameAction
  rw [hC]
  simpa only [frameMassMarkedAction,zero_mul,add_zero] using
    frameMassMarkedAction_congruence hT F _ hF (frameMassThreePointAverage_posDef e F hF) 0

theorem lintegral_ginibreCyclicFrameAction_realCoefficientTail
    (W w : ℕ) (hW : 0<W) (hw : k<w) (hkw : 2*k≤w)
    {a α c t : ℝ} (ha : 0<a) (haW : a*(W:ℝ)≤w) (hc : 0≤c)
    (hWidth : (6*w:ℝ)+c≤α) {S : Set (Fin n → X)} (hS : MeasurableSet S)
    (hGap : ∀ y∈S, (∀ i, (hermitianMatrixOfCoordinates (y i)).PosDef) →
      t≤ginibreCyclicFrameAction (anchoredConeField y)) :
    (∫⁻ y in S, ENNReal.ofReal (Real.exp (-α*ginibreCyclicFrameAction (anchoredConeField y)))
        ∂Measure.pi (fun _ : Fin n ↦ hermitianConeMeasure k))≤
      ENNReal.ofReal (ginibreFlatPositiveFrameGaussianVolume k (n+1) W*
        Real.exp (-c*t+(n:ℝ)*ginibreFrameTailRate k a)) := by
  let μ := Measure.pi (fun _ : Fin n ↦ hermitianConeMeasure k)
  let f (y : Fin n → X) := ENNReal.ofReal (Real.exp (-α*ginibreCyclicFrameAction (anchoredConeField y)))
  let g (y : Fin n → X) := hermitianConeOpenPathWeight w (1:M) y
  let D := ENNReal.ofReal (Real.exp (-c*t))
  have hInt : (∫⁻ y in S, f y ∂μ)≤D*(ginibreConePairMass k w)^n := by
    rw [← lintegral_indicator hS]
    calc
      _ ≤ ∫⁻ y, D*g y ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_hermitianConeMeasure_pi_posDef n k] with y hy
        by_cases hY : y∈S
        · rw [indicator_of_mem hY]
          let F := anchoredConeField y
          let G := ginibreCyclicFrameAction F
          have hF : ∀ i, (F i).PosDef := Fin.cases Matrix.PosDef.one (fun j ↦ hy j)
          have hG : 0≤G := frameMassAction_threePoint_nonneg _ _ hF
          have hFirst : -α*G≤-c*t-(6*w:ℝ)*G := by
            have h₁ := mul_le_mul_of_nonneg_right hWidth hG
            have h₂ := mul_le_mul_of_nonneg_left (hGap y hY hy) hc
            change c*t≤c*G at h₂
            nlinarith only [h₁,h₂]
          have h₂ := exp_neg_mul_frameMassAction_anchor_le_openPath (6*w) w n Matrix.PosDef.one y hy le_rfl
          calc
            f y ≤ ENNReal.ofReal (Real.exp (-c*t-(6*w:ℝ)*G)) :=
              ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hFirst)
            _ = D*ENNReal.ofReal (Real.exp (-((6*w:ℕ):ℝ)*G)) := by
              push_cast
              rw [sub_eq_add_neg,← neg_mul,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
            _ ≤ D*g y := mul_le_mul' le_rfl h₂
        · rw [indicator_of_notMem hY]
          exact zero_le
      _ = _ := by
        unfold D g μ ginibreConePairMass
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_hermitianConeOpenPathWeight w n Matrix.PosDef.one]
  let C := ginibreConePairLogConstant k+15*(k:ℝ)*((k:ℝ)^2+1)
  let d := (k:ℝ)^2/2
  let R := Real.exp C * (w:ℝ)^(-d)
  have hw' : 0<(w:ℝ) := by exact_mod_cast (Nat.zero_le k).trans_lt hw
  have hW' : 0<(W:ℝ) := by exact_mod_cast hW
  have hR : 0<R := by unfold R; positivity
  have hLog : Real.log a+Real.log (W:ℝ)≤Real.log w := by
    rw [← Real.log_mul ha.ne' hW'.ne']
    exact Real.log_le_log (mul_pos ha hW') haW
  have hVol := ginibreFlatPositiveFrameGaussianVolume_pos k (Nat.succ_pos n) hW
  have hP : ginibreConePairMass k w≤ENNReal.ofReal R := ginibreConePairMass_le_gaussian_scale hw hkw
  refine hInt.trans ((mul_le_mul' le_rfl (pow_le_pow_left' hP n)).trans ?_)
  unfold D
  rw [← ENNReal.ofReal_pow hR.le,← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (Real.exp_ne_zero _) (pow_ne_zero _ hR.ne'),Real.log_exp,Real.log_pow,
    Real.log_mul hVol.ne' (Real.exp_ne_zero _),Real.log_exp,log_ginibreFlatPositiveFrameGaussianVolume k
      (Nat.succ_pos n) hW]
  unfold R
  rw [Real.log_mul (Real.exp_ne_zero _) (Real.rpow_pos_of_pos hw' _).ne',Real.log_exp,Real.log_rpow hw']
  have hN : 0≤d*(n:ℝ) := by unfold d; positivity
  have hL : 0≤d*Real.log (n+1:ℝ) := mul_nonneg (by unfold d; positivity)
    (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n]))
  have h := mul_le_mul_of_nonneg_left hLog hN
  unfold ginibreFlatPositiveFrameGaussianLog ginibreFrameTailRate
  push_cast
  dsimp only [d,C] at h hL ⊢
  linarith only [h,hL]

/-- The simplex integral with a real action coefficient, including
the total-mass estimate at a zero threshold. -/
theorem exists_ginibreConeSimplexPartition_actionCut_le (k : ℕ) {δ : ℝ} (hδ : 0<δ) :
    ∃ (W₀ : ℕ) (C : ℝ), 0<W₀ ∧ 0≤C ∧ ∀ {l W : ℕ}, W₀≤W →
      ∀ t α : ℝ, δ*W≤α →
      ginibreConeSimplexPartition (fun F : Fin (l+1)→Matrix (Fin k) (Fin k) ℂ ↦
        if t≤ginibreCyclicFrameAction F then ENNReal.ofReal (Real.exp (-α*ginibreCyclicFrameAction F))
        else 0)≤ENNReal.ofReal (ginibreFlatPositiveFrameGaussianVolume k (l+1) W*
          Real.exp (-(δ/2)*t*(W:ℝ)+C*(l+1:ℝ))) := by
  obtain ⟨W₁,hW₁⟩ := exists_nat_ge (48*((2*k+1:ℕ):ℝ)/δ)
  let a := δ/48
  let C := |ginibreFrameTailRate k a|
  refine ⟨max 1 W₁,C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),abs_nonneg _,?_⟩
  intro n W hW t α hα
  have hW' : 0<W := (le_max_left 1 W₁).trans hW
  have hW₀ : (0:ℝ)<W := by exact_mod_cast hW'
  have hWide := (div_le_iff₀ hδ).mp (hW₁.trans (show (W₁:ℝ)≤W by exact_mod_cast (le_max_right 1 W₁).trans hW))
  let w : ℕ := ⌊δ*(W:ℝ)/24⌋₊
  have hwFloor : (w:ℝ)≤δ*W/24 := Nat.floor_le (by positivity)
  have hwLower : δ*W/24<(w:ℝ)+1 := Nat.lt_floor_add_one _
  have hwHigh : (2*k:ℝ)+1≤δ*W/48 := by push_cast at hWide; nlinarith only [hWide]
  have hwApprox : a*W≤(w:ℝ) := by
    unfold a
    have h : (1:ℝ)≤δ*W/48 := by
      have h₀ : 0≤(k:ℝ) := Nat.cast_nonneg k
      linarith only [hwHigh,h₀]
    nlinarith only [h,hwLower]
  have hkwR : (2*k:ℝ)+1≤(w:ℝ) := hwHigh.trans (by simpa only [a,div_mul_eq_mul_div] using hwApprox)
  have hkw : 2*k+1≤w := by exact_mod_cast hkwR
  let c := δ*(W:ℝ)/2
  have hc : 0≤c := by unfold c; positivity
  have hWidth : (6*w:ℝ)+c≤α := by
    unfold c
    nlinarith only [hα,hwFloor,mul_nonneg hδ.le hW₀.le]
  let F := Fin (n+1) → Matrix (Fin k) (Fin k) ℂ
  let G := ginibreCyclicFrameAction (k:=k) (n:=n)
  let E : Set F := {x | t≤G x}
  let f (x : F) := ENNReal.ofReal (Real.exp (-α*G x))
  have hG : Measurable G := measurable_ginibreCyclicFrameAction k n
  have hE : MeasurableSet E := measurableSet_le measurable_const hG
  have hf : Measurable f := (Real.measurable_exp.comp (hG.const_mul _)).ennreal_ofReal
  have hInv (T : Matrix (Fin k) (Fin k) ℂ) (hT : T.PosDef) (x : F) (hx : ∀ i, (x i).PosDef) :
      E.indicator f (fun i ↦ T*x i*Tᴴ)=E.indicator f x := by
    have he := ginibreCyclicFrameAction_congruence hT x hx
    simp only [Set.indicator,show ∀ y : F, y∈E ↔ t≤G y from fun _ ↦ Iff.rfl,f,G,he]
  have hP := ginibreConeSimplexPartition_eq_anchor (hG:=hf.indicator hE) hInv
  let S : Set (Fin n → HermitianMatrixCoordinates k) := anchoredConeField ⁻¹' E
  have hAnchor : Measurable (anchoredConeField (k:=k) (n:=n)) := by
    apply Measurable.of_eval
    intro i
    exact Fin.cases measurable_const (fun j ↦ (continuous_hermitianMatrixOfCoordinates k).measurable.comp
      (measurable_pi_apply j)) i
  have hS : MeasurableSet S := hAnchor hE
  have hI := lintegral_ginibreCyclicFrameAction_realCoefficientTail W w hW'
    (by omega) (by omega) (show 0<a by unfold a; positivity) hwApprox hc hWidth hS
      (fun y hy _ ↦ hy)
  have hId (y : Fin n → HermitianMatrixCoordinates k) :
      E.indicator f (anchoredConeField y)=S.indicator (f ∘ anchoredConeField) y := rfl
  simp_rw [hId,lintegral_indicator hS] at hP
  change ginibreConeSimplexPartition (E.indicator f)≤_
  rw [hP]
  refine hI.trans (ENNReal.ofReal_le_ofReal ?_)
  apply mul_le_mul_of_nonneg_left _ (ginibreFlatPositiveFrameGaussianVolume_pos _ (Nat.succ_pos _) hW').le
  apply Real.exp_le_exp.mpr
  have h₀ := mul_le_mul_of_nonneg_left (le_abs_self (ginibreFrameTailRate k a)) (Nat.cast_nonneg n)
  have h₁ : 0≤C := abs_nonneg _
  unfold c
  nlinarith only [h₀,h₁]

/-- At a fixed action gap, an exponential cost in the number of
sites is absorbed in the wide-band regime. -/
theorem exists_ginibreConeSimplexPartition_realCoefficientTail (k : ℕ) {δ t : ℝ}
    (hδ : 0<δ) (ht : 0<t) (D : ℝ) :
    ∃ (W₀ : ℕ) (η : ℝ), 0<W₀ ∧ 0<η ∧
      ∀ {n W : ℕ}, W₀≤W → (n+1:ℝ)/W≤η → ∀ α : ℝ, δ*W≤α →
      (ENNReal.ofReal (Real.exp (D*(n+1:ℝ))))*
        ginibreConeSimplexPartition (fun F : Fin (n+1) → Matrix (Fin k) (Fin k) ℂ ↦
          if t≤ginibreCyclicFrameAction F then ENNReal.ofReal (Real.exp (-α*ginibreCyclicFrameAction F))
          else 0)≤
        ENNReal.ofReal (ginibreFlatPositiveFrameGaussianVolume k (n+1) W*Real.exp (-(δ*t/4)*(W:ℝ))) := by
  obtain ⟨W₀,C,hW₀,hC,H⟩ := exists_ginibreConeSimplexPartition_actionCut_le k hδ
  let B := 1+|D|+C
  have hB : 0<B := by unfold B; positivity
  let η := δ*t/(4*B)
  have hη : 0<η := by unfold η; positivity
  refine ⟨W₀,η,hW₀,hη,?_⟩
  intro n W hW hAspect α hα
  have hW' : 0<W := hW₀.trans_le hW
  have hW₀r : (0:ℝ)<W := Nat.cast_pos.mpr hW'
  refine (mul_le_mul' le_rfl (H hW t α hα)).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),mul_left_comm,← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (ginibreFlatPositiveFrameGaussianVolume_pos _ (Nat.succ_pos _) hW').le
  apply Real.exp_le_exp.mpr
  have hLen := (div_le_iff₀ hW₀r).mp hAspect
  have hExp : (n+1:ℝ)*B≤(δ*t/4)*(W:ℝ) := by
    refine (mul_le_mul_of_nonneg_right hLen hB.le).trans_eq ?_
    unfold η
    field_simp
  have hD := mul_le_mul_of_nonneg_right (le_abs_self D) (show 0≤(n+1:ℝ) by positivity)
  unfold B at hExp
  nlinarith only [hExp,hD,Nat.cast_nonneg (α:=ℝ) n]

end NHBandPoisson
