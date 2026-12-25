module

public import NHBandPoisson.CrossoverPositiveDefectGaussianEnergy
public import NHBandPoisson.CrossoverPositiveDefectGreedyMoments

/-! The retained Gaussian law controls the greedy count, the disjoint
transfer budget for the physical Jacobian, and the frame energy
simultaneously. The moment grows only exponentially in the defect count. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Kronecker

namespace NHBandPoisson

def crossoverPositiveRetainedTransferMark {k n : ℕ} (m : ℕ) (τ p s u : ℝ)
    (x : Fin (n+1) → HermitianMatrixCoordinates (k+1)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (p*crossoverOpenFrameGreedyIntervalCount τ x+
    s*crossoverOpenFrameDisjointTransferLog (m+1) x+u*ginibreFrameFieldEnergy x))

theorem measurable_crossoverPositiveRetainedTransferMark {k n : ℕ} (m : ℕ) (τ p s u : ℝ) :
    Measurable (crossoverPositiveRetainedTransferMark (k:=k) (n:=n) m τ p s u) :=
  (Real.measurable_exp.comp
    (((((Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp
      (measurable_crossoverOpenFrameGreedyIntervalCount τ)).const_mul p).add
      ((measurable_crossoverOpenFrameDisjointTransferLog (m+1)).const_mul s)).add
        (measurable_ginibreFrameFieldEnergy.const_mul u))).ennreal_ofReal

private theorem lintegral_crossoverPositive_exp_three_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {F G H : X → ℝ} (hF : Measurable F) (hG : Measurable G) (hH : Measurable H)
    {a b c : ℝ≥0∞} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hA : (∫⁻ x, ENNReal.ofReal (Real.exp (2*F x)) ∂μ) ≤ a)
    (hB : (∫⁻ x, ENNReal.ofReal (Real.exp (4*G x)) ∂μ) ≤ b)
    (hC : (∫⁻ x, ENNReal.ofReal (Real.exp (4*H x)) ∂μ) ≤ c) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (F x+G x+H x)) ∂μ) ≤ a*(b*c) := by
  let L (f : X → ℝ) (x : X) := ENNReal.ofReal (Real.exp (f x))
  have hM (f : X → ℝ) (hf : Measurable f) : Measurable (L f) :=
    (Real.measurable_exp.comp hf).ennreal_ofReal
  have hAdd (f g : X → ℝ) (x : X) : L (fun y => f y+g y) x = L f x*L g x := by
    unfold L
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  have hSq (f : X → ℝ) (x : X) : (L f x)^2 = L (fun y => 2*f y) x := by
    unfold L
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
    rfl
  have hCS (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g) :
      (∫⁻ x, L (fun y => f y+g y) x ∂μ) ≤
        (∫⁻ x, L (fun y => 2*f y) x ∂μ)^(1/2:ℝ) *
          (∫⁻ x, L (fun y => 2*g y) x ∂μ)^(1/2:ℝ) := by
    have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      (hM f hf).aemeasurable (hM g hg).aemeasurable
    simpa only [hAdd,Pi.mul_apply,show (2:ℝ)=(2:ℕ) by norm_num,ENNReal.rpow_natCast,hSq] using hh
  have hB' : (∫⁻ x, L (fun y => 2*(G y+H y)) x ∂μ) ≤ b*c := by
    have h := hCS (fun y => 2*G y) (fun y => 2*H y) (hG.const_mul 2) (hH.const_mul 2)
    simp_rw [show ∀ x : X, 2*(G x+H x)=2*G x+2*H x by intros; ring,
      show ∀ x : X, 2*(2*G x)=4*G x by intros; ring,
      show ∀ x : X, 2*(2*H x)=4*H x by intros; ring] at h ⊢
    have hpow (a c : ℝ≥0∞) (h : a ≤ c) (hc : 1 ≤ c) : a^(1/2:ℝ) ≤ c :=
      (ENNReal.rpow_le_rpow h (by norm_num)).trans
        ((ENNReal.rpow_le_rpow_of_exponent_le hc (show (1/2:ℝ) ≤ 1 by norm_num)).trans_eq
          (ENNReal.rpow_one c))
    exact h.trans (mul_le_mul' (hpow _ _ hB hb) (hpow _ _ hC hc))
  have h := hCS F (fun y => G y+H y) hF (hG.add hH)
  simp only [← add_assoc] at h
  refine h.trans (mul_le_mul' ?_ ?_)
  · exact (ENNReal.rpow_le_rpow hA (by norm_num)).trans
      ((ENNReal.rpow_le_rpow_of_exponent_le ha (show (1/2:ℝ) ≤ 1 by norm_num)).trans_eq
        (ENNReal.rpow_one a))
  · exact (ENNReal.rpow_le_rpow hB' (by norm_num)).trans
      ((ENNReal.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le hb hc)
        (show (1/2:ℝ) ≤ 1 by norm_num)).trans_eq (ENNReal.rpow_one (b*c)))

set_option maxHeartbeats 4200000 in
theorem exists_crossoverPositiveRetainedTransferMark_fourth_le
    (k : ℕ) {δ c b : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hb : 0 ≤ b) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {p s u : ℝ}, 0 ≤ p → 0 ≤ s → 0 ≤ u →
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ A W₀ : ℝ, 0 ≤ A ∧ 0 < W₀ ∧
      ∀ {n : ℕ} {q W : ℝ}, 0 ≤ q → q ≤ 1-δ → W₀ ≤ W → (n+1:ℝ)/W ≤ b →
        ∀ (D : Finset (Fin (n+1))),
      let P := crossoverPositiveDefectPrecision k q c D
      let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (n+1) × GinibreHermitianComponent (k+1)))
        ((2*W)⁻¹ • P⁻¹)
      (∫⁻ x, (crossoverPositiveRetainedTransferMark D.card τ p s u
        (crossoverOpenFrameGaussianField (crossoverRetainedSiteProjection D x)))^4 ∂μ) ≤
          C*ENNReal.ofReal (Real.exp (A*D.card)) := by
  obtain ⟨τ,hτ,HG⟩ := exists_lintegral_exp_crossoverPositiveDefectGaussianGreedyCount_le k
    hδ hδ₁ hc hc₁ hb
  obtain ⟨A,B,hA,hB,HT⟩ := exists_lintegral_exp_crossoverOpenFrameGaussianTransfer_le (k+1)
  refine ⟨τ,hτ,?_⟩
  intro p s u hp hs hu
  obtain ⟨C₀,hC₀,HC⟩ := HG (8*p) (by positivity)
  let a := min (δ/9) c
  have ha : 0 < a := lt_min (by positivity) hc
  let A₀ := A*(16*s)*Real.sqrt (b/a)
  let B₀ := B*(16*s)^2*(b/a)
  let E₀ := (Fintype.card (GinibreHermitianComponent (k+1)):ℝ)*(16*u/a)*b
  have hA₀ : 0 ≤ A₀ := by unfold A₀; positivity
  have hB₀ : 0 ≤ B₀ := by unfold B₀; positivity
  have hE₀ : 0 ≤ E₀ := by unfold E₀; positivity
  let C := max 1 C₀*ENNReal.ofReal (Real.exp (A₀+B₀+E₀))
  let W₀ := 1+32*u/a
  have hW₀ : 0 < W₀ := by unfold W₀; positivity
  refine ⟨C,ENNReal.mul_ne_top (max_lt (by simp) (lt_top_iff_ne_top.mpr hC₀)).ne
    ENNReal.ofReal_ne_top,A₀,W₀,hA₀,hW₀,?_⟩
  intro n q W hq hBulk hWidth hRatio D P μ
  let J := Fin (n+1)
  let K := GinibreHermitianComponent (k+1)
  let V := EuclideanSpace ℝ (J × K)
  let v : ℝ≥0 := ⟨(a*W)⁻¹,by positivity [hW₀.trans_le hWidth]⟩
  let S := (2*W)⁻¹ • (crossoverDefectPrecision q c D)⁻¹
  let M (x : V) := crossoverOpenFrameGaussianField (crossoverRetainedSiteProjection D x)
  let f (x : V) := 4*p*crossoverOpenFrameGreedyIntervalCount τ (M x)
  let g (x : V) := 4*s*crossoverOpenFrameDisjointTransferLog (D.card+1) (M x)
  let h (x : V) := 4*u*ginibreFrameFieldEnergy (M x)
  have hW : 0 < W := hW₀.trans_le hWidth
  have hv : 0 < v := inv_pos.mpr (mul_pos ha hW)
  have hnv : ((n+1:ℕ):ℝ)*(v:ℝ) ≤ b/a := by
    push_cast
    calc
      _ = (((n:ℝ)+1)/W)/a := by change ((n:ℝ)+1)*(a*W)⁻¹ = _; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hRatio ha.le
  have hM : Measurable M := measurable_crossoverOpenFrameGaussianField.comp
    (crossoverRetainedSiteProjection D).continuous.measurable
  have hf : Measurable f := (((Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp
    ((measurable_crossoverOpenFrameGreedyIntervalCount τ).comp hM))).const_mul _
  have hg : Measurable g := ((measurable_crossoverOpenFrameDisjointTransferLog _).comp hM).const_mul _
  have hh : Measurable h := (measurable_ginibreFrameFieldEnergy.comp hM).const_mul _
  have hF : (∫⁻ x, ENNReal.ofReal (Real.exp (2*f x)) ∂μ) ≤ max 1 C₀ := by
    simp only [f,← mul_assoc,show (2:ℝ)*4=8 by norm_num]
    exact (HC (Nat.succ_pos _) hq hBulk hW (by simpa only [Nat.cast_succ] using hRatio) D).trans
      (le_max_right _ _)
  have hG : (∫⁻ x, ENNReal.ofReal (Real.exp (4*g x)) ∂μ) ≤
      ENNReal.ofReal (Real.exp (A₀*(D.card+1)+B₀)) := by
    obtain ⟨hS,hCov⟩ := crossoverDefectPrecision_shifted_covariance_bounds hq hδ hδ₁ hBulk hc hc₁ hW
      (d:=0) (by positivity : 0 ≤ min (δ/9) c/2) D
    simp only [zero_smul,sub_zero] at hS hCov
    have hPR := crossoverRetainedSiteCovariance_bounds D hS.posSemidef hCov v.coe_nonneg
    have hProj := measurePreserving_crossoverRetainedSiteProjection (U:=K) D hS.posSemidef
    have hμ : μ = multivariateGaussian (0:V) (S ⊗ₖ (1:Matrix K K ℝ)) := by
      unfold μ P
      rw [crossoverPositiveDefectCovariance_eq_tensor]
    let L (x : V) := ENNReal.ofReal (Real.exp (16*s*crossoverOpenFrameDisjointTransferLog (D.card+1)
      (crossoverOpenFrameGaussianField x)))
    have hL : Measurable L := (Real.measurable_exp.comp
      (((measurable_crossoverOpenFrameDisjointTransferLog _).comp
        measurable_crossoverOpenFrameGaussianField).const_mul _)).ennreal_ofReal
    have hEq (x : V) : ENNReal.ofReal (Real.exp (4*g x)) =
        L (crossoverRetainedSiteProjection D x) := by
      unfold g L M
      rw [← mul_assoc,← mul_assoc,show (4:ℝ)*4=16 by norm_num]
    simp_rw [hEq]
    rw [hμ,← lintegral_map hL hProj.measurable,hProj.map_eq]
    refine (HT (Nat.succ_pos n) hv hPR.1 hPR.2 (D.card+1) (show 0 ≤ 16*s by positivity)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnv)
      (show 0 ≤ A*(16*s)*((D.card+1:ℕ):ℝ) by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hnv (show 0 ≤ B*(16*s)^2 by positivity)
    unfold A₀ B₀
    rw [Nat.cast_succ] at h₁
    rw [Nat.cast_succ]
    linarith only [h₁,h₂,show A*(16*s)*(D.card+1)*Real.sqrt (b/a) =
      A*(16*s)*Real.sqrt (b/a)*(D.card+1) by ring]
  have hH : (∫⁻ x, ENNReal.ofReal (Real.exp (4*h x)) ∂μ) ≤ ENNReal.ofReal (Real.exp E₀) := by
    have hA := posDef_crossoverPositiveDefectPrecision k hq hδ hδ₁ hBulk hc hc₁ D
    have hw : 2*(16*u) ≤ a*W := by
      have h := mul_le_mul_of_nonneg_left hWidth ha.le
      have he : a*W₀ = a+32*u := by unfold W₀; field_simp
      linarith only [h,he,ha]
    have hEnergy := lintegral_crossoverGaussian_exp_coordinateEnergy_le
      hA ha (show 0 ≤ 16*u by positivity) hW hw
      (crossoverPositiveDefectPrecision_lower k hq hδ hδ₁ hBulk hc₁ D)
    have hPoint (x : V) : ENNReal.ofReal (Real.exp (4*h x)) ≤
        ENNReal.ofReal (Real.exp ((16*u)*∑ i, (x i)^2)) := by
      unfold h M
      rw [← mul_assoc,← mul_assoc,show (4:ℝ)*4=16 by norm_num]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (ginibreFrameFieldEnergy_retainedSiteProjection_le D x) (by positivity)))
    refine (lintegral_mono hPoint).trans (hEnergy.trans ?_)
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_succ]
    unfold E₀
    exact (show ((n+1:ℝ)*Fintype.card K)*(16*u/a)/W =
      Fintype.card K*(16*u/a)*((n+1:ℝ)/W) by ring).le.trans
      (mul_le_mul_of_nonneg_left hRatio (by positivity))
  have heB : (1:ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (A₀*(D.card+1)+B₀)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (by positivity))
  have heE : (1:ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp E₀) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr hE₀)
  have hCauchy := lintegral_crossoverPositive_exp_three_le μ hf hg hh
    (le_max_left _ _) heB heE hF hG hH
  have hPower (x : V) : (crossoverPositiveRetainedTransferMark D.card τ p s u (M x))^4 =
      ENNReal.ofReal (Real.exp (f x+g x+h x)) := by
    unfold crossoverPositiveRetainedTransferMark f g h
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
    push_cast
    congr 2
    ring
  change (∫⁻ x, (crossoverPositiveRetainedTransferMark D.card τ p s u (M x))^4 ∂μ) ≤ _
  simp_rw [hPower]
  refine hCauchy.trans_eq ?_
  unfold C
  rw [mul_assoc (max 1 C₀)]
  apply congrArg (fun z => max 1 C₀*z)
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg (A₀*(D.card+1)+B₀)),
    ← ENNReal.ofReal_mul (Real.exp_nonneg (A₀+B₀+E₀)),← Real.exp_add,← Real.exp_add]
  congr 2
  ring

end NHBandPoisson
