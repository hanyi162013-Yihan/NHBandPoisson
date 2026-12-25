module

public import NHBandPoisson.CrossoverArcCompanionDefectAngular
public import NHBandPoisson.CrossoverArcCompanionPinnedIntegral
public import NHBandPoisson.CrossoverTwoEnergyDefectAction

/-! The absolute spatial companion density before winding integration is
dominated by the centered retained actions and scalar damaged-site penalties.
The spatial pin can only decrease the bound. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)

def crossoverArcCompanionAbsoluteDensity (k : ℕ) (b y : J → ℝ) (a g : J → ℂ)
    (w gauge : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(k+1:ℝ)*periodicEnergy 0 b)*
    Real.exp (-crossoverArcSpatialBlockPinAction (1+k) a (crossoverArcPhysicalMassShares b))*
    ‖Complex.exp gauge‖^2*‖crossoverArcCompanionRadialJacobian b*
      ∫ x, crossoverArcCenteredCompanionRadialIntegrand k b y a g w x
        ∂Measure.pi (fun _ : J ↦ expMeasure (k+1:ℝ))‖)

def crossoverArcDefectSourceCost (k : ℕ) (a g : J → ℂ) (w : ℂ) (B Q C K r : ℝ) : ℝ :=
  let L := ((l+1:ℕ):ℝ)
  C*L*(Q+r^(k+1))+K*L*(‖w‖+4*B)+2*(k+1:ℝ)*(∑ i,‖a i+w*g i‖^2)

theorem crossoverArcSpatialBlockPinAction_physical_nonneg (W : ℕ) (a : J → ℂ) (b : J → ℝ) :
    0 ≤ crossoverArcSpatialBlockPinAction W a (crossoverArcPhysicalMassShares b) := by
  have hs (i : J) : 0 < crossoverArcPhysicalMassShares b i := by
    apply div_pos (Real.exp_pos _)
    exact Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
  exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (sq_nonneg _) (div_nonneg (hs i).le (crossoverRankOneAverageMass_pos hs i).le))

theorem norm_crossoverArcCompanionRadialJacobian_mul_integral (k : ℕ)
    (b y : J → ℝ) (a g : J → ℂ) (w : ℂ) :
    ‖crossoverArcCompanionRadialJacobian b*
      ∫ x, crossoverArcCenteredCompanionRadialIntegrand k b y a g w x
        ∂Measure.pi (fun _ : J ↦ expMeasure (k+1:ℝ))‖ =
      ((l+1:ℕ):ℝ)^2*‖(ginibreFlatAugmentedSiteEdge (l+1) 0).det‖*
        ‖crossoverArcCompanionNormalizedRadialIntegral k b y a g w‖ := by
  have hd := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l (0:ℂ)
    (δ:=1) zero_lt_one (by norm_num)).1.ne_zero
  unfold crossoverArcCompanionRadialJacobian crossoverArcCompanionNormalizedRadialIntegral
  simp only [norm_mul,norm_pow,norm_div,norm_crossoverNormalBorderSign,mul_one,
    Complex.norm_natCast]
  field_simp [norm_ne_zero_iff.mpr hd]

theorem exists_crossoverArcCompanionAbsoluteDensity_le :
    ∃ ε δ r A C₀ K C H c α : ℝ, 0<ε ∧ 0<δ ∧ 0<r ∧ r<1 ∧ 0<A ∧ 0<C₀ ∧
      0<K ∧ 0<C ∧ 1≤H ∧ 0<c ∧ c≤1 ∧ 0<α ∧ ∃ N : ℕ, ∀ k≥N, ∀ l : ℕ, 3≤l+1 →
      ∀ (ρ : ℝ), ρ≤ε → ∀ (D : Finset (Fin (l+1))) (x : Fin l → ℝ) (y : Fin (l+1) → ℝ)
        (a g : Fin (l+1) → ℂ) (w gauge : ℂ) (B Q : ℝ),
      let b := Fin.snoc (α:=fun _ ↦ ℝ) x (-∑ i,x i)
      let L := ((l+1:ℕ):ℝ)
      let W := (k+1:ℝ)
      let S := crossoverRegularScalarEdges D
      let F₀ := ginibreAdjacentSumOn S (finRotate (l+1)) (crossoverPositiveScalarRemainder 0 ∘ ginibreEuclideanClip ρ)
      let F₁ := ginibreAdjacentSumOn S (finRotate (l+1)) (crossoverCompactScalarRemainder 0 ∘ ginibreEuclideanClip ρ)
      let V₀ := crossoverRetainedScalarExponent 0 c W C (-W) D F₀ (fun i ↦ b i.val)
      let V₁ := crossoverRetainedScalarExponent 0 c W C W D F₁ (fun i ↦ y i.val)
      let d (t : ℝ) := -3*(α*W)*crossoverDefectPenalty t+C*|t|
      (∀ i∉D, |b i|≤ρ ∧ |y i|≤ρ) → (∀ i, |y i|≤Real.pi) → (∀ i, ‖g i‖≤1) →
      (∀ i, ‖a i‖≤B) → (∀ i, ‖a i+w*g i‖^2≤Q) → Q≤δ →
      crossoverArcCompanionAbsoluteDensity k b y a g w gauge ≤
        ENNReal.ofReal (A*L^2*‖(ginibreFlatAugmentedSiteEdge (l+1) 0).det‖*(H*L)^(6*D.card)*
          (crossoverRadialGammaConstant k W 0)^(l+1)*‖Complex.exp gauge‖^2*
          Real.exp (crossoverArcDefectSourceCost k a g w B Q C₀ K r))*
        ENNReal.ofReal (Real.exp (V₀+V₁+∑ i∈D,(d (b i)+d (y i)))) := by
  obtain ⟨ε₀,δ,r,A,C₀,H,K,c₀,hε,hδ,hr,hr',hA,hC₀,hH,hK,hc₀,N,hRad⟩ :=
    exists_norm_crossoverArcCompanionNormalizedRadialIntegral_le
  let c := min 1 (min c₀ (1/400))
  let α := min c₀ (1/400)/2
  let C := C₀+4
  have hmin : 0<min c₀ (1/400) := lt_min hc₀ (by norm_num)
  refine ⟨min ε₀ 1,δ,r,A,C₀,K,C,H,c,α,lt_min hε zero_lt_one,hδ,hr,hr',hA,hC₀,hK,
    by unfold C; positivity,hH,lt_min zero_lt_one hmin,min_le_left _ _,half_pos hmin,N,?_⟩
  intro k hk l hl ρ hρ D x y a g w gauge B Q b L W S F₀ F₁ V₀ V₁ d hGood hπ hg ha hq hQ
  let E := periodicEnergy 0 b
  let V := ∑ i,crossoverRankOneMixedAngularEnergy 0 c₀ D y i
  let Z := V₀+V₁+∑ i∈D,(d (b i)+d (y i))
  let T := crossoverArcDefectSourceCost k a g w B Q C₀ K r
  let G := (crossoverRadialGammaConstant k W 0)^(l+1)
  let F := ‖(ginibreFlatAugmentedSiteEdge (l+1) 0).det‖
  let M := A*(H*L)^(6*D.card)*G
  let U := C₀*crossoverArcDefectCutEnergy D b y (Q+r^(k+1))+4*(∑ i,|b i|)+
    K*L*(‖w‖+4*B)+2*W*(∑ i,‖a i+w*g i‖^2)-W*V
  have hW : 0<W := by unfold W; positivity
  have hG : 0≤G := by unfold G crossoverRadialGammaConstant W; positivity
  have hM : 0≤M := by unfold M L; positivity
  have hR : ‖crossoverArcCompanionNormalizedRadialIntegral k b y a g w‖ ≤ M*Real.exp U :=
    hRad k hk l hl D x y a g w B Q (fun i hi ↦
      ⟨(hGood i hi).1.trans (hρ.trans (min_le_left _ _)),(hGood i hi).2.trans (hρ.trans (min_le_left _ _))⟩)
      hπ hg ha hq hQ
  have hAct := crossoverRankOneTwoEnergyDefectAction_le (δ:=1) (q:=0) (q':=0)
    zero_lt_one le_rfl (by norm_num) hc₀ hW hC₀.le (hρ.trans (min_le_right _ _)) D b y hGood
  dsimp only at hAct
  rw [sum_crossoverScalarFrameStepEnergy] at hAct
  change -W*E-W*V+C₀*((∑ i∈D,|b i|)+(∑ i,(crossoverCutScalarIncrements D b i)^2)+
    (∑ i,(crossoverCutScalarIncrements D y i)^2))+4*(∑ i,|b i|) ≤ Z at hAct
  have hU : -W*E+U ≤ T+Z := by
    unfold U T crossoverArcDefectSourceCost crossoverArcDefectCutEnergy
    dsimp only
    change -W*E+(C₀*(_+_+_+L*(Q+r^(k+1)))+4*_+K*L*_+2*W*_-W*V) ≤
      C₀*L*(Q+r^(k+1))+K*L*_+2*W*_+Z
    linarith only [hAct]
  have hpin := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (crossoverArcSpatialBlockPinAction_physical_nonneg (1+k) a b))
  unfold crossoverArcCompanionAbsoluteDensity
  rw [norm_crossoverArcCompanionRadialJacobian_mul_integral,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change Real.exp (-W*E)*_*‖Complex.exp gauge‖^2*(L^2*F*_) ≤
    A*L^2*F*(H*L)^(6*D.card)*G*‖Complex.exp gauge‖^2*Real.exp T*Real.exp Z
  calc
    _ ≤ Real.exp (-W*E)*1*‖Complex.exp gauge‖^2*(L^2*F*(M*Real.exp U)) := by
      gcongr
    _ = L^2*F*M*‖Complex.exp gauge‖^2*Real.exp (-W*E+U) := by rw [Real.exp_add]; ring
    _ ≤ L^2*F*M*‖Complex.exp gauge‖^2*Real.exp (T+Z) := by gcongr
    _ = _ := by rw [Real.exp_add]; unfold M; ring

end NHBandPoisson
