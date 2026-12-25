module

public import NHBandPoisson.CrossoverBulkHaarContourIdentity
public import NHBandPoisson.CrossoverBulkContourCutoffComparison
public import NHBandPoisson.CrossoverBulkContourNormalization
public import NHBandPoisson.CrossoverBulkPositiveGramChart

/-! The original signed polar integral and the retained heat integral
have a vanishing difference after microscopic normalization. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix Set
open scoped BigOperators ENNReal Topology

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "T[" k "]" => FlagLowerEntry (k+1)→ℂ
local notation "P[" k "," l "]" => Fin l→HermitianMatrixCoordinates (k+1)
local notation "Y[" k "," l "]" => J[l]→ComplexUnitary F[k]
local notation "X[" k "," l "]" => P[k,l]×(T[k]×Y[k,l])

set_option maxHeartbeats 14000000 in
theorem exists_crossoverBulkIntegratedCutoff_le (k : ℕ)
    {δ H V B₀ Hρ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hH : 0<H)
    (hV : 0≤V) (hB₀ : 0≤B₀) (hHρ : 0≤Hρ) :
    ∃ qCut ρMax : ℝ,0<qCut ∧ 0<ρMax ∧
    ∀ rGram : ℝ,0<rGram →
    ∃ (b : ℕ) (r : ℝ),0<b ∧ 0<r ∧
    ∃ A B P Q R β c σ : ℝ,0<A ∧ 0<B ∧ 0<P ∧ 0<Q ∧ 0<R ∧ 0<β ∧ 0<c ∧ 0<σ ∧
    ∀ᶠ n : ℕ in atTop, ∀ {l : ℕ},3≤l+1 → b≤l+1 →
      Real.pi/(l+1:ℝ)≤r/4 → (l+1:ℝ)/(k+1+n:ℕ)≤H →
    ∀ (s : ℂ),δ≤1-‖s‖^2 → ∀ (d : F[k]→ℂ),‖d‖≤V → (Matrix.diagonal d).trace=0 →
    ∀ (ε e ρ : ℝ), 0<ε → 0≤e → e^2≤1-δ/2 → e≤‖s‖+V*ε →
      (((k+1)+n:ℕ):ℝ)*ε≤B₀ → (((k+1)+n:ℕ):ℝ)*(l+1:ℝ)*ε^2=1 →
      0≤ρ → ρ≤ρMax → V*ε≤ρ → (l+1:ℝ)*ρ≤Hρ → 16*(V*ε)^2≤δ/2 →
      (∀ i,‖s+(ε:ℂ)*d i‖≤e) →
    ∀ (AR : Set Y[k,l]) (qOut : ℝ),0<qOut → qOut≤qCut → MeasurableSet AR →
      (∀ Y, (∀ i,ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i)<qOut) → Y∈AR) →
      (∀ Y∈AR,∀ i,ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i)<qCut) →
      let W := k+1+n
      let N := W*(l+1)
      let w : ℝ := W
      let q := ‖s‖^2
      let p := Fintype.card ((F[k]×F[k])⊕(F[k]×F[k]))
      let j := Fintype.card (GinibreHermitianComponent (k+1))
      let h := Fintype.card (FlagLowerEntry (k+1))
      let Δ := (ginibreTangentFourierDeterminant l q : ℂ)^Fintype.card (F[k]×F[k])
      let K := (complexWishartDensityConstant (k+1) n)^(l+1)*
        (complexWishartDensityConstant (k+1) (N-(k+1)))⁻¹
      let pref := schurFlagReferenceVolumeFactor N (k+1)*(((W:ℝ)/Real.pi)^((k+1)*N)*K.toReal)*
        Real.exp (-(W:ℝ)*q*(k+1:ℝ)*(l+1:ℝ))
      let scale := (ginibreMicroscopicDividedScale (k+1) N:ℂ)
      let ν := Measure.pi (fun _ : J[l] ↦ complexUnitaryHaar F[k])
      let Ω := (volume : Measure P[k,l]).prod ((volume : Measure T[k]).prod ν)
      let z (i : F[k]) := s+(ε:ℂ)*d i
      let C₀ (t : T[k]) := schurFlagUpperOfSpectral (fun i ↦ (ε:ℂ)*d i) t
      let weight (x : X[k,l]) :=
        (crossoverSourcePositiveTranslatedHaarWeight w s (C₀ x.2.1) x.1).toReal
      let raw (x : X[k,l]) := (weight x:ℂ)*(crossoverBulkHaarOriginalRadialMark n z x.1 x.2.1 x.2.2/Δ)
      let bulk (x : P[k,l]) := crossoverSourcePositiveHaarChartBack x
      let gram (x : P[k,l]) := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout (bulk x)))
      let domain := (gram ⁻¹' ginibreGramIncrementChart k l rGram) ×ˢ ((univ : Set T[k]) ×ˢ AR)
      let ret := domain.indicator (fun x : X[k,l] ↦ (weight x:ℂ)*
        (crossoverBulkHaarPhysicalContourMark n s ε d Finset.univ ∅ x.1 x.2.1 x.2.2/Δ))
      ginibreFrameTrueTangentMeasure k l W 0 univ≠0 →
      ginibreFrameTrueTangentMeasure k l W 0 univ≠⊤ →
      Integrable raw Ω ∧ Integrable ret Ω ∧
      ‖(pref:ℂ)*Δ/scale‖ₑ*‖(∫ x,raw x ∂Ω)-(∫ x,ret x ∂Ω)‖ₑ ≤
        ENNReal.ofReal (2*A*w^(2*j+6*p+h)*Real.exp (B*Real.sqrt w)*
          ((1+P*w^(6*p)*Real.exp (-β*w))^(l+1)*
           (1+Q*w^(4*p)*Real.exp (-(c*qOut/8)*w))^(l+1)*
           (1+R*w^p*Real.exp (-σ*w))^(l+1)-1)) := by
  obtain ⟨qCut,ρMax,ηMax,hqCut,hρMax,hηMax,H⟩ :=
    exists_crossoverBulkIntegratedContourSector_le k hδ hδ₁ hH hV hB₀ hHρ
  refine ⟨qCut,ρMax,hqCut,hρMax,?_⟩
  intro rGram hrGram
  obtain ⟨η₁,hη₁,hGram⟩ := exists_ginibreFrameClippingBox_subset_tangentGramIncrementChart (k:=k) hrGram
  let η := min η₁ ηMax
  obtain ⟨ρPos,m,hρPos,hm,HChart,b,r,hb,hr,A,B,P,Q,R,β,c,σ,hA,hB,hP,hQ,hR,hβ,hc,hσ,H⟩ :=
    H η (lt_min hη₁ hηMax) (min_le_right _ _)
  refine ⟨b,r,hb,hr,A,B,P,Q,R,β,c,σ,hA,hB,hP,hQ,hR,hβ,hc,hσ,?_⟩
  filter_upwards [H,eventually_gt_atTop (0:ℕ)] with n hn hn₀ l hl hbl hπ hAsp
  intro s hs d hd hTr ε e ρ hε he heq he' hε₁ hε₂ hρ hρ' hρε hρL hV' hz
    AR qOut hqOut hqO hAR hCover hSupp
    W N w q p j h Δ K pref scale ν Ω z C₀ weight raw bulk gram domain ret hν₀ hν₁
  classical
  let D (y : P[k,l]) := crossoverSourcePositiveDefectCollarSet ρPos m y
  let cut (inside : Bool) := if inside then qCut else qOut
  let a (inside : Bool) (Y : Y[k,l]) :=
    crossoverCompactAngularDefectSet (cut inside) (ginibreRingAngularIncrement Y)
  let G (A : Finset J[l]) := Finset.univ \ crossoverCompactDamagedPairSet A
  have hG : G ∅=Finset.univ := by simp [G,crossoverCompactDamagedPairSet,crossoverPositiveRegularEdges]
  let S (A R₀ : Finset J[l]) (x : X[k,l]) := (weight x:ℂ)*
    (crossoverBulkHaarPhysicalContourMark n s ε d (G A) R₀ x.1 x.2.1 x.2.2/Δ)
  have hret : ret=domain.indicator (S ∅ ∅) := by unfold ret S; rw [hG]
  have hDC (y : P[k,l]) (hy : D y=∅) : gram y∈ginibreGramIncrementChart k l rGram := by
    apply hGram l
    have hRead := crossoverSourcePositiveHaarChartBack_rightInverse (k:=k+1) y
    have h := HChart l (bulk y) (by simpa only [bulk,hRead] using hy)
    exact fun i p ↦ (h i p).trans (min_le_left _ _)
  have hCheck (u : Bool) (Y : Y[k,l]) : a u Y=∅ ↔
      ∀ i,ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i)<cut u := by
    simp only [a,crossoverCompactAngularDefectSet,Finset.filter_eq_empty_iff,
      Finset.mem_univ,true_implies,not_le]
  have hDomain : MeasurableSet domain := by
    have hAnchor : Measurable (anchoredConeField (k:=k+1) (n:=l)) := by
      apply measurable_pi_iff.mpr
      intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact measurable_const
      · exact (continuous_hermitianMatrixOfCoordinates (k+1)).measurable.comp (measurable_pi_apply j)
    have hGram : Measurable gram := measurable_ginibreNormalizeSchurMassField.comp
      (hAnchor.comp (measurable_ginibreFrameClosedAnchoredReadout.comp measurable_crossoverSourcePositiveHaarChartBack))
    exact (hGram (measurableSet_ginibreGramIncrementChart rGram)).prod (MeasurableSet.univ.prod hAR)
  have hcut₀ (u : Bool) : 0<cut u := by cases u <;> assumption
  have hcut₁ (u : Bool) : cut u≤qCut := by
    cases u
    · exact hqO
    · exact le_rfl
  have hcut₂ (u : Bool) : qOut≤cut u := by
    cases u
    · exact le_rfl
    · exact hqO
  have H (u : Bool) (P₀ A₀ R₀ : Finset J[l]) (hR₀ : R₀⊆G A₀) :=
    hn hl hbl hπ hAsp s hs d hd hTr ε e ρ hε he heq he' hε₁ hε₂ hρ hρ' hρε hρL hV' hz
      P₀ A₀ R₀ (cut u) (hcut₀ u) (hcut₁ u) hR₀
  have hWeight : Measurable weight := ((measurable_crossoverBulkPositiveSchurWeight (k:=k) (l:=l)
    W s (fun i ↦ (ε:ℂ)*d i)).comp (measurable_fst.prodMk
      (measurable_fst.comp measurable_snd))).ennreal_toReal
  have hRaw : Measurable raw := (Complex.measurable_ofReal.comp hWeight).mul
    ((measurable_crossoverBulkHaarOriginalRadialMark n z).div_const Δ)
  have hS (A₀ R₀ : Finset J[l]) : Measurable (S A₀ R₀) := (Complex.measurable_ofReal.comp hWeight).mul
    ((measurable_crossoverBulkHaarPhysicalContourMark n s ε d (G A₀) R₀).div_const Δ)
  have hExpand (u : Bool) (x : X[k,l]) :
      raw x=∑ R₀∈(G (a u x.2.2)).powerset,S (a u x.2.2) R₀ x := by
    have hUnit := (H u (D x.1) (a u x.2.2) ∅ (Finset.empty_subset _)).1 x.1 rfl x.2.2 rfl
    unfold raw
    rw [crossoverBulkHaarOriginalRadialMark_eq_contourSum hl n s ε hε.ne' d x.1 x.2.1 x.2.2 _ hUnit he hz,
      Finset.sum_div,Finset.mul_sum]
  let κ := ‖(pref:ℂ)*Δ/scale‖ₑ
  let S₀ := ginibreWishartTiltMass w (k+1) n^(l+1)*ENNReal.ofReal (Real.exp (w*(k+1:ℝ)*q*(l+1:ℝ)))
  let Z := ginibreFrameTangentFreePartition (k+1) l q w
  let U := ENNReal.ofReal (ginibreAngularGaussianVolume (k+1) l q w)
  let N₀ := ENNReal.ofReal (((l+1:ℝ)*w)/Real.pi)^h
  have hN₀ : N₀≠0 := by unfold N₀; positivity
  have hN₀T : N₀≠⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hQδ : q≤1-δ := by dsimp [q]; linarith only [hs]
  have hNorm : κ*(S₀*Z*U)=N₀ := by
    have h := enorm_crossoverBulkContourCoareaFactor_mul_volumes k l n hn₀ hν₀ hν₁ (sq_nonneg ‖s‖) hδ hδ₁ hQδ
    change κ*(S₀*Z*U)=ENNReal.ofReal ((N:ℝ)/Real.pi)^_ at h
    have hN : (N:ℝ)=(l+1:ℝ)*w := by unfold N; push_cast; ring
    rw [hN] at h
    exact h
  have hκ : κ≠0 := by intro hz; rw [hz,zero_mul] at hNorm; exact hN₀ hNorm.symm
  let A₁ := A*w^(2*j+6*p+h)*Real.exp (B*Real.sqrt w)
  let x := P*w^(6*p)*Real.exp (-β*w)
  let y := Q*w^(4*p)*Real.exp (-(c*qOut/8)*w)
  let z₀ := R*w^p*Real.exp (-σ*w)
  let mass (P₀ A₀ R₀ : Finset J[l]) := ENNReal.ofReal (A₁*x^P₀.card*y^A₀.card*z₀^R₀.card)
  have hMass (u : Bool) (P₀ A₀ R₀ : Finset J[l]) (hR₀ : R₀⊆G A₀) :
      κ*(∫⁻ x in {x | D x=P₀},∫⁻ t : T[k],∫⁻ Y in {Y | a u Y=A₀},
        ‖S A₀ R₀ (x,(t,Y))‖ₑ ∂ν)≤mass P₀ A₀ R₀ := by
    have hh := (H u P₀ A₀ R₀ hR₀).2
    have hCut : qOut≤cut u := hcut₂ u
    have hw : 0<w := by unfold w W; positivity
    have hy : Q*w^(4*p)*Real.exp (-(c*cut u/8)*w)≤y := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCut hc.le)
        (show 0≤w/8 by positivity)
      nlinarith only [hh]
    have hCast (v : X[k,l]) : ‖(weight v:ℂ)‖ₑ =
        crossoverSourcePositiveTranslatedHaarWeight w s (C₀ v.2.1) v.1 := by
      rw [← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    have hPoint (v : X[k,l]) : ‖S A₀ R₀ v‖ₑ=
        crossoverSourcePositiveTranslatedHaarWeight w s (C₀ v.2.1) v.1 *
          ‖crossoverBulkHaarPhysicalContourMark n s ε d (G A₀) R₀ v.1 v.2.1 v.2.2/Δ‖ₑ := by
      unfold S
      rw [enorm_mul,hCast]
    simp_rw [hPoint]
    have hBound : _ ≤ S₀*Z*U*mass P₀ A₀ R₀ := hh.trans
      (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by
        unfold A₁ x z₀
        gcongr)))
    have h := mul_le_mul' (a:=κ) le_rfl hBound
    rw [← mul_assoc κ (S₀*Z*U),hNorm,← mul_assoc κ N₀,mul_comm κ N₀,mul_assoc N₀ κ] at h
    have h' := mul_le_mul' (a:=N₀⁻¹) le_rfl h
    simpa only [← mul_assoc,ENNReal.inv_mul_cancel hN₀ hN₀T,one_mul] using h'
  have hCompare := enorm_integral_sub_le_contour_defect_masses (volume : Measure P[k,l])
    (volume : Measure T[k]) ν D a G
    (fun p ↦ measurableSet_crossoverSourcePositiveDefectCollarSector ρPos m p)
    (fun u a ↦ measurableSet_crossoverBulkAngularHeightSector a (cut u))
    domain hDomain
    (fun v hv ↦ by
      by_contra h
      push Not at h
      apply hv
      exact ⟨hDC _ h.1,mem_univ _,hCover _ ((hCheck false _).mp h.2)⟩)
    (fun v hv ↦ (hCheck true _).mpr (hSupp _ hv.2.2))
    raw hRaw S hS hExpand κ hκ mass (fun _ _ _ ↦ ENNReal.ofReal_ne_top) hMass
  rw [← hret] at hCompare
  -- The signed comparison provides both integrability and the nonempty defect bound.
  refine ⟨hCompare.1,hCompare.2.1,hCompare.2.2.trans_eq ?_⟩
  have hx : 0≤x := by unfold x; positivity
  have hy : 0≤y := by unfold y; positivity
  have hz₀ : 0≤z₀ := by unfold z₀; positivity
  have hA₁ : 0≤A₁ := by unfold A₁; positivity
  let u (P₀ A₀ R₀ : Finset J[l]) :=
    if P₀=∅ ∧ A₀=∅ ∧ R₀=∅ then 0 else A₁*(x^P₀.card*y^A₀.card*z₀^R₀.card)
  have hu (P₀ A₀ R₀ : Finset J[l]) : 0≤u P₀ A₀ R₀ := by unfold u; split_ifs <;> positivity
  have hEq (P₀ A₀ R₀ : Finset J[l]) :
      (if P₀=∅ ∧ A₀=∅ ∧ R₀=∅ then 0 else mass P₀ A₀ R₀) = ENNReal.ofReal (u P₀ A₀ R₀) := by
    unfold u
    split_ifs <;> simp [mass,mul_assoc]
  have hS₃ (P₀ A₀ : Finset J[l]) : (∑ R₀,ENNReal.ofReal (u P₀ A₀ R₀))=
      ENNReal.ofReal (∑ R₀,u P₀ A₀ R₀) := (ENNReal.ofReal_sum_of_nonneg fun r _ ↦ hu P₀ A₀ r).symm
  have hS₂ (P₀ : Finset J[l]) : (∑ A₀,ENNReal.ofReal (∑ R₀,u P₀ A₀ R₀))=
      ENNReal.ofReal (∑ A₀,∑ R₀,u P₀ A₀ R₀) :=
    (ENNReal.ofReal_sum_of_nonneg fun a _ ↦ Finset.sum_nonneg fun r _ ↦ hu P₀ a r).symm
  have hS₁ : (∑ P₀,ENNReal.ofReal (∑ A₀,∑ R₀,u P₀ A₀ R₀))=
      ENNReal.ofReal (∑ P₀,∑ A₀,∑ R₀,u P₀ A₀ R₀) :=
    (ENNReal.ofReal_sum_of_nonneg fun p _ ↦ Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun r _ ↦ hu p a r).symm
  simp only [hEq,hS₃,hS₂,hS₁]
  rw [show (2:ℝ≥0∞)=ENNReal.ofReal (2:ℝ) by norm_num,← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  have hProd := crossoverJointDefectSum_eq (l+1) (l+1) (l+1) x y z₀
  have hShift (P₀ A₀ R₀ : Finset J[l]) :
      u P₀ A₀ R₀ = A₁*(if P₀=∅ ∧ A₀=∅ ∧ R₀=∅ then 0 else x^P₀.card*y^A₀.card*z₀^R₀.card) := by
    unfold u
    split_ifs <;> simp
  simp only [hShift,← Finset.mul_sum,hProd]
  unfold A₁ x y z₀
  ring

end NHBandPoisson
