module

public import NHBandPoisson.CrossoverBulkPhysicalContourSector
public import NHBandPoisson.CrossoverBulkPositiveStrictSector
public import NHBandPoisson.CrossoverBulkAngularSectorWidth
public import NHBandPoisson.CrossoverPositiveDefectClosingSite
public import NHBandPoisson.CrossoverSpatialCompactPinComparison
public import NHBandPoisson.GinibreRetainedMicroscopicParameters

/-! One signed radial contour sector, integrated over the original
positive Haar, strict Schur, and compact Haar variables. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology BigOperators ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "K[" k "]" => GinibreHermitianComponent (k+1)
local notation "U[" k "," l "]" => J[l]→ComplexUnitary F[k]
local notation "X[" k "," l "]" => K[k]→RingIncrements (l+1)
local notation "Y[" k "," l "]" => Fin l→HermitianMatrixCoordinates (k+1)
local notation "S[" k "]" => FlagLowerEntry (k+1)→ℂ

def crossoverBulkHaarPhysicalContourMark {k l : ℕ} (n : ℕ) (s : ℂ)
    (ε : ℝ) (d : F[k]→ℂ) (g R₀ : Finset J[l]) (y : Y[k,l]) (t : S[k]) (Y : U[k,l]) : ℂ :=
  let z (i : F[k]) := s+(ε:ℂ)*d i
  let x := crossoverSourcePositiveHaarChartBack y
  let C := schurFlagUpperOfSpectral (fun i ↦ (ε:ℂ)*d i) t
  crossoverBulkMixedContourSector (k+1+n:ℕ) n z Y g R₀
    (fun R ↦ ginibreRingSpatialSpecialRadialFactor z
      (fun _ ↦ s • (1:M[k])+(ε:ℂ) • ((ε:ℂ)⁻¹ • C)) 0 ε
      (crossoverSpatialPhysicalAmplitudeFrame x) (crossoverSpatialPhysicalComplement x) R Y)

set_option maxHeartbeats 9000000 in
theorem exists_crossoverBulkIntegratedContourSector_le (k : ℕ)
    {δ H V B₀ Hρ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hH : 0<H)
    (hV : 0≤V) (hB₀ : 0≤B₀) (hHρ : 0≤Hρ) :
    ∃ qCut ρMax ηMax : ℝ,0<qCut ∧ 0<ρMax ∧ 0<ηMax ∧
    ∀ η : ℝ,0<η → η≤ηMax →
    ∃ (ρPos : ℝ) (m : ℕ),0<ρPos ∧ 0<m ∧
    (∀ l (x : X[k,l]), crossoverSourcePositiveDefectCollarSet ρPos m
        (crossoverSourcePositiveHaarChart x)=∅ → x∈ginibreFrameClippingBox η) ∧
    ∃ (b : ℕ) (r : ℝ), 0<b ∧ 0<r ∧
    ∃ A B P Q R β c σ : ℝ,0<A ∧ 0<B ∧ 0<P ∧ 0<Q ∧ 0<R ∧ 0<β ∧ 0<c ∧ 0<σ ∧
    ∀ᶠ n : ℕ in atTop, ∀ {l : ℕ}, 3≤l+1 → b≤l+1 →
      Real.pi/(l+1:ℝ)≤r/4 → (l+1:ℝ)/(k+1+n:ℕ)≤H →
    ∀ (s : ℂ),δ≤1-‖s‖^2 → ∀ (d : F[k]→ℂ),‖d‖≤V → (Matrix.diagonal d).trace=0 →
    ∀ (ε e ρ : ℝ), 0<ε → 0≤e → e^2≤1-δ/2 → e≤‖s‖+V*ε →
      (((k+1)+n:ℕ):ℝ)*ε≤B₀ → (((k+1)+n:ℕ):ℝ)*(l+1:ℝ)*ε^2=1 →
      0≤ρ → ρ≤ρMax → V*ε≤ρ → (l+1:ℝ)*ρ≤Hρ → 16*(V*ε)^2≤δ/2 →
      (∀ i,‖s+(ε:ℂ)*d i‖≤e) →
    ∀ (D A₀ R₀ : Finset J[l]) (q' : ℝ),0<q' → q'≤qCut →
      R₀⊆Finset.univ \ crossoverCompactDamagedPairSet A₀ →
      let g := Finset.univ \ crossoverCompactDamagedPairSet A₀
      let w : ℝ := (k+1+n:ℕ)
      let q := ‖s‖^2
      let p := Fintype.card ((F[k]×F[k])⊕(F[k]×F[k]))
      let j := Fintype.card K[k]
      let h := Fintype.card (FlagLowerEntry (k+1))
      let Δ := (ginibreTangentFourierDeterminant l q : ℂ)^Fintype.card (F[k]×F[k])
      let S₀ := (ginibreWishartTiltMass w (k+1) n)^(l+1)*
        ENNReal.ofReal (Real.exp (w*(k+1:ℝ)*q*(l+1:ℝ)))
      let F := {y : Y[k,l] | crossoverSourcePositiveDefectCollarSet ρPos m y=D}
      let E := {Y : U[k,l] | crossoverCompactAngularDefectSet q' (ginibreRingAngularIncrement Y)=A₀}
      let μ := Measure.pi (fun _ : J[l] ↦ complexUnitaryHaar F[k])
      let Z := ginibreFrameTangentFreePartition (k+1) l q w
      let Ω := ENNReal.ofReal (ginibreAngularGaussianVolume (k+1) l q w)
      (∀ y∈F,∀ Y∈E,∀ i∈g,IsUnit (ginibreRingAngularLower Y i).det) ∧
      ENNReal.ofReal (((l+1:ℝ)*w)/Real.pi)^h *
        (∫⁻ y in F, ∫⁻ t : S[k], ∫⁻ Y in E,
          crossoverSourcePositiveTranslatedHaarWeight w s
              (schurFlagUpperOfSpectral (fun i ↦ (ε:ℂ)*d i) t) y *
            ‖crossoverBulkHaarPhysicalContourMark n s ε d g R₀ y t Y / Δ‖ₑ ∂μ) ≤
        S₀*Z*Ω*ENNReal.ofReal (A*w^(2*j+6*p+h)*Real.exp (B*Real.sqrt w)*
          (P*w^(6*p)*Real.exp (-β*w))^D.card*
          (Q*w^(4*p)*Real.exp (-(c*q'/8)*w))^A₀.card*
          (R*w^p*Real.exp (-σ*w))^R₀.card) := by
  obtain ⟨r,C,H₀,c,q₀,ρMax,G,σ,hr,hC,hH₀,hc,hcδ,hq₀,hρMax,hG,hσ,HPhys⟩ :=
    exists_crossoverBulkPhysicalContourSector_le k hδ hδ₁ hH hV hB₀ hHρ
  let j := Fintype.card K[k]
  let p := Fintype.card ((F[k]×F[k])⊕(F[k]×F[k]))
  let h := Fintype.card (FlagLowerEntry (k+1))
  obtain ⟨qAng,Aang,Bang,Wang,hqAng,hAang,hBang,hWang,HAng⟩ :=
    exists_crossoverBulkAngularHeightSector_fullWidth_le k (4*p) hδ hδ₁ hc hcδ hG hH
  let J := 1+Real.sqrt (j:ℝ)
  let ηMax := r/(8*J)
  have hJ : 0<J := by unfold J; positivity
  refine ⟨min q₀ qAng,ρMax,ηMax,lt_min hq₀ hqAng,hρMax,by unfold ηMax; positivity,?_⟩
  intro η hη hηMax
  obtain ⟨ρPos,m,θPos,τ,hρPos,hm,hθPos,hτ,HChart,HRet,HPos⟩ :=
    exists_crossoverBulkSourcePositive_determinant_sector_envelope k hδ hδ₁ hH (sq_nonneg V) hη
  let θ := θPos/(4*(2*(k+1:ℝ)*H+1))
  have hθ : 0<θ := by unfold θ; positivity
  have hθ' : 2*θ*(k+1:ℝ)*H/3≤θPos/2 := by
    have hden : 0<4*(2*(k+1:ℝ)*H+1) := by positivity
    have he := (div_mul_cancel₀ θPos hden.ne')
    change θ*(4*(2*(k+1:ℝ)*H+1))=θPos at he
    have hmul : 0≤θ*(k+1:ℝ)*H := by positivity
    nlinarith only [he,hθ,hmul]
  obtain ⟨b,hb,K,Aphys,Pang,Prad,hK,hAphys,hPang,hPrad,HBound⟩ := HPhys hτ.le hθ
  obtain ⟨Apos,B,P,β,hApos,hB,hP,hβ,HPosBound⟩ := HPos hK hC.le hH₀
  let Bdiag := (k+1:ℝ)*V^2
  let AStrict := Real.exp (θ*(2*(k+1:ℝ)*H*Bdiag))*(2*(H*(k+1:ℝ))/θPos)^h
  let A := Aphys*Aang*Apos*AStrict
  have hAStrict : 0<AStrict := by unfold AStrict; positivity
  refine ⟨ρPos,m,hρPos,hm,HChart,b,r,hb,hr,A,B,P,Bang*Pang,Prad,β,c,σ,
    by unfold A; positivity,hB,zero_lt_one.trans_le hP,by positivity,hPrad,hβ,hc,hσ,?_⟩
  have hWide : Tendsto (fun n : ℕ ↦ ((k+1+n:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n ↦ Nat.le_add_left n _) tendsto_id)
  filter_upwards [HBound,hWide.eventually HPosBound,tendsto_natCast_atTop_atTop.eventually_ge_atTop Wang,
    eventually_ge_atTop (k+1)] with n hBound hPos hWang' hn l hL hLb hπ hAspect
  intro s hs d hd hTrace ε e ρ hε he heq he' hε₁ hε₂ hρ hρMax' hρε hLρ hSmall hz
    D A₀ R₀ q' hq' hq'Cut hR₀ g w q p' j' h' Δ S₀ F E μ Z Ω
  classical
  have hw : 0<w := by unfold w; positivity
  have hAspect' := (div_le_iff₀ hw).mp hAspect
  have hSBound : w*(l+1:ℝ)*(V*ε)^2≤V^2 := by
    calc
      _ = (w*(l+1:ℝ)*ε^2)*V^2 := by ring
      _ ≤ V^2 := by rw [hε₂,one_mul]
  have hSq : q≤1-δ := by dsimp [q]; linarith only [hs]
  obtain ⟨GPos,hGPos,hMass,hDom⟩ := hPos l hL hAspect s hSq (V*ε)
    (mul_nonneg hV hε.le) hSmall hSBound D
  let read (y : Y[k,l]) := crossoverSourcePositiveHaarChartBack y
  let C₀ (t : S[k]) := schurFlagUpperOfSpectral (fun i ↦ (ε:ℂ)*d i) t
  let D₀ := Matrix.diagonal d
  let u (t : S[k]) (y : Y[k,l]) := crossoverSourcePositiveTranslatedHaarWeight w s (C₀ t) y
  let f (y : Y[k,l]) (t : S[k]) (Y : U[k,l]) :=
    crossoverBulkHaarPhysicalContourMark n s ε d g R₀ y t Y / Δ
  let E₀ := insert (Fin.last l) D
  let P₀ (y : Y[k,l]) := ENNReal.ofReal (‖(ginibreFramePhysicalJacobian (read y))^(k+1)‖*
    crossoverSpatialPositiveRetainedFactor (read y) E₀ τ K C H₀)
  let M₀ (y : Y[k,l]) (t : S[k]) :=
    ginibreRingSpatialResidualBySite (crossoverSpatialPhysicalAmplitudeFrame (read y))
      ((ε:ℂ)⁻¹ • C₀ t) D₀ 0 ε
  let v (y : Y[k,l]) (t : S[k]) := ENNReal.ofReal
    (Real.exp (θ*((l+1:ℝ)*ginibreComplexFrobeniusSq (M₀ y t))))
  let massA (Y : U[k,l]) := ENNReal.ofReal (crossoverBulkOrdinaryIntactAngularWeight
    (crossoverCompactDamagedPairSet A₀) n q c Y*Real.exp (G*∑ i,ginibreRingAngularGap Y i))
  let rA := ENNReal.ofReal ((Pang*w^(4*p))^A₀.card)
  let rR := ENNReal.ofReal ((Prad*w^p*Real.exp (-σ*w))^R₀.card)
  let Zang := ENNReal.ofReal (Aang*w^j*(Bang*Pang*w^(4*p)*Real.exp (-(c*q'/8)*w))^A₀.card)
  let Zpos := ENNReal.ofReal (Apos*w^(j+6*p)*Real.exp (B*Real.sqrt w)*
    (P*w^(6*p)*Real.exp (-β*w))^D.card)
  let Zstrict := ENNReal.ofReal (AStrict*w^h)
  let N := ENNReal.ofReal (((l+1:ℝ)*w)/Real.pi)^h
  have hAng := HAng l n q (sq_nonneg _) hSq hL hn hWang' hAspect'
    A₀ q' Pang hq' (hq'Cut.trans (min_le_right _ _)) hPang
  have hCT (t : S[k]) : (C₀ t).trace=0 := by
    rw [trace_schurFlagUpperOfSpectral]
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.diagonal_apply_eq] at hTrace ⊢
    rw [← Finset.mul_sum,hTrace,mul_zero]
  have hCdet (t : S[k]) : ∃ z₀ : ℝ,0≤z₀ ∧
      ‖(s • (1:M[k])+C₀ t).det‖^2=z₀^Fintype.card F[k] ∧
      |z₀-‖s‖^2|≤16*(V*ε)^2 := by
    refine exists_crossoverSourcePositiveDeterminantalCenter_of_triangular s (C₀ t)
      (hCT t) ?_ (mul_nonneg hV hε.le) ?_
    · intro i j hij
      change j < i at hij
      rw [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_ne hij.ne',smul_zero,zero_add]
      exact schurFlagUpperOfSpectral_isUpperTriangular _ t hij
    · intro i
      unfold C₀
      rw [schurFlagUpperOfSpectral_diag,norm_mul,Complex.norm_real,Real.norm_of_nonneg hε.le,mul_comm ε]
      exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm d i).trans hd) hε.le
  have hD₀ : ginibreHilbertSchmidtSq D₀≤Bdiag := by
    unfold D₀ Bdiag
    rw [ginibreHilbertSchmidtSq_diagonal]
    calc
      _ ≤ ∑ _ : F[k], V^2 := Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm d i).trans hd) _
      _ = _ := by simp [nsmul_eq_mul,Nat.cast_succ]
  have hDom₀ : ∀ y∈F, ∀ t : S[k],
      u t y*ENNReal.ofReal (Real.exp (w*θPos*ginibreRingPhysicalSchurCost (read y) (C₀ t)))*P₀ y ≤ GPos y :=
    fun y hy t ↦ hDom y hy (C₀ t) (hCT t) (hCdet t)
  have hPosStrict := lintegral_crossoverBulkPositiveStrictSector_le hL hw hAspect hθPos hθ.le hθ'
    (show 0≤Bdiag by unfold Bdiag; positivity) hε₂ (fun i ↦ (ε:ℂ)*d i) D₀ hD₀
    s F (measurableSet_crossoverSourcePositiveDefectCollarSector ρPos m D) P₀ GPos hDom₀
  have hPosInt : N*(∫⁻ y in F,∫⁻ t : S[k],u t y*v y t*P₀ y) ≤ Zstrict*Zpos*Z := by
    refine hPosStrict.trans ?_
    have hMass' : (∫⁻ y in F,GPos y)≤Zpos*Z := (setLIntegral_le_lintegral _ _).trans hMass
    have hStrict : ENNReal.ofReal (Real.exp (θ*(2*(k+1:ℝ)*H*Bdiag))*
        (2*((l+1:ℝ)*(k+1:ℝ))/θPos)^h)≤Zstrict := by
      apply ENNReal.ofReal_le_ofReal
      unfold AStrict
      rw [mul_assoc (Real.exp _),← mul_pow]
      apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
      have hh := mul_le_mul_of_nonneg_right hAspect' (show 0≤2*(k+1:ℝ)/θPos by positivity)
      convert hh using 1 <;> ring
    exact (mul_le_mul' hStrict hMass').trans_eq (by rw [mul_assoc])
  have hPoint (y : Y[k,l]) (hy : y∈F) (t : S[k]) (Y : U[k,l]) (hY : Y∈E) :
      (∀ i∈g,IsUnit (ginibreRingAngularLower Y i).det) ∧
        ‖f y t Y‖ₑ ≤ (S₀*ENNReal.ofReal Aphys*rA*rR)*(P₀ y*v y t*massA Y) := by
    have hy' : crossoverSourcePositiveDefectCollarSet ρPos m (crossoverSourcePositiveHaarChart (read y))=D := by
      unfold read
      rw [crossoverSourcePositiveHaarChartBack_rightInverse]
      exact hy
    have hRet (i : J[l]) (hi : i∉E₀) :
        ginibreFrameCoordinateSize (ginibreFrameClosedTangentField (read y) i)≤r/8 := by
      have hComp := HRet l (read y) i (fun hh ↦ hi (Finset.mem_insert_of_mem (hy' ▸ hh)))
      refine (ginibreFrameCoordinateSize_le_components _ hη.le hComp).trans ?_
      change Real.sqrt (j:ℝ)*η≤r/8
      have hh : Real.sqrt (j:ℝ)≤J := by unfold J; linarith
      calc
        _ ≤ J*ηMax := mul_le_mul hh hηMax hη.le hJ.le
        _ = _ := by unfold ηMax; field_simp [hJ.ne']
    have hStep (i : J[l]) (hi : i∉A₀) :
        ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i)<q₀ := by
      apply lt_of_lt_of_le _ (hq'Cut.trans (min_le_left _ _))
      apply lt_of_not_ge
      intro hge
      apply hi
      have hMem : i∈crossoverCompactAngularDefectSet q' (ginibreRingAngularIncrement Y) := by
        simpa [crossoverCompactAngularDefectSet] using hge
      exact hY ▸ hMem
    have ⟨hUnit,hF⟩ := hBound hL hLb hπ hAspect (read y) E₀ hRet s hs d Y A₀ R₀ hd hTrace hStep
      ε e ρ hε.le he heq he' hε₁ hε₂.le hρ hρMax' hρε hLρ hz ((ε:ℂ)⁻¹ • C₀ t)
      (crossoverSpatialPhysicalComplement (read y)) (crossoverSpatialPhysicalComplement_grams (read y)).1
      (crossoverSpatialPhysicalComplement_grams (read y)).2 hR₀
    refine ⟨hUnit,hF.trans_eq ?_⟩
    rw [ENNReal.ofReal_mul (show 0≤‖(ginibreFramePhysicalJacobian (read y))^(k+1)‖*
      crossoverSpatialPositiveRetainedFactor (read y) E₀ τ K C H₀ by
        unfold crossoverSpatialPositiveRetainedFactor; positivity [zero_le_one.trans hH₀]),
      ENNReal.ofReal_mul (mul_nonneg hAphys.le (pow_nonneg (by positivity) _)),
      ENNReal.ofReal_mul hAphys.le]
    change S₀*(P₀ y*v y t)*massA Y*(ENNReal.ofReal Aphys*rA*rR) = _
    ac_rfl
  have hAngInt (y : Y[k,l]) (hy : y∈F) (t : S[k]) :
      (∫⁻ Y in E,u t y*‖f y t Y‖ₑ ∂μ) ≤
        (S₀*ENNReal.ofReal Aphys*rR*Zang*Ω)*(u t y*v y t*P₀ y) := by
    have hE : MeasurableSet E := measurableSet_crossoverBulkAngularHeightSector A₀ q'
    let K₁ := S₀*ENNReal.ofReal Aphys*rR*(u t y*v y t*P₀ y)
    have hUTop : u t y≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hSTop : S₀≠⊤ := by
      apply ENNReal.mul_ne_top _ ENNReal.ofReal_ne_top
      apply ENNReal.pow_ne_top
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (complexWishartDeterminantTiltMass_ne_top _ _)
    have hK₁ : K₁≠⊤ := ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hSTop ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hUTop ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
    calc
      _ ≤ ∫⁻ Y in E,K₁*(rA*massA Y) ∂μ := by
        apply setLIntegral_mono' hE
        intro Y hY
        exact (mul_le_mul' le_rfl (hPoint y hy t Y hY).2).trans_eq (by unfold K₁; ac_rfl)
      _ = K₁*(rA*(∫⁻ Y in E,massA Y ∂μ)) := by
        rw [lintegral_const_mul' _ _ hK₁,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ K₁*(Zang*Ω) := mul_le_mul' le_rfl hAng
      _ = _ := by unfold K₁; ac_rfl
  let common := S₀*ENNReal.ofReal Aphys*rR*Zang*Ω
  have hTop : common≠⊤ := by
    unfold common S₀
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (complexWishartDeterminantTiltMass_ne_top _ _))) ENNReal.ofReal_ne_top
  have hInt : (∫⁻ y in F,∫⁻ t : S[k], ∫⁻ Y in E,u t y*‖f y t Y‖ₑ ∂μ) ≤
      common*(∫⁻ y in F,∫⁻ t : S[k],u t y*v y t*P₀ y) := by
    rw [← lintegral_const_mul' _ _ hTop]
    refine setLIntegral_mono' (measurableSet_crossoverSourcePositiveDefectCollarSector ρPos m D) fun y hy ↦ ?_
    rw [← lintegral_const_mul' _ _ hTop]
    exact lintegral_mono (hAngInt y hy)
  refine ⟨fun y hy Y hY ↦ (hPoint y hy 0 Y hY).1,?_⟩
  refine (mul_le_mul' (a:=N) le_rfl hInt).trans ?_
  rw [mul_left_comm N common]
  refine (mul_le_mul' le_rfl hPosInt).trans_eq ?_
  unfold common
  calc
    _ = S₀*Z*Ω*(ENNReal.ofReal Aphys*rR*Zang*Zstrict*Zpos) := by ac_rfl
    _ = _ := by
      let rr := (Prad*w^p*Real.exp (-σ*w))^R₀.card
      let aa := Aang*w^j*(Bang*Pang*w^(4*p)*Real.exp (-(c*q'/8)*w))^A₀.card
      let ss := AStrict*w^h
      let pp := Apos*w^(j+6*p)*Real.exp (B*Real.sqrt w)*(P*w^(6*p)*Real.exp (-β*w))^D.card
      change S₀*Z*Ω*(ENNReal.ofReal Aphys*ENNReal.ofReal rr*ENNReal.ofReal aa*
        ENNReal.ofReal ss*ENNReal.ofReal pp) = _
      have hr₀ : 0≤rr := by unfold rr; positivity
      have ha₀ : 0≤aa := by unfold aa; positivity
      have hs₀ : 0≤ss := by unfold ss; positivity
      rw [← ENNReal.ofReal_mul hAphys.le,← ENNReal.ofReal_mul (mul_nonneg hAphys.le hr₀),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hAphys.le hr₀) ha₀),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg hAphys.le hr₀) ha₀) hs₀)]
      congr 2
      unfold A rr aa ss pp
      change _ = Aphys*Aang*Apos*AStrict*w^(2*j+6*p+h)*Real.exp (B*Real.sqrt w)*
        (P*w^(6*p)*Real.exp (-β*w))^D.card*
        (Bang*Pang*w^(4*p)*Real.exp (-(c*q'/8)*w))^A₀.card*
        (Prad*w^p*Real.exp (-σ*w))^R₀.card
      rw [show 2*j+6*p+h=j+(j+6*p)+h by omega,pow_add w (j+(j+6*p)) h,pow_add w j (j+6*p)]
      ring

end NHBandPoisson
