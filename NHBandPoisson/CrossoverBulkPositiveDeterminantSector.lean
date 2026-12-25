module

public import NHBandPoisson.CrossoverBulkPositiveMarkedEnvelope
public import NHBandPoisson.CrossoverBulkPositiveTerminalMark

/-! The translated positive Haar density carries the physical Jacobian
and the retained determinant factor on each collar sector. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Filter Set WithLp ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "P[" k "]" => Fin (k+1) × Fin (k+1)
local notation "K[" k "]" => GinibreHermitianComponent (k+1)
local notation "J[" n "]" => Fin (n+1)
local notation "X[" k "," n "]" => K[k] → RingIncrements (n+1)
local notation "Y[" k "," n "]" => Fin n → HermitianMatrixCoordinates (k+1)
local notation "V[" k "," n "]" => EuclideanSpace ℝ (J[n] × K[k])

set_option maxHeartbeats 9200000 in
theorem exists_crossoverBulkSourcePositive_determinant_sector_envelope (k : ℕ) {δ H S η : ℝ}
    (hδ : 0<δ) (hδ₁ : δ≤1) (hH : 0<H) (hS : 0≤S) (hη : 0<η) :
    ∃ (ρ : ℝ) (m : ℕ) (θ τ : ℝ), 0<ρ ∧ 0<m ∧ 0<θ ∧ 0<τ ∧
      (∀ n (x : X[k,n]), crossoverSourcePositiveDefectCollarSet ρ m (crossoverSourcePositiveHaarChart x)=∅ →
        x∈ginibreFrameClippingBox η) ∧
      (∀ n (x : X[k,n]) i, i∉crossoverSourcePositiveDefectCollarSet ρ m (crossoverSourcePositiveHaarChart x) →
        ∀ p, |ginibreHermitianTangentComponent (ginibreFrameClosedTangentField x i) p|≤η) ∧
      ∀ {K C H₀ : ℝ}, 0≤K → 0≤C → 1≤H₀ →
      ∃ A B P b : ℝ, 0<A ∧ 0<B ∧ 1≤P ∧ 0<b ∧
      ∀ᶠ W : ℝ in atTop, ∀ (n : ℕ), 3≤n+1 → (n+1:ℝ)/W≤H →
      ∀ (a : ℂ), ‖a‖^2≤1-δ → ∀ T : ℝ, 0≤T → 16*T^2≤δ/2 → W*(n+1:ℝ)*T^2≤S →
      ∀ (D : Finset J[n]),
      let E := insert (Fin.last n) D
      let p := 6*Fintype.card (P[k] ⊕ P[k])
      let L := Fintype.card K[k]
      let Q := ginibreFrameTangentFreePartition (k+1) n (‖a‖^2) W
      let F := {y : Y[k,n] | crossoverSourcePositiveDefectCollarSet ρ m y=D}
      ∃ g : Y[k,n]→ℝ≥0∞, Measurable g ∧
        (∫⁻ y,g y) ≤ ENNReal.ofReal (A*W^(L+p)*Real.exp (B*Real.sqrt W)*(P*W^p*Real.exp (-b*W))^D.card)*Q ∧
        ∀ y∈F, ∀ (Z : M[k]), Z.trace=0 →
          (∃ t : ℝ, 0≤t ∧ ‖(a • (1:M[k])+Z).det‖^2=t^Fintype.card (Fin (k+1)) ∧ |t-‖a‖^2|≤16*T^2) →
          let x := crossoverSourcePositiveHaarChartBack y
          crossoverSourcePositiveTranslatedHaarWeight W a Z y *
            ENNReal.ofReal (Real.exp (W*θ*ginibreRingPhysicalSchurCost x Z)) *
            ENNReal.ofReal (‖(ginibreFramePhysicalJacobian x)^(k+1)‖ *
              crossoverSpatialPositiveRetainedFactor x E τ K C H₀) ≤ g y := by
  obtain ⟨ρ,c,m,θ,A₁,B,P₁,b,hρ,hc,hc₁,hm,hθ,hA₁,hB,hP₁,hb,HChart,HRet,HPos⟩ :=
    exists_crossoverBulkSourcePositive_marked_relative_envelope_with_retained k hδ hδ₁ hH hS hη
  obtain ⟨τ,hτ,HMark⟩ := exists_crossoverPositiveRetainedTransferMark_fourth_le
    k hδ hδ₁ hc hc₁ hH.le
  refine ⟨ρ,m,θ,τ,hρ,hm,hθ,hτ,HChart,HRet,?_⟩
  intro K C H₀ hK hC hH₀
  obtain ⟨J₀,P₀,C₀,s,hJ₀,hP₀,hC₀,hs,HFactor⟩ :=
    exists_crossoverBulkPositiveRetainedFactor_mul_jacobian_le k hK hC hH₀ hH
  obtain ⟨M₀,hM₀,N,W₀,hN,hW₀,HMom⟩ := HMark hK hs hC
  let M₁ := max 1 M₀
  have hM₁ : 1≤M₁ := le_max_left _ _
  have hMtop : M₁≠⊤ := (max_lt (by simp) (lt_top_iff_ne_top.mpr hM₀)).ne
  have hMpos : 0<M₁.toReal :=
    ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hM₁)) hMtop
  let P₂ := max 1 P₀
  have hP₂ : 1≤P₂ := le_max_left _ _
  let A := J₀*P₂*M₁.toReal*Real.exp N*A₁
  let P := P₂*Real.exp N*P₁
  have hA : 0<A := by unfold A; positivity [zero_lt_one.trans_le hP₂]
  have hP : 1≤P := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hP₂ (Real.one_le_exp_iff.mpr hN)) hP₁
  refine ⟨A,B,P,b,hA,hB,hP,hb,?_⟩
  filter_upwards [HPos,eventually_ge_atTop W₀,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (64*C₀/δ)] with W HW hWidth hW₁ hCost
  intro n hn hAspect a ha T hT hTa hTa' D E p L Q F
  have hW : 0<W := zero_lt_one.trans_le hW₁
  have hC₀W : C₀≤(δ/64)*W := by
    have h := (div_le_iff₀ hδ).mp hCost
    linarith only [h]
  let M (x : V[k,n]) := crossoverPositiveRetainedTransferMark E.card τ K s C
    (crossoverOpenFrameGaussianField x)
  have hM : Measurable M := (measurable_crossoverPositiveRetainedTransferMark _ _ _ _ _).comp
    measurable_crossoverOpenFrameGaussianField
  let M₂ := M₁*ENNReal.ofReal (Real.exp (N*((D.card:ℝ)+1)))
  have hM₂ : 1≤M₂ := one_le_mul_of_one_le_of_one_le hM₁ (by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (by positivity)))
  have hM₂Top : M₂≠⊤ := ENNReal.mul_ne_top hMtop ENNReal.ofReal_ne_top
  have hE : E.card≤D.card+1 := Finset.card_insert_le _ _
  let mask (x : V[k,n]) := toLp 2 (crossoverPositiveDefectZeroExtend E (fun i j ↦ x (i.val,j)))
  have hmask (x : V[k,n]) : mask x=crossoverRetainedSiteProjection E x := by
    ext ⟨i,j⟩
    rw [crossoverRetainedSiteProjection_apply]
    by_cases hi : i∈E <;> simp [mask,crossoverPositiveDefectZeroExtend,hi]
  have hmom := HMom (sq_nonneg ‖a‖) ha hWidth hAspect E
  have hMoment : (∫⁻ x, (M (mask x))^4 ∂multivariateGaussian (0 : V[k,n])
      ((2*W)⁻¹ • (crossoverPositiveDefectPrecision k (‖a‖^2) c E)⁻¹)) ≤ M₂^4 := by
    simp_rw [hmask]
    refine hmom.trans (le_trans (b:=M₂) ?_ ?_)
    · apply mul_le_mul' (le_max_right _ _)
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by exact_mod_cast hE) hN))
    · calc
        M₂ = M₂*1 := (mul_one _).symm
        _ ≤ M₂*M₂^3 := mul_le_mul' le_rfl (one_le_pow₀ hM₂)
        _ = M₂^4 := (pow_succ' M₂ 3).symm
  obtain ⟨g,hg,hgInt,hgPoint⟩ := HW n hn (by simpa only [Nat.cast_succ] using hAspect) a ha T hT hTa hTa' D M hM M₂
    (ne_of_gt (zero_lt_one.trans_le hM₂)) hM₂Top hMoment
  have H := HFactor hW₁ ((div_le_iff₀ hW).mp hAspect)
  let J₁ := ENNReal.ofReal (J₀*(P₀*W^p)^E.card)
  have hJ₁ : J₁≠⊤ := ENNReal.ofReal_ne_top
  have hMread (y : Y[k,n]) :
      M (toLp 2 (crossoverPositiveDefectZeroExtend E (fun i ↦
        ginibreHermitianTangentComponent (ginibreFrameCloseCoordinates y i.val)))) =
        crossoverPositiveRetainedTransferMark E.card τ K s C
          (crossoverPositiveClippedCoordinates (ginibreFrameCloseCoordinates y) E) := by
    unfold M
    congr 1
    funext i
    by_cases hi : i∈E
    · simp only [crossoverPositiveClippedCoordinates,ite_eq_left hi,crossoverOpenFrameGaussianField]
      have hzero : ginibreHermitianTangentOfComponents (0 : K[k]→ℝ)=0 := by
        apply Prod.ext
        · rfl
        · funext j
          exact Complex.ext (zero_div _) (zero_div _)
      convert hzero using 2
      funext j
      simp [crossoverPositiveDefectZeroExtend,hi]
    · simp only [crossoverPositiveClippedCoordinates,ite_eq_right hi,crossoverOpenFrameGaussianField]
      convert ginibreHermitianTangentOfComponents_component (ginibreFrameCloseCoordinates y i) using 2
      funext j
      simp [crossoverPositiveDefectZeroExtend,hi]
  refine ⟨fun y ↦ J₁*g y,hg.const_mul _,?_,?_⟩
  · rw [lintegral_const_mul' _ _ hJ₁]
    refine (mul_le_mul' le_rfl hgInt).trans ?_
    have hBase : 1≤P₂*W^p := one_le_mul_of_one_le_of_one_le hP₂ (one_le_pow₀ hW₁)
    have hPoly : (P₀*W^p)^E.card≤(P₂*W^p)^(D.card+1) :=
      (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hW.le _)) _).trans
        (pow_le_pow_right₀ hBase hE)
    rw [← mul_assoc J₁]
    refine mul_le_mul' ?_ le_rfl
    change J₁*(M₂*ENNReal.ofReal (A₁*W^L*Real.exp (B*Real.sqrt W)*(P₁*Real.exp (-b*W))^D.card)) ≤ _
    have hJ : J₁≤ENNReal.ofReal (J₀*(P₂*W^p)^(D.card+1)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hPoly hJ₀.le)
    refine (mul_le_mul' hJ le_rfl).trans_eq ?_
    unfold M₂
    rw [← ENNReal.ofReal_toReal hMtop,← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold A P
    rw [pow_succ,show N*((D.card:ℝ)+1)=N+(D.card:ℝ)*N by ring,Real.exp_add,Real.exp_nat_mul,
      pow_add]
    simp only [mul_pow]
    ring
  · intro y hy Z hZ hdet
    let x := crossoverSourcePositiveHaarChartBack y
    let f := ginibreFrameCloseCoordinates y
    let C₁ := ∑ i∈E,crossoverPositiveDefectSiteCost (f i)
    let m₁ := crossoverPositiveRetainedTransferMark E.card τ K s C
      (crossoverPositiveClippedCoordinates f E)
    let w := crossoverSourcePositiveTranslatedHaarWeight W a Z y
    let u := W*θ*ginibreRingPhysicalSchurCost x Z
    have h₁ := H x D τ
    dsimp only at h₁
    rw [crossoverSourcePositiveHaarChartBack_closedTangentField] at h₁
    change ENNReal.ofReal (‖(ginibreFramePhysicalJacobian x)^(k+1)‖ *
      crossoverSpatialPositiveRetainedFactor x E τ K C H₀)≤
      J₁*ENNReal.ofReal (Real.exp (C₀*C₁))*m₁ at h₁
    have h₂ := hgPoint y hy Z hZ hdet
    dsimp only at h₂
    rw [hMread] at h₂
    change w*ENNReal.ofReal (Real.exp (u+(δ/64)*W*C₁))*m₁≤g y at h₂
    have hC₁ : 0≤C₁ := Finset.sum_nonneg fun _ _ ↦ crossoverPositiveDefectSiteCost_nonneg _
    refine (mul_le_mul' le_rfl h₁).trans ?_
    calc
      _ = J₁*(w*ENNReal.ofReal (Real.exp (u+C₀*C₁))*m₁) := by
        rw [Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
        unfold u w x
        ac_rfl
      _ ≤ _ := mul_le_mul' le_rfl ((mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_right hC₀W hC₁)))))
          le_rfl).trans h₂)

theorem exists_crossoverBulkSourcePositive_determinant_sector_le_with_retained (k : ℕ) {δ H S η : ℝ}
    (hδ : 0<δ) (hδ₁ : δ≤1) (hH : 0<H) (hS : 0≤S) (hη : 0<η) :
    ∃ (ρ : ℝ) (m : ℕ) (θ τ : ℝ), 0<ρ ∧ 0<m ∧ 0<θ ∧ 0<τ ∧
      (∀ n (x : X[k,n]), crossoverSourcePositiveDefectCollarSet ρ m (crossoverSourcePositiveHaarChart x)=∅ →
        x∈ginibreFrameClippingBox η) ∧
      (∀ n (x : X[k,n]) i, i∉crossoverSourcePositiveDefectCollarSet ρ m (crossoverSourcePositiveHaarChart x) →
        ∀ p, |ginibreHermitianTangentComponent (ginibreFrameClosedTangentField x i) p|≤η) ∧
      ∀ {K C H₀ : ℝ}, 0≤K → 0≤C → 1≤H₀ →
      ∃ A B P b : ℝ, 0<A ∧ 0<B ∧ 1≤P ∧ 0<b ∧
      ∀ᶠ W : ℝ in atTop, ∀ (n : ℕ), 3≤n+1 → (n+1:ℝ)/W≤H →
      ∀ (a : ℂ), ‖a‖^2≤1-δ → ∀ T : ℝ, 0≤T → 16*T^2≤δ/2 → W*(n+1:ℝ)*T^2≤S →
      ∀ (D : Finset J[n]) (Z : M[k]), Z.trace=0 →
      (∃ t : ℝ, 0≤t ∧ ‖(a • (1:M[k])+Z).det‖^2=t^Fintype.card (Fin (k+1)) ∧ |t-‖a‖^2|≤16*T^2) →
      let E := insert (Fin.last n) D
      let p := 6*Fintype.card (P[k] ⊕ P[k])
      let L := Fintype.card K[k]
      let Q := ginibreFrameTangentFreePartition (k+1) n (‖a‖^2) W
      let F := {y : Y[k,n] | crossoverSourcePositiveDefectCollarSet ρ m y=D}
      (∫⁻ y in F,
        let x := crossoverSourcePositiveHaarChartBack y
        crossoverSourcePositiveTranslatedHaarWeight W a Z y *
          ENNReal.ofReal (Real.exp (W*θ*ginibreRingPhysicalSchurCost x Z)) *
          ENNReal.ofReal (‖(ginibreFramePhysicalJacobian x)^(k+1)‖ *
            crossoverSpatialPositiveRetainedFactor x E τ K C H₀)) ≤
      ENNReal.ofReal (A*W^(L+p)*Real.exp (B*Real.sqrt W)*(P*W^p*Real.exp (-b*W))^D.card)*Q := by
  obtain ⟨ρ,m,θ,τ,hρ,hm,hθ,hτ,HChart,HRet,H⟩ :=
    exists_crossoverBulkSourcePositive_determinant_sector_envelope k hδ hδ₁ hH hS hη
  refine ⟨ρ,m,θ,τ,hρ,hm,hθ,hτ,HChart,HRet,?_⟩
  intro K C H₀ hK hC hH₀
  obtain ⟨A,B,P,b,hA,hB,hP,hb,H⟩ := H hK hC hH₀
  refine ⟨A,B,P,b,hA,hB,hP,hb,?_⟩
  filter_upwards [H] with W HW
  intro n hn hAspect a ha T hT hTa hTa' D Z hZ hdet E p L Q F
  obtain ⟨g,hg,hInt,hPoint⟩ := HW n hn hAspect a ha T hT hTa hTa' D
  exact (setLIntegral_mono' (measurableSet_crossoverSourcePositiveDefectCollarSector ρ m D)
    (fun y hy ↦ hPoint y hy Z hZ hdet)).trans ((setLIntegral_le_lintegral _ _).trans hInt)

theorem exists_crossoverBulkSourcePositive_determinant_sector_le (k : ℕ) {δ H S η : ℝ}
    (hδ : 0<δ) (hδ₁ : δ≤1) (hH : 0<H) (hS : 0≤S) (hη : 0<η) :
    ∃ (ρ : ℝ) (m : ℕ) (θ τ : ℝ), 0<ρ ∧ 0<m ∧ 0<θ ∧ 0<τ ∧
      (∀ n (x : X[k,n]), crossoverSourcePositiveDefectCollarSet ρ m (crossoverSourcePositiveHaarChart x)=∅ →
        x∈ginibreFrameClippingBox η) ∧
      ∀ {K C H₀ : ℝ}, 0≤K → 0≤C → 1≤H₀ →
      ∃ A B P b : ℝ, 0<A ∧ 0<B ∧ 1≤P ∧ 0<b ∧
      ∀ᶠ W : ℝ in atTop, ∀ (n : ℕ), 3≤n+1 → (n+1:ℝ)/W≤H →
      ∀ (a : ℂ), ‖a‖^2≤1-δ → ∀ T : ℝ, 0≤T → 16*T^2≤δ/2 → W*(n+1:ℝ)*T^2≤S →
      ∀ (D : Finset J[n]) (Z : M[k]), Z.trace=0 →
      (∃ t : ℝ, 0≤t ∧ ‖(a • (1:M[k])+Z).det‖^2=t^Fintype.card (Fin (k+1)) ∧ |t-‖a‖^2|≤16*T^2) →
      let E := insert (Fin.last n) D
      let p := 6*Fintype.card (P[k] ⊕ P[k])
      let L := Fintype.card K[k]
      let Q := ginibreFrameTangentFreePartition (k+1) n (‖a‖^2) W
      let F := {y : Y[k,n] | crossoverSourcePositiveDefectCollarSet ρ m y=D}
      (∫⁻ y in F,
        let x := crossoverSourcePositiveHaarChartBack y
        crossoverSourcePositiveTranslatedHaarWeight W a Z y *
          ENNReal.ofReal (Real.exp (W*θ*ginibreRingPhysicalSchurCost x Z)) *
          ENNReal.ofReal (‖(ginibreFramePhysicalJacobian x)^(k+1)‖ *
            crossoverSpatialPositiveRetainedFactor x E τ K C H₀)) ≤
      ENNReal.ofReal (A*W^(L+p)*Real.exp (B*Real.sqrt W)*(P*W^p*Real.exp (-b*W))^D.card)*Q := by
  obtain ⟨ρ,m,θ,τ,hρ,hm,hθ,hτ,hChart,_,H⟩ :=
    exists_crossoverBulkSourcePositive_determinant_sector_le_with_retained k hδ hδ₁ hH hS hη
  exact ⟨ρ,m,θ,τ,hρ,hm,hθ,hτ,hChart,H⟩

end NHBandPoisson
