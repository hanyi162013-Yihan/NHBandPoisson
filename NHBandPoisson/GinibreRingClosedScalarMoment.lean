module

public import NHBandPoisson.GinibreRingClosedScalarFactors
public import NHBandPoisson.GinibreScalarFactorErrorMoments
public import NHBandPoisson.GinibreWishartOperatorEnergy

/-! The normalized physical scalar determinant has a fixed-power error
bound whenever the retained chart envelopes have the corresponding moments. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator NNReal ENNReal BigOperators

namespace NHBandPoisson

local notation "M[" j "]" => Matrix (Fin j) (Fin j) ℂ
local notation "U[" j "]" => ComplexUnitary (Fin j)
local notation "F[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))

def ginibreRingClosedScalarNormalized {k l : ℕ} (a : ℂ) (z : Fin (k+1) → ℂ)
    (x : F[k,l]) (S : Fin (l+1) → M[k+1]) (Y : Fin (l+1) → U[k+1]) : ℂ :=
  let g := ginibrePhysicalFrameBackward x
  let h := ginibrePhysicalFrameForward x
  let R (i : Fin (l+1)) := S i-ginibreRingRadialShift z Y i
  let A := ginibreRingGaugedAugmented g h R Y a
  let A₀ := ginibreRingGaugedAugmentedFlat l (k+1) a
  (ginibreFramePhysicalJacobian x)^(k+1)*(A.det/A₀.det)*ginibreRingPhysicalJacobiRatio g h R Y a x

def ginibreRingClosedScalarClippedEnergy {k l : ℕ} (x : F[k,l])
    (S Ξ : Fin (l+1) → M[k+1]) (ρ : ℝ) : ℝ :=
  ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x)+ginibreWishartFieldClippedOperatorEnergy S+
    (∑ i, (ginibreMatrixOperatorNorm (Ξ i))^2)+(l+1:ℝ)*ρ^2

theorem ginibreRingClosedScalarClippedEnergy_nonneg {k l : ℕ} (x : F[k,l])
    (S Ξ : Fin (l+1) → M[k+1]) (ρ : ℝ) : 0≤ginibreRingClosedScalarClippedEnergy x S Ξ ρ := by
  unfold ginibreRingClosedScalarClippedEnergy
  have hh := ginibreFrameFieldEnergy_nonneg (ginibreFrameClosedTangentField x)
  have hW := ginibreWishartFieldClippedOperatorEnergy_nonneg S
  positivity

theorem ginibreRingClosedScalarClippedEnergy_eq {k l : ℕ} (x : F[k,l])
    (S Ξ : Fin (l+1) → M[k+1]) (ρ : ℝ) (hs : ∀ i, ‖S i-1‖≤1) :
    ginibreRingClosedScalarClippedEnergy x S Ξ ρ=ginibreRingClosedScalarEnergy x S Ξ ρ := by
  unfold ginibreRingClosedScalarClippedEnergy ginibreRingClosedScalarEnergy
  rw [ginibreWishartFieldClippedOperatorEnergy_eq S hs]

theorem measurable_ginibreScalarMatrixOperatorNorm (k : ℕ) [Nonempty (Fin k)] :
    Measurable (ginibreMatrixOperatorNorm (k:=k)) := by
  let f (i : Fin k) (A : M[k]) := ∑ j : Fin k, ‖A i j‖₊
  have hf (i : Fin k) : Measurable (f i) := Finset.measurable_fun_sum _ fun j _ ↦ by
    have h : Measurable (fun A : M[k] ↦ A i j) := (measurable_pi_apply j).comp (measurable_pi_apply i)
    exact h.nnnorm
  have h := Finset.measurable_sup' (f:=f) Finset.univ_nonempty (fun i _ ↦ hf i)
  have he : ginibreMatrixOperatorNorm (k:=k)=NNReal.toReal ∘ (Finset.univ.sup' Finset.univ_nonempty f) := by
    funext A
    change ginibreMatrixOperatorNorm A=((Finset.univ.sup' Finset.univ_nonempty f) A : ℝ)
    rw [ginibreMatrixOperatorNorm_eq,Finset.sup'_apply,Finset.sup'_eq_sup]
  rw [he]
  exact NNReal.continuous_coe.measurable.comp h

theorem measurable_ginibreRingClosedScalarClippedEnergy {k l : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → F[k,l]) (S Ξ : Ω → Fin (l+1) → M[k+1]) (ρ : ℝ)
    (hX : Measurable X) (hS : Measurable S) (hΞ : Measurable Ξ) :
    Measurable (fun x ↦ ginibreRingClosedScalarClippedEnergy (X x) (S x) (Ξ x) ρ) := by
  let F (x : Ω) := ginibreFrameFieldEnergy (ginibreFrameClosedTangentField (X x))
  let W (x : Ω) := ginibreWishartFieldClippedOperatorEnergy (S x)
  let A (x : Ω) := ∑ i, (ginibreMatrixOperatorNorm (Ξ x i))^2
  have hF : Measurable F := measurable_ginibreFrameFieldEnergy.comp
    (measurable_ginibreFrameClosedTangentField.comp hX)
  have hW : Measurable W := measurable_ginibreWishartFieldClippedOperatorEnergy.comp hS
  have hA : Measurable A := Finset.measurable_fun_sum _ fun i _ ↦
    ((measurable_ginibreScalarMatrixOperatorNorm (k+1)).comp ((measurable_pi_apply i).comp hΞ)).pow_const 2
  exact ((hF.add hW).add hA).add_const _

set_option maxHeartbeats 6400000 in
theorem exists_lintegral_pow_ginibreRingClosedScalarNormalized_sub_one_le
    {δ : ℝ} (hδ : 0<δ) (k : ℕ) :
    ∃ d C : ℝ, 0<d ∧ 0<C ∧ ∀ {p : ℕ}, 0<p →
      ∀ cJ cA cT cB cW : ℝ≥0∞, cJ≠⊤ → cA≠⊤ → cT≠⊤ → cB≠⊤ → cW≠⊤ →
      ∃ D : ℝ≥0∞, D≠⊤ ∧ ∀ {l : ℕ}, 3≤l+1 → ∀ a : ℂ, δ≤1-‖a‖^2 →
      ∀ z : Fin (k+1) → ℂ, (∀ i, ‖z i‖≤1) → ∀ ρ : ℝ, 0≤ρ → ρ≤d → (∀ i, ‖z i-a‖≤ρ) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω),
      ∀ (X : Ω → F[k,l]) (S Ξ : Ω → Fin (l+1) → M[k+1]) (Y : Ω → Fin (l+1) → U[k+1]) (s : Ω → ℝ),
      Measurable X → Measurable S → Measurable Ξ → Measurable s → (∀ x, 0≤s x) →
      ∀ hΞ : ∀ x i, (Ξ x i).IsHermitian,
      (∀ᵐ x ∂μ, (∀ i, (S x i).IsHermitian) ∧
        (∀ i, Y x (finRotate (l+1) i)=Y x i*ginibreHermitianExponential (Ξ x i) (hΞ x i)) ∧
        (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField (X x) i)≤d ∧
          ‖S x i-1‖≤d ∧ ginibreMatrixOperatorNorm (Ξ x i)≤d) ∧
        (∀ i, ‖(Y x i).val-(Y x 0).val‖≤s x)) →
      let G := ginibreFlatAugmentedSiteEdge (l+1) a
      let u (x : Ω) := (((k+1:ℕ):ℂ)*G⁻¹ (.inl 0) (.inl 0)).re*ginibreWishartFieldCenteredTrace (S x)
      let θ (x : Ω) := -(ginibreFlatAngularTraceCoefficient l (k+1) a).re*(∑ i, (Ξ x i).trace.re)
      let j (x : Ω) := ‖(ginibreFramePhysicalJacobian (X x))^(k+1)-1‖
      let E (x : Ω) := ginibreRingClosedScalarClippedEnergy (X x) (S x) (Ξ x) ρ
      let b (x : Ω) := C*(Real.sqrt (E x)+ginibreFrameActualPrefixDeviation (X x)+s x)
      let e (x : Ω) := C*((l+1:ℝ)*ρ+E x)
      ∀ t : ℝ≥0∞,
      (∫⁻ x, ENNReal.ofReal ((j x)^(2*p)) ∂μ)≤cJ*t^(2*p) →
      (∫⁻ x, ENNReal.ofReal ((|u x|+e x)^(2*p)) ∂μ)≤cA*t^(2*p) →
      (∫⁻ x, ENNReal.ofReal (Real.exp ((2*(p:ℝ))*(|u x|+e x))) ∂μ)≤cT →
      (∫⁻ x, ENNReal.ofReal ((b x)^p) ∂μ)≤cB*t^p → μ {x | θ x≠0}≤cW*t^p →
      (∫⁻ x, ENNReal.ofReal (‖ginibreRingClosedScalarNormalized a z (X x) (S x) (Y x)-1‖^p) ∂μ)≤D*t^p := by
  obtain ⟨d₁,C,hd₁,hC,H₁⟩ := exists_ginibreRingClosedScalar_factor_bounds hδ k
  obtain ⟨d₂,_,K₀,hd₂,_,hK₀,H₂⟩ := exists_ginibreRingClosedScalar_chart hδ k
  let d := min d₁ (min d₂ 1)
  let q := Fintype.card ((Fin (k+1)×Fin (k+1))⊕(Fin (k+1)×Fin (k+1)))
  let K := (q.factorial:ℝ)*K₀^q
  have hK : 0≤K := by unfold K; positivity
  refine ⟨d,C,lt_min hd₁ (lt_min hd₂ zero_lt_one),hC,?_⟩
  intro p hp cJ cA cT cB cW hJ hA hT hB hW
  let c := ENNReal.ofReal ((2:ℝ)^p)
  let B := ENNReal.ofReal ((2:ℝ)^(2*p))*(cJ+cA)
  let D := c*(ENNReal.ofReal (K^p)*c*(B^(1/2:ℝ)*cT^(1/2:ℝ)+c*cW)+cB)
  have hc : c≠⊤ := ENNReal.ofReal_ne_top
  have hBB : B≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hJ,hA⟩)
  have hD : D≠⊤ := ENNReal.mul_ne_top hc (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc) (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hBB) (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hT),
      ENNReal.mul_ne_top hc hW⟩),hB⟩)
  refine ⟨D,hD,?_⟩
  intro l hL a ha z hz ρ hρ hρd hOff Ω _ μ X S Ξ Y s hX hS hΞm hs hs₀ hΞ hGood G u θ j E b e t hpJ hpA hpT hpB hpW
  let J0 (x : Ω) := (ginibreFramePhysicalJacobian (X x))^(k+1)
  let R (x : Ω) (i : Fin (l+1)) := S x i-ginibreRingRadialShift z (Y x) i
  let A (x : Ω) := ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward (X x))
    (ginibrePhysicalFrameForward (X x)) (R x) (Y x) a
  let Z (x : Ω) := (A x).det/(ginibreRingGaugedAugmentedFlat l (k+1) a).det
  let Jac (x : Ω) := ginibreRingPhysicalJacobiRatio (ginibrePhysicalFrameBackward (X x))
    (ginibrePhysicalFrameForward (X x)) (R x) (Y x) a (X x)
  have hUm : Measurable u := (measurable_ginibreWishartFieldCenteredTrace.comp hS).const_mul _
  have hSum : Measurable (fun x ↦ ∑ i, (Ξ x i).trace.re) := Finset.measurable_fun_sum _ fun i _ ↦
    Complex.measurable_re.comp (continuous_id.matrix_trace.measurable.comp ((measurable_pi_apply i).comp hΞm))
  have hθm : Measurable θ := hSum.const_mul _
  have hjm : Measurable j := (((measurable_ginibreFramePhysicalJacobian.comp hX).pow_const _).sub_const 1).norm
  have hEm : Measurable E := measurable_ginibreRingClosedScalarClippedEnergy X S Ξ ρ hX hS hΞm
  have heb : Measurable e := (hEm.const_add _).const_mul _
  have hbm : Measurable b := (((Real.continuous_sqrt.measurable.comp hEm).add
    (measurable_ginibreFrameActualPrefixDeviation.comp hX)).add hs).const_mul _
  have hE₀ (x : Ω) : 0≤E x := ginibreRingClosedScalarClippedEnergy_nonneg _ _ _ _
  have he₀ (x : Ω) : 0≤e x := mul_nonneg hC.le (add_nonneg (by positivity) (hE₀ x))
  have hb₀ (x : Ω) : 0≤b x := mul_nonneg hC.le (add_nonneg
    (add_nonneg (Real.sqrt_nonneg _) (ginibreFrameActualPrefixDeviation_nonneg _)) (hs₀ x))
  have hPoint : ∀ᵐ x ∂μ, ‖J0 x-1‖≤j x ∧ ‖Jac x-1‖≤b x ∧ ‖Jac x‖≤K ∧
      ∃ r : ℂ, ‖r‖≤e x ∧ Z x=Complex.exp ((u x:ℂ)+Complex.I*(θ x:ℂ)+r) := by
    filter_upwards [hGood] with x hx
    obtain ⟨hHerm,hY,hSml,hHt⟩ := hx
    have d₁' : d≤d₁ := min_le_left _ _
    have d₂' : d≤d₂ := (min_le_right _ _).trans (min_le_left _ _)
    have d₃' : d≤1 := (min_le_right _ _).trans (min_le_right _ _)
    have hNear (i : Fin (l+1)) (v : ℝ) (hv : d≤v) :
        ginibreFrameCoordinateSize (ginibreFrameClosedTangentField (X x) i)≤v ∧
          ‖S x i-1‖≤v ∧ ginibreMatrixOperatorNorm (Ξ x i)≤v :=
      ⟨(hSml i).1.trans hv,(hSml i).2.1.trans hv,(hSml i).2.2.trans hv⟩
    have hEeq : E x=ginibreRingClosedScalarEnergy (X x) (S x) (Ξ x) ρ :=
      ginibreRingClosedScalarClippedEnergy_eq _ _ _ _ (fun i ↦ (hSml i).2.1.trans d₃')
    obtain ⟨_,hJac,r,hr,hZ⟩ := H₁ l hL a ha z hz ρ hρ (hρd.trans d₁') hOff (X x) (S x) (Ξ x) (Y x)
      hHerm (hΞ x) hY (fun i ↦ hNear i d₁ d₁') (s x) (hs₀ x) hHt
    obtain ⟨hA',hAi,_⟩ := H₂ l hL a ha z hz ρ hρ (hρd.trans d₂') hOff (X x) (S x) (Ξ x) (Y x)
      hHerm (hΞ x) hY (fun i ↦ hNear i d₂ d₂')
    have hK' : ‖Jac x‖≤K := norm_ginibreRingPhysicalJacobiRatio_le (by omega) hδ a ha _ _ _ _ _ hA' hAi
    refine ⟨le_rfl,?_,hK',r,?_,hZ⟩
    · unfold b
      rw [hEeq]
      exact hJac
    · unfold e
      rw [hEeq]
      exact hr
  exact (lintegral_pow_ginibreScalarFactor_error_le_of_scale μ J0 Z Jac u θ e j b hUm hθm heb hjm hbm
    he₀ (fun _ ↦ norm_nonneg _) hb₀ hK hp hPoint hJ hA hT hB hW hpJ hpA hpT hpB hpW).2

end NHBandPoisson
