module

public import NHBandPoisson.GinibreBridgeGeometricMemoryIntegral
public import NHBandPoisson.GinibreSpectralBridgeGaugedPrefix
public import NHBandPoisson.GinibreAngularPrefixDisplacement
public import NHBandPoisson.GinibreCyclicChartInverseMap
public import NHBandPoisson.GinibreSpectralBridgeEnergyMoments

/-! In the retained nonlinear chart, the actual source increments close
and their prefixes inherit the short-time displacement bound. -/

@[expose] public noncomputable section

open MeasureTheory Set Matrix
open scoped ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" j "]" => ComplexUnitary (Fin j)
local notation "M[" j "]" => Matrix (Fin j) (Fin j) ℂ

set_option maxHeartbeats 7500000 in
theorem exists_ginibreHeatChart_original_prefixes_and_gauge (k : ℕ) (hk : 0<k)
    {qMax : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1) :
    ∃ R s : ℝ, 0<R ∧ 0<s ∧ ∀ b D : ℝ, 0≤b → b<1 → 0<D →
      ∃ T C K : ℝ, 0<T ∧ 0<C ∧ 0<K ∧ ∀ τ : ℝ, 0<τ →
      ∀ l : ℕ, 1≤l → (l+1:ℝ)*τ≤T → ∀ q ∈ Icc (0:ℝ) qMax,
      ∀ ε : ℝ, ∀ ζ : G[k] → M[k], Measurable ζ →
      (∀ v, (ζ v).IsHermitian ∧ ‖ζ v‖≤s) →
      (∀ v, ginibreAngularStepEnergy v<ε → ginibreMatrixExponential (Complex.I • ζ v)=v.val) →
      (∀ v, ε≤ginibreAngularStepEnergy v → ζ v=0) →
      let Ω := Fin (l+1) → G[k]
      let S : Set Ω := {x | ∀ i, ginibreAngularStepEnergy (x i)<ε}
      let ν := ginibreSpectralHeatBridge k τ l
      let p := (finRotate (l+1)).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      ∀ ξ : Ω → Fin (l+1) → M[k], Measurable ξ →
      ∀ hHerm : ∀ x i, (ξ x i).IsHermitian,
      (∀ x i, ‖ξ x i‖≤R) →
      (∀ x, ginibreCyclicIncrementTransfer p β₀ β₁ (ξ x)=ζ ∘ x) →
      (∀ x i, ‖ξ x i‖≤D*ginibreGeometricMemory p b (fun j ↦ ‖ζ (x j)‖) i) →
      let γ (x : Ω) (i : Fin (l+1)) := ginibreHermitianExponential (ξ x i) (hHerm x i)
      Measurable γ ∧
      (∀ᵐ x ∂ν.restrict S, ginibreOrderedFinProduct (γ x)=1) ∧
      (∀ m : ℕ, 0<m → ∀ hm : m≤l,
        (∫⁻ x in S, ENNReal.ofReal (ginibreAngularStepEnergy
          (ginibreOrderedFinProduct (γ x ∘ Fin.castLE (show m≤l+1 by omega)))) ∂ν)≤
          ENNReal.ofReal (C*((l+1:ℝ)*τ))) ∧
      ∃ a : Ω → Fin (l+1) → G[k],
        (∀ x ∈ S, ∀ i, x i=a x (p i)*γ x i*(a x i)⁻¹) ∧
        (∀ x i, ginibreUnitaryChordalLength (a x i)≤K*Real.sqrt (ginibreTotalStepEnergy x)) := by
  obtain ⟨r,hr,hProd,_,_⟩ := exists_ginibreHermitianLogProduct_chart (k:=k)
  obtain ⟨B,hB,hWeight⟩ := exists_ginibreAngularIncrementWeight_abs_bound hq₀ hq₁
  let s := Real.pi/((k:ℝ)+1)
  let R := min (r/(2*B)) (s/B)
  let M := (k:ℝ)*(Real.pi/2)
  have hB₀ : 0<B := zero_lt_one.trans_le hB
  have hs : 0<s := by unfold s; positivity
  have hR : 0<R := lt_min (by positivity) (div_pos hs hB₀)
  have hM : 0<M := by unfold M; positivity
  have hHS (Z : M[k]) (hZ : ‖Z‖≤s) : ginibreHilbertSchmidtSq Z≤Real.pi^2 := by
    have hc : (k:ℝ)*s≤Real.pi := by
      unfold s
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (show 0<(k:ℝ)+1 by positivity)).mpr
      linarith only [Real.pi_pos]
    calc
      _ ≤ (k:ℝ)^2*‖Z‖^2 := ginibreHilbertSchmidtSq_le_operator Z
      _ ≤ (k:ℝ)^2*s^2 := by gcongr
      _ = ((k:ℝ)*s)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hc 2
  refine ⟨R,s,hR,hs,fun b D hb hb₁ hD ↦ ?_⟩
  obtain ⟨T₁,hT₁,hStep⟩ := exists_ginibreSpectralHeatBridge_step_energy_moments_le k hk
  obtain ⟨A,hA,hOne⟩ := hStep 1
  let K := (B*(k:ℝ))^2*(D/(1-b))^2*M^2*A
  have hK : 0≤K := by unfold K; positivity
  obtain ⟨T₂,C,hT₂,hC,hPrefix⟩ := exists_ginibreSpectralHeatBridge_gauged_prefix_energy_le k hk hK
  let K_g := B*(k:ℝ)*(D/(1-b))*M
  have hKg : 0<K_g := by unfold K_g; positivity
  refine ⟨min T₁ T₂,C,K_g,lt_min hT₁ hT₂,hC,hKg,?_⟩
  intro τ hτ l hl hSmall q hq ε ζ hζ hz hExp hZero Ω S ν p β₀ β₁ ξ hξ hHerm hξR hTransfer hMem γ
  let a (x : Ω) (i : Fin (l+1)) := ginibreAngularFractionalStep β₀ (ξ x i) (hHerm x i)
  let c (x : Ω) (i : Fin (l+1)) := ginibreAngularFractionalStep β₁ (ξ x i) (hHerm x i)
  let : BorelSpace M[k] := inferInstanceAs (BorelSpace (Fin k → Fin k → ℂ))
  have hMeas (t : ℝ) : Measurable (fun x : Ω ↦
      fun i ↦ ginibreAngularFractionalStep t (ξ x i) (hHerm x i)) := by
    apply measurable_pi_iff.mpr
    intro i
    apply Measurable.subtype_mk
    have hE : Continuous (fun Z : M[k] ↦ ginibreMatrixExponential (Complex.I • (t • Z))) :=
      (show Continuous (ginibreMatrixExponential (k:=k)) from NormedSpace.exp_continuous).comp
        ((continuous_const_smul Complex.I).comp (continuous_const_smul t))
    exact hE.measurable.comp (measurable_pi_iff.mp hξ i)
  have hγ : Measurable γ := by
    have he (x : Ω) (i : Fin (l+1)) : ginibreAngularFractionalStep 1 (ξ x i) (hHerm x i)=γ x i :=
      ginibreAngularFractionalStep_one _ _
    simpa only [he] using hMeas 1
  have ha : Measurable a := hMeas β₀
  have hS : MeasurableSet S := by
    have he : S=⋂ i : Fin (l+1), {x : Ω | ginibreAngularStepEnergy (x i)<ε} := by
      ext x
      simp [S]
    rw [he]
    exact MeasurableSet.iInter (fun i ↦ measurableSet_lt
      (measurable_ginibreAngularStepEnergy.comp (measurable_pi_apply i)) measurable_const)
  obtain ⟨hβ₀,hβ₁⟩ := hWeight q hq
  have hScale {t : ℝ} (ht : |t|≤B) (x : Ω) (i : Fin (l+1)) :
      ‖t • ξ x i‖<r ∧ ‖t • ξ x i‖≤s := by
    rw [norm_smul,Real.norm_eq_abs]
    have h := mul_le_mul ht (hξR x i) (norm_nonneg _) hB₀.le
    have hBR : B*R<r := by
      have hh := mul_le_mul_of_nonneg_left (show R≤r/(2*B) from min_le_left _ _) hB₀.le
      exact hh.trans_lt (by
        rw [show B*(r/(2*B))=r/2 by field_simp]
        linarith)
    have hBS : B*R≤s := by
      have hh := mul_le_mul_of_nonneg_left (show R≤s/B from min_le_right _ _) hB₀.le
      exact hh.trans_eq (by field_simp)
    exact ⟨h.trans_lt hBR,h.trans hBS⟩
  have hGauge (x : Ω) (hx : x∈S) (i : Fin (l+1)) : x i=a x (p i)*γ x i*(a x i)⁻¹ := by
    have hγbc : γ x i=c x i*a x i := by
      unfold γ c a
      rw [← ginibreAngularFractionalStep_add,show β₁+β₀=1 by unfold β₀ β₁; ring,
        ginibreAngularFractionalStep_one]
    have he : x i=a x (p i)*c x i := by
      apply Subtype.ext
      change (x i).val=ginibreMatrixExponential (Complex.I • (β₀ • ξ x (p i)))*
        ginibreMatrixExponential (Complex.I • (β₁ • ξ x i))
      have hh : ginibreHermitianLogProduct (β₀ • ξ x (p i)) (β₁ • ξ x i)=ζ (x i) :=
        congrFun (hTransfer x) i
      rw [← hProd _ _ (hScale hβ₀ x (p i)).1 (hScale hβ₁ x i).1,hh,hExp _ (hx i)]
    rw [he,hγbc,mul_assoc,mul_inv_cancel_right]
  have hζNorm (u : G[k]) : ‖ζ u‖≤M*Real.sqrt (ginibreAngularStepEnergy u) := by
    by_cases h : ginibreAngularStepEnergy u<ε
    · exact norm_ginibreHermitian_le_sqrt_angularStepEnergy _ (hz u).1 _ (hExp u h).symm (hHS _ (hz u).2)
    · rw [hZero _ (le_of_not_gt h),norm_zero]
      positivity
  have hNormMeas : Measurable (fun Z : M[k] ↦ ‖Z‖) :=
    (show Continuous (fun Z : M[k] ↦ ‖Z‖) from continuous_norm).measurable
  have hζSq (i : Fin (l+1)) :
      (∫⁻ x, ENNReal.ofReal (‖ζ (x i)‖^2) ∂ν)≤ENNReal.ofReal (M^2*A*τ) := by
    have hP (x : Ω) : ‖ζ (x i)‖^2≤M^2*ginibreAngularStepEnergy (x i) := by
      have hh := pow_le_pow_left₀ (norm_nonneg _) (hζNorm (x i)) 2
      rwa [mul_pow,Real.sq_sqrt (ginibreAngularStepEnergy_nonneg _)] at hh
    have hE := hOne τ hτ l hl (hSmall.trans (min_le_left _ _)) i
    simp only [pow_one] at hE
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (M^2)*ENNReal.ofReal (ginibreAngularStepEnergy (x i)) ∂ν := by
        apply lintegral_mono
        intro x
        change ENNReal.ofReal (‖ζ (x i)‖^2)≤
          ENNReal.ofReal (M^2)*ENNReal.ofReal (ginibreAngularStepEnergy (x i))
        rw [← ENNReal.ofReal_mul (sq_nonneg M)]
        exact ENNReal.ofReal_le_ofReal (hP x)
      _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_assoc (M^2),
          ENNReal.ofReal_mul (sq_nonneg M)]
        exact mul_le_mul' le_rfl hE
  have hA (i : Fin (l+1)) : (∫⁻ x, ENNReal.ofReal (ginibreAngularStepEnergy (a x i)) ∂ν)≤
      ENNReal.ofReal (K*τ) := by
    have hP (x : Ω) : ginibreAngularStepEnergy (a x i)≤(B*(k:ℝ))^2*‖ξ x i‖^2 := by
      have h := ginibreUnitaryChordalLength_fractional_le β₀ (ξ x i) (hHerm x i)
        (hHS _ (hScale hβ₀ x i).2)
      have h' := pow_le_pow_left₀ (ginibreUnitaryChordalLength_nonneg _) h 2
      unfold ginibreUnitaryChordalLength at h'
      rw [Real.sq_sqrt (ginibreAngularStepEnergy_nonneg _),mul_pow] at h'
      exact h'.trans (by gcongr)
    have hM := lintegral_sq_ginibreAngularMemory_le (μ:=ν) p hb hb₁ hD.le
      (fun i x ↦ ‖ξ x i‖) (fun i x ↦ ‖ζ (x i)‖) (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
      (fun i ↦ hNormMeas.comp (hζ.comp (measurable_pi_apply i))) (fun i x ↦ hMem x i) hζSq i
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal ((B*(k:ℝ))^2)*ENNReal.ofReal (‖ξ x i‖^2) ∂ν := by
        apply lintegral_mono
        intro x
        change ENNReal.ofReal (ginibreAngularStepEnergy (a x i))≤
          ENNReal.ofReal ((B*(k:ℝ))^2)*ENNReal.ofReal (‖ξ x i‖^2)
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hP x)
      _ ≤ ENNReal.ofReal ((B*(k:ℝ))^2)*ENNReal.ofReal ((D/(1-b))^2*(M^2*A*τ)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul' le_rfl hM
      _ = _ := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1
        unfold K
        ring
  have hClosed : ∀ᵐ x ∂ν.restrict S, ginibreOrderedFinProduct (γ x)=1 := by
    filter_upwards [ae_restrict_mem hS,ae_restrict_of_ae (ae_ginibreSpectralHeatBridge_product_one k τ l)]
      with x hx hc
    have he : x=fun i ↦ a x (p i)*γ x i*(a x i)⁻¹ := funext (hGauge x hx)
    rw [he,ginibreOrderedFinProduct_cyclicGauge] at hc
    calc
      _ = (a x (Fin.last l))⁻¹*(a x (Fin.last l)*ginibreOrderedFinProduct (γ x)*(a x (Fin.last l))⁻¹)*
          (a x (Fin.last l)) := by group
      _ = _ := by rw [hc,mul_one,inv_mul_cancel]
  refine ⟨hγ,hClosed,?_,a,hGauge,?_⟩
  · intro m hm₀ hm
    exact hPrefix τ hτ l m hm₀ hm (hSmall.trans (min_le_right _ _)) S hS γ a ha hGauge hA
  · intro x i
    let e := Real.sqrt (ginibreTotalStepEnergy x)
    have hSup (j : Fin (l+1)) : ‖ζ (x j)‖≤M*e := by
      apply (hζNorm (x j)).trans
      apply mul_le_mul_of_nonneg_left _ hM.le
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun t ↦ ginibreAngularStepEnergy (x t))
        (fun t _ ↦ ginibreAngularStepEnergy_nonneg (x t)) (Finset.mem_univ j))
    have hMem' := ginibreGeometricMemory_le_const p hb hb₁ _ (fun _ ↦ norm_nonneg _) hSup i
    have hξ' := (hMem x i).trans (mul_le_mul_of_nonneg_left hMem' hD.le)
    calc
      _ ≤ |β₀| *(k:ℝ)*‖ξ x i‖ := ginibreUnitaryChordalLength_fractional_le β₀ (ξ x i) (hHerm x i)
        (hHS _ (hScale hβ₀ x i).2)
      _ ≤ B*(k:ℝ)*(D*(M*e/(1-b))) := by gcongr
      _ = K_g*Real.sqrt (ginibreTotalStepEnergy x) := by unfold K_g e; ring

set_option maxHeartbeats 7500000 in
theorem exists_ginibreHeatChart_original_prefixes_le (k : ℕ) (hk : 0<k)
    {qMax : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1) :
    ∃ R s : ℝ, 0<R ∧ 0<s ∧ ∀ b D : ℝ, 0≤b → b<1 → 0<D →
      ∃ T C : ℝ, 0<T ∧ 0<C ∧ ∀ τ : ℝ, 0<τ →
      ∀ l : ℕ, 1≤l → (l+1:ℝ)*τ≤T → ∀ q ∈ Icc (0:ℝ) qMax,
      ∀ ε : ℝ, ∀ ζ : G[k] → M[k], Measurable ζ →
      (∀ v, (ζ v).IsHermitian ∧ ‖ζ v‖≤s) →
      (∀ v, ginibreAngularStepEnergy v<ε → ginibreMatrixExponential (Complex.I • ζ v)=v.val) →
      (∀ v, ε≤ginibreAngularStepEnergy v → ζ v=0) →
      let Ω := Fin (l+1) → G[k]
      let S : Set Ω := {x | ∀ i, ginibreAngularStepEnergy (x i)<ε}
      let ν := ginibreSpectralHeatBridge k τ l
      let p := (finRotate (l+1)).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      ∀ ξ : Ω → Fin (l+1) → M[k], Measurable ξ →
      ∀ hHerm : ∀ x i, (ξ x i).IsHermitian,
      (∀ x i, ‖ξ x i‖≤R) →
      (∀ x, ginibreCyclicIncrementTransfer p β₀ β₁ (ξ x)=ζ ∘ x) →
      (∀ x i, ‖ξ x i‖≤D*ginibreGeometricMemory p b (fun j ↦ ‖ζ (x j)‖) i) →
      let γ (x : Ω) (i : Fin (l+1)) := ginibreHermitianExponential (ξ x i) (hHerm x i)
      Measurable γ ∧
      (∀ᵐ x ∂ν.restrict S, ginibreOrderedFinProduct (γ x)=1) ∧
      (∀ m : ℕ, 0<m → ∀ hm : m≤l,
        (∫⁻ x in S, ENNReal.ofReal (ginibreAngularStepEnergy
          (ginibreOrderedFinProduct (γ x ∘ Fin.castLE (show m≤l+1 by omega)))) ∂ν)≤
          ENNReal.ofReal (C*((l+1:ℝ)*τ))) := by
  obtain ⟨R,s,hR,hs,h⟩ := exists_ginibreHeatChart_original_prefixes_and_gauge k hk hq₀ hq₁
  refine ⟨R,s,hR,hs,fun b D hb hb₁ hD ↦ ?_⟩
  obtain ⟨T,C,K,hT,hC,hK,H⟩ := h b D hb hb₁ hD
  refine ⟨T,C,hT,hC,?_⟩
  intro τ hτ l hl hTime q hq ε ζ hζ hz hExp hZero Ω S ν p β₀ β₁ ξ hξ hHerm hξR hTransfer hMem γ
  obtain ⟨hγ,hClosed,hPrefix,_⟩ := H τ hτ l hl hTime q hq ε ζ hζ hz hExp hZero ξ hξ hHerm hξR hTransfer hMem
  exact ⟨hγ,hClosed,hPrefix⟩

end NHBandPoisson
