module

public import NHBandPoisson.CrossoverCompactBridgeGaugePath
public import NHBandPoisson.GinibreHeatChartOriginalPrefixes

/-! At any total time the nonlinear angular filter changes the
interpolated path by at most a constant times its largest heat step. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 5600000 in
theorem exists_dist_crossoverCompactFractionalGauge_path_le (k : ℕ) (hk : 0<k)
    {qMax : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1) :
    ∃ R s : ℝ,0<R ∧ 0<s ∧
      ∀ {b D : ℝ},0≤b → b<1 → 0<D → ∃ K>0,
      ∀ (l : ℕ) {q : ℝ},q∈Icc 0 qMax →
      ∀ {ε : ℝ} (ζ : G[k]→M[k]),
      (∀ v,(ζ v).IsHermitian ∧ ‖ζ v‖≤s) →
      (∀ v,ginibreAngularStepEnergy v<ε → ginibreMatrixExponential (Complex.I • ζ v)=v.val) →
      (∀ v,ε≤ginibreAngularStepEnergy v → ζ v=0) →
      let p := (finRotate (l+1)).symm
      let β := ginibreAngularIncrementWeight q
      ∀ (x : Fin (l+1)→G[k]) (ξ : Fin (l+1)→M[k]) (hξ : ∀ i,(ξ i).IsHermitian),
      (∀ i,‖ξ i‖≤R) →
      ginibreCyclicIncrementTransfer p β (1-β) ξ=ζ∘x →
      (∀ i,‖ξ i‖≤D*ginibreGeometricMemory p b (fun j ↦ ‖ζ (x j)‖) i) →
      (∀ i,ginibreAngularStepEnergy (x i)<ε) →
      ∀ {e : ℝ},0≤e → (∀ i,ginibreAngularStepEnergy (x i)≤e^2) →
      let γ (i : Fin (l+1)) := ginibreHermitianExponential (ξ i) (hξ i)
      dist (crossoverCompactBridgeInterpolatedPath l γ) (crossoverCompactBridgeInterpolatedPath l x)≤K*e := by
  obtain ⟨r,hr,hProd,_,_⟩ := exists_ginibreHermitianLogProduct_chart (k:=k)
  obtain ⟨B,hB,hWeight⟩ := exists_ginibreAngularIncrementWeight_abs_bound hq₀ hq₁
  let s := Real.pi/((k:ℝ)+1)
  let R := min (r/(2*B)) (s/B)
  let M := (k:ℝ)*(Real.pi/2)
  have hB₀ : 0<B := zero_lt_one.trans_le hB
  have hs : 0<s := by unfold s; positivity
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
  refine ⟨R,s,lt_min (by positivity) (div_pos hs hB₀),hs,?_⟩
  intro b D hb hb' hD
  let K := B*(k:ℝ)*D*(M/(1-b))
  have hK : 0<K := by have hb₁ := sub_pos.mpr hb'; unfold K; positivity
  refine ⟨2*K,by positivity,?_⟩
  intro l q hq ε ζ hζ hExp hZero p β x ξ hξ hR hTransfer hMem hSmall e he hE γ
  let a (i : Fin (l+1)) := ginibreAngularFractionalStep β (ξ i) (hξ i)
  let c (i : Fin (l+1)) := ginibreAngularFractionalStep (1-β) (ξ i) (hξ i)
  have hScale {v : ℝ} (hv : |v|≤B) (i : Fin (l+1)) :
      ‖v • ξ i‖<r ∧ ‖v • ξ i‖≤s := by
    have h : ‖v • ξ i‖≤B*R := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul hv (hR i) (norm_nonneg _) hB₀.le
    have hR₁ : B*R≤r/2 := calc
      _ ≤ B*(r/(2*B)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hB₀.le
      _ = _ := by field_simp
    have hR₂ : B*R≤s := calc
      _ ≤ B*(s/B) := mul_le_mul_of_nonneg_left (min_le_right _ _) hB₀.le
      _ = _ := by field_simp
    exact ⟨(h.trans hR₁).trans_lt (by linarith only [hr]),h.trans hR₂⟩
  have hβ : |β|≤B := (hWeight q hq).1
  have hβ' : |1-β|≤B := (hWeight q hq).2
  have hGauge (i : Fin (l+1)) : x i=a (p i)*γ i*(a i)⁻¹ := by
    have hγbc : γ i=c i*a i := by
      unfold γ c a
      rw [← ginibreAngularFractionalStep_add,show (1-β)+β=1 by ring,ginibreAngularFractionalStep_one]
    have hEq : x i=a (p i)*c i := by
      apply Subtype.ext
      change (x i).val=ginibreMatrixExponential (Complex.I • (β • ξ (p i)))*
        ginibreMatrixExponential (Complex.I • ((1-β) • ξ i))
      have hLog : ginibreHermitianLogProduct (β • ξ (p i)) ((1-β) • ξ i)=ζ (x i) :=
        congrFun hTransfer i
      rw [← hProd _ _ (hScale hβ (p i)).1 (hScale hβ' i).1,hLog,hExp _ (hSmall i)]
    rw [hEq,hγbc,mul_assoc,mul_inv_cancel_right]
  have hζE (j : Fin (l+1)) : ‖ζ (x j)‖≤M*e := by
    have h := norm_ginibreHermitian_le_sqrt_angularStepEnergy _ (hζ (x j)).1 _
      (hExp _ (hSmall j)).symm (hHS _ (hζ (x j)).2)
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hM.le)
    rw [← Real.sqrt_sq he]
    exact Real.sqrt_le_sqrt (hE j)
  have hBound (i : Fin (l+1)) : ginibreUnitaryChordalLength (a i)≤K*e := by
    have hmem := ginibreGeometricMemory_le_const p hb hb' (fun j ↦ ‖ζ (x j)‖)
      (fun _ ↦ norm_nonneg _) hζE i
    have hξ' := (hMem i).trans (mul_le_mul_of_nonneg_left hmem hD.le)
    calc
      _ ≤ |β| *(k:ℝ)*‖ξ i‖ := ginibreUnitaryChordalLength_fractional_le β (ξ i) (hξ i)
        (hHS _ (hScale hβ i).2)
      _ ≤ B*(k:ℝ)*(D*(M*e/(1-b))) := by gcongr
      _ = _ := by unfold K; ring
  rw [dist_comm]
  exact (dist_crossoverCompactBridgeInterpolatedPath_gauge_le γ x a (mul_nonneg hK.le he) hBound hGauge).trans_eq
    (by ring)

end NHBandPoisson
