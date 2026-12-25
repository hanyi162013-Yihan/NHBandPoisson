module

public import NHBandPoisson.GinibreSpectralBridgeCubic
public import NHBandPoisson.GinibreAngularFilterUniform

/-! On a compact bulk interval, the scaled imaginary cubic of the
linear inverse angular chart has squared L2 norm of order L/W. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" j "]" => ComplexUnitary (Fin j)
local notation "M[" j "]" => Matrix (Fin j) (Fin j) ℂ
local notation "H[" j "]" => complexUnitaryHaar (Fin j)

set_option maxHeartbeats 1800000 in
theorem exists_ginibreSpectralHeatBridge_linear_phase_le (k : ℕ) (hk : 0<k)
    {qMax δ s A : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1) (hδ : 0<δ) (hs : 0<s) (hA : 0<A) :
    ∃ (T ε B : ℝ) (ζ : G[k] → M[k]), 0<T ∧ 0<ε ∧ ε≤δ ∧ 0<B ∧
      Measurable ζ ∧ (∀ u, (ζ u).IsHermitian) ∧
      (∀ u, ginibreAngularStepEnergy u<ε →
        ζ u=ginibreHermitianLogNear u.val ∧ ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u, ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u, ‖ζ u‖≤s) ∧
      (∀ j : ℕ, 0<j → ∃ C : ℝ, 0<C ∧ ∀ t : ℝ, 0<t → t≤1 →
        let η := (H[k]).withDensity (ginibreSpectralHeatKernel k t)
        MemLp ζ (j:ℝ≥0∞) η ∧ eLpNorm ζ (j:ℝ≥0∞) η≤ENNReal.ofReal (C*Real.sqrt t)) ∧
      ∀ (τ W : ℝ), 0<τ → 0<W → τ≤A/W → ∀ (L : ℕ) [NeZero L], 2≤L → (L:ℝ)*τ≤T →
        ∀ q ∈ Icc (0:ℝ) qMax, ∀ hCast : (L-1)+1=L,
      let ν := ginibreSpectralHeatBridge k τ (L-1)
      let prev := (finRotate L).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      let X (x : Fin ((L-1)+1) → G[k]) :=
        ginibreCyclicLinearFilterInverse prev β₀ β₁ L (ζ ∘ x ∘ Fin.cast hCast.symm)
      let phase (x : Fin ((L-1)+1) → G[k]) :=
        W*(∑ i : Fin L, (ginibreAngularLogCubic q (X x (prev i)) (X x i)).im)
      MemLp phase 2 ν ∧ (∫ x, (phase x)^2 ∂ν)≤B*(L:ℝ)/W := by
  obtain ⟨η,hη,hRatio⟩ := exists_ginibreAngularIncrementWeight_uniform_ratio hq₀ hq₁
  let r : ℝ := max (1/2) η
  have hr₀ : 1/2≤r := le_max_left _ _
  have hr : r<1 := max_lt (by norm_num) hη.2
  obtain ⟨T,ε,B,ζ,hT,hε,hεδ,hB,hζ,_,hHerm,hExp,hZero,hCut,hMoment,hCubic⟩ :=
    exists_ginibreSpectralHeatBridge_cubic_le k hk δ s r hδ hs hr₀ hr
  let K := (2/(1-r):ℝ)^3/54
  have hR : 0<1-r := sub_pos.mpr hr
  have hK : 0<K := by unfold K; positivity
  refine ⟨T,ε,K^2*B*A^3,ζ,hT,hε,hεδ,by positivity,hζ,hHerm,hExp,hZero,hCut,hMoment,?_⟩
  intro τ W hτ hW hτW L inst hL hSmall q hq hCast ν prev β₀ β₁ X phase
  let a := -β₀/β₁
  let d := β₁*(1-a^L)
  let c := d⁻¹
  have ha : |a|≤r := (hRatio q hq).trans (le_max_right _ _)
  have hβ : 1/2≤β₁ := (ginibreAngularIncrementWeight_contracts q hq.1 (hq.2.trans_lt hq₁)).1
  have hPow : |a^L|≤r := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show L≠0 by omega)
    rw [hm,abs_pow,pow_succ]
    exact (mul_le_of_le_one_left (abs_nonneg a)
      (pow_le_one₀ (abs_nonneg a) (ha.trans hr.le))).trans ha
  have hD : (1-r)/2≤d := by
    have he : 1-r≤1-a^L := by linarith [(le_abs_self _).trans hPow]
    exact (show (1-r)/2=(1/2)*(1-r) by ring).le.trans
      (mul_le_mul hβ he hR.le (by linarith))
  have hd : 0<d := (half_pos hR).trans_le hD
  have hc : 0<c := inv_pos.mpr hd
  have hcK : c^3/54≤K := by
    unfold K
    have h := one_div_le_one_div_of_le (half_pos hR) hD
    have h' : c≤2/(1-r) := by simpa only [c,one_div,inv_div] using h
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hc.le h' 3) (by norm_num)
  let z (x : Fin ((L-1)+1) → G[k]) := ζ ∘ x ∘ Fin.cast hCast.symm
  have hτ₀ : Real.sqrt τ≤Real.sqrt A/Real.sqrt W := by
    rw [← Real.sqrt_div hA.le]
    exact Real.sqrt_le_sqrt hτW
  have hCub := hCubic τ hτ L hL hSmall a ha hCast
  have hT6 : (Real.sqrt τ)^6=τ^3 := by
    rw [show (Real.sqrt τ)^6=((Real.sqrt τ)^2)^3 by ring,Real.sq_sqrt hτ.le]
  have hVar := memLp_and_integral_sq_ginibreScaledLinearAngularPhase_le (μ:=ν) z q β₀ β₁
    hW (Real.sqrt_nonneg τ) hB.le hτ₀ hCub.1 (hCub.2.trans_eq (by rw [hT6]))
  refine ⟨hVar.1,hVar.2.trans ?_⟩
  have hA6 : (Real.sqrt A)^6=A^3 := by
    rw [show (Real.sqrt A)^6=((Real.sqrt A)^2)^3 by ring,Real.sq_sqrt hA.le]
  change (c^3/54)^2*B*(L:ℝ)*((Real.sqrt A)^6/W)≤_
  rw [hA6]
  calc
    _ ≤ K^2*B*(L:ℝ)*(A^3/W) := by gcongr
    _ = _ := by ring

end NHBandPoisson
