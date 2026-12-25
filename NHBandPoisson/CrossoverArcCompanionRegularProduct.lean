module

public import NHBandPoisson.CrossoverArcPhysicalCompanionReadout
public import NHBandPoisson.CrossoverArcIntegratedOrdinaryGauge
public import NHBandPoisson.CrossoverArcCenteredRadialRatio

/-! On the regular spatial companion chart the physical radial integral
factors into the centered reference determinant, ordinary ratio and causal readout. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => Fin 1 × Fin 1
local notation "K" => X × Fin l
local notation "Prev" => Equiv.symm (finRotate (l+1))

def crossoverArcCenteredCompanionReferenceProduct (k : ℕ) (b y : J→ℝ) : ℂ :=
  let D₀ := crossoverRankOneRegularSiteEdge b y 1 0
  ((l+1:ℕ):ℂ)^2*crossoverNormalBorderSign (K⊕K) (X⊕X)*(3/2:ℂ)*D₀.det*
    crossoverRankOneOrdinaryRadialProduct k 0 y

theorem crossoverArcCompanionRadialIntegral_div_referenceProduct_eq
    (k : ℕ) (b y : J→ℝ) (a g : J→ℂ) (t : ℂ) (v : ℝ)
    (h₀ : ∀ i,crossoverArcCompanionRadialMoment k 0 a g t y i≠0) :
    let R := crossoverArcCompanionRadialMean k a g t y
    let D := crossoverRankOneRegularSiteEdge b y R 0
    let D₀ := crossoverRankOneRegularSiteEdge b y 1 0
    IsUnit D.det →
    (crossoverArcCompanionRadialJacobian b*(∫ r,crossoverArcCenteredCompanionRadialIntegrand k b y a g t r
      ∂Measure.pi (fun _ : J ↦ expMeasure (k+1:ℝ))))/
      crossoverArcCenteredCompanionReferenceProduct k b y*Complex.exp (-(v:ℂ))=
      (D.det/D₀.det)*
        (((∏ i,crossoverArcCompanionRadialMoment k 0 a g t y i)/
          crossoverRankOneOrdinaryRadialProduct k 0 y)*Complex.exp (-(v:ℂ)))*
        crossoverArcCenteredCompanionReadout b y a g t R := by
  intro R D D₀ hD
  rw [crossoverArcCenteredCompanionRadialIntegral_eq_readout k b y a g t h₀ hD]
  unfold crossoverArcCenteredCompanionReferenceProduct
  let S := crossoverNormalBorderSign (K⊕K) (X⊕X)
  have hS : S≠0 := by
    have h : ‖S‖=1 := norm_crossoverNormalBorderSign
    exact norm_ne_zero_iff.mp (h.trans_ne (by norm_num))
  let L := ((l+1:ℕ):ℂ)
  have hL : L≠0 := Nat.cast_ne_zero.mpr (by omega)
  let C := crossoverRankOneOrdinaryRadialProduct k 0 y
  let M := ∏ i,crossoverArcCompanionRadialMoment k 0 a g t y i
  let G := crossoverArcCenteredCompanionReadout b y a g t R
  change (L^2*S*(3/2:ℂ)*D.det)*M*G/(L^2*S*(3/2:ℂ)*D₀.det*C)*Complex.exp (-(v:ℂ))=
    (D.det/D₀.det)*(M/C*Complex.exp (-(v:ℂ)))*G
  rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
  simp only [_root_.mul_inv_rev]
  calc
    _=(L^2*(L⁻¹)^2)*(S*S⁻¹)*((3/2:ℂ)*(3/2:ℂ)⁻¹)*
        ((D.det*D₀.det⁻¹)*(M*C⁻¹*Complex.exp (-(v:ℂ)))*G) := by ring
    _=_ := by rw [← mul_pow,mul_inv_cancel₀ hL,one_pow,mul_inv_cancel₀ hS,
      mul_inv_cancel₀ (by norm_num : (3/2:ℂ)≠0),one_mul,one_mul,one_mul,div_eq_mul_inv]

set_option maxHeartbeats 3600000 in
theorem norm_crossoverArcCompanionRadialIntegral_div_referenceProduct_sub_ideal_le
    (k : ℕ) (b y : J→ℝ) (a g : J→ℂ) (t : ℂ) (v q : ℝ) {eD eO eF : ℝ}
    (h₀ : ∀ i,crossoverArcCompanionRadialMoment k 0 a g t y i≠0) :
    let R := crossoverArcCompanionRadialMean k a g t y
    let D := crossoverRankOneRegularSiteEdge b y R 0
    let D₀ := crossoverRankOneRegularSiteEdge b y 1 0
    let A := D.det/D₀.det
    let B := ((∏ i,crossoverArcCompanionRadialMoment k 0 a g t y i)/
      crossoverRankOneOrdinaryRadialProduct k 0 y)*Complex.exp (-(v:ℂ))
    let G := crossoverArcCenteredCompanionReadout b y a g t R
    let Q := (crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*
      (crossoverArcIdealForwardPhysicalBorder b y g t).det/(3/2:ℂ)
    IsUnit D.det → ‖A-1‖≤eD → ‖B-Complex.exp (q:ℂ)‖≤eO → ‖G-Q‖≤eF →
    ‖(crossoverArcCompanionRadialJacobian b*(∫ r,crossoverArcCenteredCompanionRadialIntegrand k b y a g t r
      ∂Measure.pi (fun _ : J ↦ expMeasure (k+1:ℝ))))/
      crossoverArcCenteredCompanionReferenceProduct k b y*Complex.exp (-(v:ℂ))-Complex.exp (q:ℂ)*Q‖≤
      (1+eD)*(Real.exp q+eO)*eF+
        ((1+eD)*eO+eD*Real.exp q)*‖Q‖ := by
  intro R D D₀ A B G Q hD hA hB hG
  rw [crossoverArcCompanionRadialIntegral_div_referenceProduct_eq k b y a g t v h₀ hD]
  let E := Complex.exp (q:ℂ)
  change ‖A*B*G-E*Q‖≤_
  have hA₀ : 0≤eD := (norm_nonneg _).trans hA
  have hB₀ : 0≤eO := (norm_nonneg _).trans hB
  have hF₀ : 0≤eF := (norm_nonneg _).trans hG
  have hExp : ‖E‖=Real.exp q := by unfold E; rw [Complex.norm_exp,Complex.ofReal_re]
  have ha : ‖A‖≤1+eD := by
    have h := norm_add_le 1 (A-1)
    exact (by simpa only [add_sub_cancel, norm_one] using h :
      ‖A‖≤1+‖A-1‖).trans (add_le_add_right hA 1)
  have hb : ‖B‖≤Real.exp q+eO := by
    have h := norm_add_le E (B-E)
    exact (by simpa only [add_sub_cancel,hExp] using h :
      ‖B‖≤Real.exp q+‖B-E‖).trans (add_le_add_right hB _)
  have hT : ‖A*(B-E)+(A-1)*E‖≤(1+eD)*eO+eD*Real.exp q := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,hExp]
    exact add_le_add (mul_le_mul ha hB (norm_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_right hA (Real.exp_nonneg _))
  rw [show A*B*G-E*Q=A*B*(G-Q)+(A*(B-E)+(A-1)*E)*Q by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul (A*B) (G-Q),norm_mul A B,norm_mul (A*(B-E)+(A-1)*E) Q]
  exact add_le_add (mul_le_mul (mul_le_mul ha hb (norm_nonneg _) (by positivity)) hG
    (norm_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_right hT (norm_nonneg _))

end NHBandPoisson
