module

public import NHBandPoisson.CrossoverArcPhysicalOrdinaryIntegral
public import NHBandPoisson.CrossoverArcPhysicalWidthRate

/-! The normalized companion readout uses the same reciprocal-gradient
Jacobian as the ideal Euler border, with a uniform centered comparison. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => Fin 1 × Fin 1
local notation "K" => X × Fin l

def crossoverArcCenteredCompanionReadout (b y : J→ℝ) (a g : J→ℂ) (t : ℂ) (R : J→ℂ) : ℂ :=
  let D := crossoverRankOneRegularSiteEdge b y R 0
  (crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*
    ((crossoverArcCenteredCompanionMatrix b y a g t R).det/D.det)/(3/2:ℂ)

theorem crossoverArcCenteredCompanionRadialIntegral_eq_readout
    (k : ℕ) (b y : J→ℝ) (a g : J→ℂ) (t : ℂ)
    (h₀ : ∀ i,crossoverArcCompanionRadialMoment k 0 a g t y i≠0) :
    let R := crossoverArcCompanionRadialMean k a g t y
    let D := crossoverRankOneRegularSiteEdge b y R 0
    IsUnit D.det →
    crossoverArcCompanionRadialJacobian b*
      (∫ r,crossoverArcCenteredCompanionRadialIntegrand k b y a g t r
        ∂Measure.pi (fun _ : J ↦ expMeasure (k+1:ℝ)))=
      (((l+1:ℕ):ℂ)^2*crossoverNormalBorderSign (K⊕K) (X⊕X)*(3/2:ℂ)*D.det)*
        (∏ i,crossoverArcCompanionRadialMoment k 0 a g t y i)*
        crossoverArcCenteredCompanionReadout b y a g t R := by
  intro R D hD
  rw [integral_crossoverArcCenteredCompanionRadialIntegrand_eq_mean k b y a g t h₀]
  unfold crossoverArcCompanionRadialJacobian crossoverArcCenteredCompanionReadout
  dsimp only
  change _=(((l+1:ℕ):ℂ)^2*crossoverNormalBorderSign (K⊕K) (X⊕X)*(3/2:ℂ)*D.det)*
    (∏ i,crossoverArcCompanionRadialMoment k 0 a g t y i)*
    ((crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*
      ((crossoverArcCenteredCompanionMatrix b y a g t R).det/D.det)/(3/2:ℂ))
  field_simp [hD.ne_zero]
  ring

theorem crossoverRankOnePhysicalReciprocalJacobian_le_sq_of_sqrt_inv_le
    (b : J→ℝ) {P : ℝ} (hP : ∀ i,(Real.sqrt (crossoverRankOnePhysicalMass b i))⁻¹≤P) :
    crossoverRankOnePhysicalReciprocalJacobian b≤P^2 := by
  unfold crossoverRankOnePhysicalReciprocalJacobian
  have hL : 0<((l+1:ℕ):ℝ) := by positivity
  apply (div_le_iff₀ hL).mpr
  refine (Finset.sum_le_sum (g:=fun _ ↦ P^2) (fun i _ ↦ ?_)).trans_eq ?_
  · have h := pow_le_pow_left₀ (by positivity) (hP i) 2
    rw [inv_pow,Real.sq_sqrt (crossoverRankOnePhysicalMass_pos _ _).le] at h
    exact h
  · simp [nsmul_eq_mul,Nat.cast_succ,mul_comm]

set_option maxHeartbeats 4700000 in
theorem exists_norm_crossoverArcCenteredCompanionReadout_sub_ideal_widthRate
    {B P M Theta : ℝ} (hB₀ : 0≤B) (hP : 1≤P) (hM : 0≤M) (hTheta : 0≤Theta) :
    ∃ c η : ℝ, 0<c ∧ 0<η ∧ ∀ (l : ℕ), 3≤l+1 →
      ∀ {W ρ : ℝ}, 1≤W → (l+1:ℝ)≤Theta*W → 0≤ρ → ρ≤η →
      ∀ (b y : Fin (l+1)→ℝ), (∑ i,b i)=0 → ∀ m : ℤ, (∑ i,y i)=2*Real.pi*(m:ℝ) →
      ∀ (g a R : Fin (l+1)→ℂ) (ε w : ℂ), W*(l+1:ℝ)*‖ε‖^2=1 → ‖w‖≤M →
      (∀ i, ‖g i‖≤1) → (∀ i, ‖a i‖≤B) →
      (∀ i, Real.sqrt (crossoverRankOnePhysicalMass b i)≤P ∧
        (Real.sqrt (crossoverRankOnePhysicalMass b i))⁻¹≤P) →
      (∀ i, |b i|+|y i|≤ρ) → (∀ i,‖R i-1‖≤ρ) →
      let D := crossoverRankOneRegularSiteEdge b y R 0
      let G := crossoverArcCenteredCompanionReadout b y (fun i ↦ ε*a i) g (ε*w) R
      let Q := (crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*
        (crossoverArcIdealForwardPhysicalBorder b y g (ε*w)).det/(3/2:ℂ)
      IsUnit D.det ∧ ‖G-Q‖≤c*(ρ+(Real.sqrt W)⁻¹) := by
  obtain ⟨c,η,hc,hη,H⟩ :=
    exists_norm_crossoverArcCenteredCanonicalDet_sub_ideal_widthRate hB₀ hP hM hTheta
  refine ⟨(2/3:ℝ)*P^2*c,η,by positivity,hη,?_⟩
  intro n hn W ρ hW hLW hρ hρη b y hb m hy g a R ε w hε hw hg ha hMass hSize hR D G Q
  let A := crossoverArcCenteredCompanionMatrix b y (fun i ↦ ε*a i) g (ε*w) R
  let T := crossoverArcIdealForwardPhysicalBorder b y g (ε*w)
  let Ξ := crossoverRankOnePhysicalReciprocalJacobian b
  obtain ⟨hd,hE⟩ := H n hn hW hLW hρ hρη b y hb m hy g a R ε w hε hw hg ha hMass hSize hR
  change IsUnit D.det at hd
  change ‖A.det/D.det-T.det‖≤c*(ρ+(Real.sqrt W)⁻¹) at hE
  have hEq : G-Q=((Ξ:ℂ)/(3/2:ℂ))*(A.det/D.det-T.det) := by
    unfold G Q crossoverArcCenteredCompanionReadout
    change (Ξ:ℂ)*(A.det/D.det)/(3/2:ℂ)-(Ξ:ℂ)*T.det/(3/2:ℂ)=_
    ring
  have hK : Ξ≤P^2 := crossoverRankOnePhysicalReciprocalJacobian_le_sq_of_sqrt_inv_le b
    (fun i ↦ (hMass i).2)
  have hK₀ : 0≤Ξ := crossoverRankOnePhysicalReciprocalJacobian_nonneg b
  refine ⟨hd,?_⟩
  rw [hEq,norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg hK₀,
    show ‖(3/2:ℂ)‖=(3/2:ℝ) by norm_num]
  calc
    _≤((2/3:ℝ)*P^2)*(c*(ρ+(Real.sqrt W)⁻¹)) := by
      apply mul_le_mul _ hE (norm_nonneg _) (by positivity)
      linarith only [hK]
    _=_ := by ring

end NHBandPoisson
