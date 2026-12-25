module

public import NHBandPoisson.CrossoverPathFunctional
public import NHBandPoisson.GinibreUnitaryHeatNormalization

/-! The rank-two heat sum in (15.3) is the Weyl heat kernel at the
identity written in the parity coordinates of the crossover formula. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

def CrossoverRankTwoHeatIndex := {p : ℤ×ℤ // 0<p.1 ∧ (p.1+p.2)%2=1}

def crossoverRankTwoHeatIndexEquiv : GinibreWeylMode 2 ≃ CrossoverRankTwoHeatIndex where
  toFun a := ⟨(a.val 1-a.val 0,a.val 0+a.val 1-1),by
    have h := a.property (by decide : (0:Fin 2)<1)
    constructor <;> omega⟩
  invFun p :=
    ⟨![ (p.val.2+1-p.val.1)/2, (p.val.2+1+p.val.1)/2 ],by
      intro i j h
      fin_cases i <;> fin_cases j <;> try contradiction
      have hp := p.property.1
      have hpar := p.property.2
      change (p.val.2+1-p.val.1)/2<(p.val.2+1+p.val.1)/2
      omega⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    fin_cases i
    · change (a.val 0+a.val 1-1+1-(a.val 1-a.val 0))/2=a.val 0
      omega
    · change (a.val 0+a.val 1-1+1+(a.val 1-a.val 0))/2=a.val 1
      omega
  right_inv p := by
    apply Subtype.ext
    have hp := p.property.2
    apply Prod.ext
    · change (p.val.2+1+p.val.1)/2-(p.val.2+1-p.val.1)/2=p.val.1
      omega
    · change (p.val.2+1-p.val.1)/2+(p.val.2+1+p.val.1)/2-1=p.val.2
      omega

theorem ginibreWeylModeDimension_rankTwo (a : GinibreWeylMode 2) :
    ginibreWeylModeDimension a=(crossoverRankTwoHeatIndexEquiv a).val.1 := by
  unfold ginibreWeylModeDimension
  rw [Fin.prod_univ_two,Fin.prod_univ_two,
    show Finset.Ioi (0:Fin 2)={1} by decide,show Finset.Ioi (1:Fin 2)=∅ by decide]
  change _=((a.val 1-a.val 0:ℤ):ℝ)
  simp only [Finset.prod_singleton,Finset.prod_empty,Fin.val_zero,Fin.val_one,
    Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,mul_one,div_one,Int.cast_sub]

theorem ginibreWeylModeEnergy_rankTwo (a : GinibreWeylMode 2) :
    let p := (crossoverRankTwoHeatIndexEquiv a).val
    ginibreWeylModeEnergy a=(((p.1:ℝ)^2+(p.2:ℝ)^2)-1)/4 := by
  intro p
  unfold ginibreWeylModeEnergy ginibreWeylZeroEnergy ginibreWeylFrequencyCenter
  rw [Fin.sum_univ_two,Fin.sum_univ_two]
  change _=(((a.val 1-a.val 0:ℤ):ℝ)^2+((a.val 0+a.val 1-1:ℤ):ℝ)^2-1)/4
  simp only [Fin.val_zero,Fin.val_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,
    Int.cast_sub,Int.cast_add,Int.cast_one]
  ring

def crossoverRankTwoHeatSum (T : ℝ) : ℝ :=
  ∑' p : CrossoverRankTwoHeatIndex,
    (p.val.1:ℝ)^2*Real.exp (-T*((p.val.1:ℝ)^2+(p.val.2:ℝ)^2)/4)

theorem ginibreUnitarySpectralHeatPeak_rankTwo_parity (T : ℝ) :
    Real.exp (-T/4)*ginibreUnitarySpectralHeatPeak 2 T=crossoverRankTwoHeatSum T := by
  unfold ginibreUnitarySpectralHeatPeak crossoverRankTwoHeatSum
  rw [← tsum_mul_left,← crossoverRankTwoHeatIndexEquiv.tsum_eq
    (fun p ↦ (p.val.1:ℝ)^2*Real.exp (-T*((p.val.1:ℝ)^2+(p.val.2:ℝ)^2)/4))]
  apply tsum_congr
  intro a
  rw [ginibreWeylModeDimension_rankTwo,ginibreWeylModeEnergy_rankTwo,mul_left_comm,← Real.exp_add]
  congr 2
  ring

theorem crossoverCompactPrefactor_rankTwo (τ : ℝ) (hτ : 0<τ) :
    let T := crossoverBrownianTime τ
    crossoverCompactPrefactor 2 τ ((2*Real.pi)⁻¹^3)=
      ((T^2/(2*Real.pi)*crossoverRankTwoHeatSum T:ℝ):ℂ) := by
  intro T
  have hT : 0<T := by unfold T crossoverBrownianTime; positivity
  unfold crossoverCompactPrefactor
  dsimp only
  rw [ginibreUnitarySpectralHeat_one _ hT]
  change ((_ : ℝ):ℂ)*((ginibreUnitarySpectralHeatPeak 2 T:ℝ):ℂ)=_
  rw [← Complex.ofReal_mul]
  rw [Complex.ofReal_inj]
  have hExp : -τ*(2:ℝ)*((2:ℝ)^2-1)/16 = -T/4 := by
    unfold T crossoverBrownianTime
    ring
  have hConst : ((2*Real.pi)⁻¹^3)*(2*Real.pi*T)^((2:ℝ)^2/2)=T^2/(2*Real.pi) := by
    rw [show (2:ℝ)^2/2=(2:ℕ) by norm_num,Real.rpow_natCast,inv_pow]
    field_simp [Real.pi_ne_zero]
  simp only [Nat.cast_ofNat]
  rw [hExp,hConst,mul_assoc,ginibreUnitarySpectralHeatPeak_rankTwo_parity]

end NHBandPoisson
