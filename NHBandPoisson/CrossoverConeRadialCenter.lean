module

public import NHBandPoisson.CrossoverConeRadialHeatExtension
public import NHBandPoisson.CrossoverOrbitalCommonShift

/-! The continuous radial heat expression splits into a Gaussian
factor in the mean log eigenvalue and the kernel on the centered spectrum. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

local notation "V[" k "]" => (Fin k→ℝ)

theorem crossoverConeWeylRatio_commonShift {k : ℕ} (x : V[k]) (c : ℝ) :
    crossoverConeWeylRatio (fun i ↦ x i+c)=crossoverConeWeylRatio x := by
  unfold crossoverConeWeylRatio
  simp only [add_sub_add_right_eq_sub]

private theorem crossoverConeGaussianOrbitalFactor_eq_exponential {k : ℕ} (T : ℝ) (x y : V[k]) :
    crossoverConeGaussianOrbitalFactor T x y=
      (Real.sqrt (2*Real.pi*T))⁻¹^k*
        Real.exp (-((∑ i,(x i)^2)+(∑ i,(y i)^2))/(2*T)) := by
  unfold crossoverConeGaussianOrbitalFactor
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    mul_assoc,← Real.exp_sum,← Real.exp_sum,← Real.exp_add]
  congr 2
  simp only [← Finset.sum_div,Finset.sum_neg_distrib]
  ring

private theorem sum_crossoverSquaredShift {k : ℕ} (x : V[k]) (c : ℝ) :
    (∑ i,(x i+c)^2)=(∑ i,(x i)^2)+2*c*(∑ i,x i)+(k:ℝ)*c^2 := by
  simp_rw [show ∀ a : ℝ,(a+c)^2=a^2+2*c*a+c^2 from fun a ↦ by ring,
    Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem crossoverConeContinuousRadialHeatKernel_commonShift {k : ℕ}
    {T : ℝ} (hT : 0<T) (x y : V[k]) (c d : ℝ) :
    crossoverConeContinuousRadialHeatKernel T (fun i ↦ x i+c) (fun i ↦ y i+d)=
      Real.exp (-((k:ℝ)*(c-d)^2+2*(c-d)*((∑ i,x i)-(∑ i,y i)))/(2*T))*
        crossoverConeContinuousRadialHeatKernel T x y := by
  let S (x : V[k]) := ∑ i,(x i)^2
  let μ (x : V[k]) := ∑ i,x i
  let A := -(S x+S y)/(2*T)
  let B := -((k:ℝ)*(c-d)^2+2*(c-d)*(μ x-μ y))/(2*T)
  let C := d*(μ x/T)+(c/T)*μ y+(k:ℝ)*d*(c/T)
  let D := -((∑ i,(x i+c)^2)+(∑ i,(y i+d)^2))/(2*T)
  have hExp : Real.exp D*Real.exp C=Real.exp B*Real.exp A := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    dsimp only [A,B,C,D,S,μ]
    rw [sum_crossoverSquaredShift,sum_crossoverSquaredShift]
    field_simp
    ring
  unfold crossoverConeContinuousRadialHeatKernel crossoverConeRadialHeatFactor
  rw [crossoverConeGaussianOrbitalFactor_eq_exponential,crossoverConeGaussianOrbitalFactor_eq_exponential,
    crossoverConeWeylRatio_commonShift,crossoverConeWeylRatio_commonShift]
  have hF : (fun i : Fin k ↦ (x i+c)/T)=(fun i ↦ x i/T+c/T) := funext fun _ ↦ add_div _ _ _
  rw [hF,ginibreOrbitalRealIntegral_commonShift,← Finset.sum_div]
  simp only [Fintype.card_fin]
  change (_*Real.exp D/_)*(_*(Real.exp C*_)/_)=Real.exp B*((_*Real.exp A/_)*(_*_/ _))
  calc
    _ = (Real.exp D*Real.exp C)*
        (((Real.sqrt (2*Real.pi*T))⁻¹^k/(ginibreWeylGaussianMass k*T^crossoverConePositiveRootCount k))*
          (Real.exp (-T*ginibreWeylZeroEnergy k/2)*ginibreOrbitalRealIntegral y (fun j ↦ x j/T)/
            (crossoverConeWeylRatio x*crossoverConeWeylRatio y))) := by ring
    _ = _ := by rw [hExp]; ring

def crossoverCenterLogSpectrum {k : ℕ} (x : V[k]) : V[k] :=
  fun i ↦ x i-(∑ j,x j)/(k:ℝ)

theorem sum_crossoverCenterLogSpectrum {k : ℕ} (hk : 0<k) (x : V[k]) :
    (∑ i,crossoverCenterLogSpectrum x i)=0 := by
  have h : (k:ℝ)≠0 := by positivity
  simp only [crossoverCenterLogSpectrum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

theorem crossoverConeContinuousRadialHeatKernel_centered {k : ℕ}
    (hk : 0<k) {T : ℝ} (hT : 0<T) (x y : V[k]) :
    crossoverConeContinuousRadialHeatKernel T x y=
      Real.exp (-(k:ℝ)*((∑ i,x i)/(k:ℝ)-(∑ i,y i)/(k:ℝ))^2/(2*T))*
        crossoverConeContinuousRadialHeatKernel T (crossoverCenterLogSpectrum x) (crossoverCenterLogSpectrum y) := by
  have h := crossoverConeContinuousRadialHeatKernel_commonShift hT (crossoverCenterLogSpectrum x)
    (crossoverCenterLogSpectrum y) ((∑ i,x i)/(k:ℝ)) ((∑ i,y i)/(k:ℝ))
  have hX (z : V[k]) : (fun i ↦ crossoverCenterLogSpectrum z i+(∑ j,z j)/(k:ℝ))=z := by
    funext i
    exact sub_add_cancel _ _
  rw [hX,hX,sum_crossoverCenterLogSpectrum hk,sum_crossoverCenterLogSpectrum hk] at h
  simpa only [sub_self,mul_zero,add_zero,neg_mul] using h

end NHBandPoisson
