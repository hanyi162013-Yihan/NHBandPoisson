module

public import NHBandPoisson.PathEnergyDirectionalSum
public import NHBandPoisson.KernelPrefactorBoundaryDrift
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Integrate the energy and prefactor directional estimates along the
common translation of all increments. -/

@[expose] public section

open Set
open scoped BigOperators

namespace NHBandPoisson

theorem abs_sub_le_of_derivativeBound_on_segment {f : ℝ → ℝ} {h C : ℝ} (hh : 0≤h)
    (hf : ∀ t ∈ Icc 0 h, ∃ d, HasDerivAt f d t ∧ |d|≤C) :
    |f h-f 0|≤C*h := by
  have h₁ (t : ℝ) (ht : t∈Icc 0 h) : HasDerivWithinAt f (deriv f t) (Icc 0 h) t := by
    obtain ⟨d,hd,_⟩ := hf t ht
    rw [hd.deriv]
    exact hd.hasDerivWithinAt
  have h₂ (t : ℝ) (ht : t∈Ico 0 h) : ‖deriv f t‖≤C := by
    obtain ⟨d,hd,hb⟩ := hf t (Ico_subset_Icc_self ht)
    simpa only [hd.deriv,Real.norm_eq_abs] using hb
  simpa only [Real.norm_eq_abs,sub_zero] using
    norm_image_sub_le_of_norm_deriv_le_segment' h₁ h₂ h (right_mem_Icc.mpr hh)

noncomputable def pathEnergyBoundaryCost (D K τ : ℝ) : ℝ :=
  8*Real.exp D+2*D+2*D^2+(8*pathTaylorConstant D)*(4*K^3*(2/(1-τ)))

theorem pathEnergyBoundaryCost_nonneg {D K τ : ℝ} (hD : 0≤D) (hK : 0≤K) (hτ : τ<1) :
    0≤pathEnergyBoundaryCost D K τ := by
  unfold pathEnergyBoundaryCost
  positivity [pathTaylorConstant_nonneg D]

theorem abs_openPathPotential_uniformShift_error {m : ℕ} (q : Fin (m+2) → ℝ) (s : ℝ)
    (hq₀ : ∀ b, 0≤q b) (hq₁ : ∀ b, q b≤1) (hs₀ : 0≤s) (hs₁ : s≤1)
    (hInt : ∀ b, b≠Fin.last (m+1) → q b=s)
    (y : Fin (m+1) → ℝ) (h g K τ D : ℝ) (hh : 0≤h) (hg : 0≤g) (hK : 0≤K)
    (hτ : 0≤τ) (hτ' : τ<1) (hD : g+K≤D)
    (hy : ∀ t ∈ Icc 0 h, ∀ i, |y i+t|≤g+K*τ^pathBondDepth i) :
    let a := 2*(1-s)/3
    let S := ∑ i, y i
    |openPathPotential q (fun i ↦ y i+h)-openPathPotential q y -
      a*(S*h+((m+1 : ℕ) : ℝ)*h^2/2)| ≤
      (pathEnergyBoundaryCost D K τ+(32*pathTaylorConstant D)*((m+1 : ℕ) : ℝ)*g^3)*h := by
  let a := 2*(1-s)/3
  let S := ∑ i, y i
  let N := ((m+1 : ℕ) : ℝ)
  let C := pathEnergyBoundaryCost D K τ+(32*pathTaylorConstant D)*N*g^3
  let F (t : ℝ) := openPathPotential q (fun i ↦ y i+t)-a*(S*t+N*t^2/2)
  have hF (t : ℝ) (ht : t∈Icc 0 h) : ∃ d, HasDerivAt F d t ∧ |d|≤C := by
    let Y (i : Fin (m+1)) := y i+t
    let d := (∑ e, openPathEdgeScore q Y e)-a*(S+N*t)
    have hCube (i : Fin (m+1)) : |Y i|≤D :=
      (abs_le_of_pathBoundaryEnvelope Y hK hτ hτ'.le (hy t ht) i).trans hD
    have hS : (∑ e, Y e)=S+N*t := by
      simp only [Y,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,S,N]
    have hD₁ : HasDerivAt (fun u ↦ openPathPotential q (fun i ↦ y i+u)) (∑ e, openPathEdgeScore q Y e) t := by
      simpa only [Y,Pi.one_apply,mul_one,one_mul] using hasDerivAt_openPathPotential q y (fun _ ↦ 1) t
    have hP : HasDerivAt (fun u : ℝ ↦ a*(S*u+N*u^2/2)) (a*(S+N*t)) t := by
      have H := (((hasDerivAt_id t).const_mul S).fun_add
        ((((hasDerivAt_id t).pow 2).const_mul N).div_const 2)).const_mul a
      convert H using 1
      · funext u
        simp [Pi.pow_apply]
      · change a*(S+N*t)=a*(S*1+N*(2*t^1*1)/2)
        ring
    refine ⟨d,hD₁.fun_sub hP,?_⟩
    have hE := abs_sum_openPathEdgeScore_sub_linear_le q s D Y hq₀ hq₁ hs₀ hs₁ hInt hCube
    rw [hS] at hE
    have hCub := sum_cube_abs_le_pathBoundary hg hK hτ hτ' Y (hy t ht)
    have hCub' := mul_le_mul_of_nonneg_left hCub (show (0 : ℝ)≤8*pathTaylorConstant D by
      positivity [pathTaylorConstant_nonneg D])
    change |d|≤C
    unfold d C pathEnergyBoundaryCost
    have hE' : |(∑ e, openPathEdgeScore q Y e)-a*(S+N*t)| ≤
        8*Real.exp D+2*D+2*D^2+(8*pathTaylorConstant D)*∑ e, |Y e|^3 := hE
    exact hE'.trans ((add_le_add_right hCub' _).trans_eq (by unfold N; ring))
  have H := abs_sub_le_of_derivativeBound_on_segment hh hF
  have h0 : F 0=openPathPotential q y := by simp [F]
  rw [h0] at H
  change _ ≤ C*h
  convert H using 1
  congr 1
  unfold F a S N
  ring

/-- The prefactor gains one half per bond up to the drift error of
Equation (D.3), integrated over the translation. -/
theorem abs_log_kernelReferencePrefactor_uniformShift_error {k m : ℕ}
    (hk : 0<k) (z : ℂ) (θ : ℝ) (y : Fin (m+1) → ℝ)
    (h C : ℝ) (hh : 0≤h)
    (hDrift : ∀ t ∈ Icc 0 h, ∃ a,
      HasDerivAt (fun u : ℝ ↦ Real.log (kernelReferencePrefactor k hk z (fun e ↦ (y e+t)+u) θ)) a 0 ∧
      |a-((m+1 : ℕ) : ℝ)/2|≤((m+1 : ℕ) : ℝ)/32+C) :
    |Real.log (kernelReferencePrefactor k hk z (fun e ↦ y e+h) θ) -
      Real.log (kernelReferencePrefactor k hk z y θ)-((m+1 : ℕ) : ℝ)/2*h| ≤
      (((m+1 : ℕ) : ℝ)/32+C)*h := by
  let N := ((m+1 : ℕ) : ℝ)
  let P (t : ℝ) := Real.log (kernelReferencePrefactor k hk z (fun e ↦ y e+t) θ)
  let F (t : ℝ) := P t-(N/2)*t
  have hF (t : ℝ) (ht : t∈Icc 0 h) : ∃ d, HasDerivAt F d t ∧ |d|≤N/32+C := by
    obtain ⟨a,ha,ha'⟩ := hDrift t ht
    have hd : HasDerivAt (fun u : ℝ ↦ Real.log (kernelReferencePrefactor k hk z
        (fun e ↦ (y e+t)+u) θ)) a (t-t) := by simpa using ha
    have hP : HasDerivAt P a t := by
      convert hd.comp_sub_const t t using 1
      funext u
      unfold P
      congr 2
      funext i
      ring
    exact ⟨a-N/2,hP.fun_sub ((hasDerivAt_id t).const_mul (N/2) |>.congr_deriv (mul_one _)),ha'⟩
  have H := abs_sub_le_of_derivativeBound_on_segment hh hF
  have h0 : F 0=Real.log (kernelReferencePrefactor k hk z y θ) := by simp [F,P]
  rw [h0] at H
  convert H using 1
  congr 1
  unfold F P N
  ring

end NHBandPoisson
