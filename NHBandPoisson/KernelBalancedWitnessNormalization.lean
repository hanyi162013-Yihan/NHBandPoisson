module

public import NHBandPoisson.KernelBalancedWitnessProbability

/-! The balanced table gives a uniform lower bound for the actual
angle-dependent allocation normalizer. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {W k n : ℕ}

theorem kernelBalancedWitness_endpointFactor_lower (hW : 2 ≤ W) (a d : Fin W) (q δ : ℝ)
    (hq : 0 ≤ q) (hδ : 0 < δ) (hq' : q≤1-δ) (hLarge : 6 ≤ δ*(W : ℝ)) :
    δ/2 ≤ kernelForcedEndpointFactor a d (kernelBalancedWitness W n q).1 := by
  let L := kernelBalancedLevel W q
  let A := W-L
  have hA : δ*(W : ℝ)≤(A : ℝ) := kernelBalancedUnforced_ge (by omega : 0 < W) hq hδ hq'
  have hA6 : (6 : ℝ) ≤ A := hLarge.trans hA
  unfold kernelForcedEndpointFactor
  by_cases h : a=d
  · rw [ite_eq_left h]
    linarith
  · rw [ite_eq_right h]
    change δ/2 ≤ ((W-1-L : ℕ) : ℝ) / ((W-1 : ℕ) : ℝ)
    have hDen : (0 : ℝ) < ((W-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < W-1 by omega)
    apply (le_div_iff₀ hDen).mpr
    have hA1 : 1 ≤ A := by exact_mod_cast (show (1 : ℝ) ≤ A by linarith)
    rw [show W-1-L=A-1 by unfold A; omega, Nat.cast_sub hA1,Nat.cast_sub (show 1≤W by omega),Nat.cast_one]
    nlinarith only [hδ,hA,hA6]

theorem kernelBalancedWitness_signSum_lower (hW : 2 ≤ W) (a d : Fin W) (z : ℂ) (δ D : ℝ)
    (hδ : 0 < δ) (hz : ‖z‖^2≤1-δ) (hLarge : 6 ≤ δ*(W : ℝ))
    (hD : 0 ≤ D) (y : Fin n → ℝ) (hy : ∀ i, |y i|≤D) :
    (δ/2)*((δ/6)^n*(Real.exp (-3*D)/3)^(n+1)) ≤
      kernelReferenceSignSum a d z y (kernelBalancedWitness W n (‖z‖^2)) := by
  let q := ‖z‖^2
  let x := kernelBalancedWitness W n q
  let r := kernelBalancedOrientation n
  let A := kernelFullRowCapacity W x.1
  let f (κ : OpenPathEdgeAssignment n) := if ∀ i j, pathMarkedCells κ i j ≤ x.2 i j then
    kernelNormalizedMarkProduct W κ x.2 * kernelReferenceLocalProduct a d z A y κ else 0
  have hQ : 0 ≤ q := sq_nonneg _
  have hA := kernelBalancedUnforced_ge (by omega : 0 < W) hQ hδ hz
  have ha3 : 3 ≤ W-kernelBalancedLevel W q := by exact_mod_cast (show (3 : ℝ) ≤ ((W-kernelBalancedLevel W q : ℕ) : ℝ) by linarith only [hA,hLarge])
  have hR : ∀ i j, pathMarkedCells r i j ≤ x.2 i j := kernelBalancedWitness_containsMarks W q ha3
  have hη := kernelBalancedWitness_endpointFactor_lower (n := n) hW a d q δ hQ hδ hz hLarge
  have hm := kernelBalancedWitness_marks_lower (by omega : 0 < W) q δ hQ hδ hz hLarge (n := n)
  have hZ : ‖z‖^2≤1 := by linarith only [hz,hδ]
  have hLoc := (kernelReferenceLocalProduct_envelope a d z hZ A y r D hD hy).1
  have hF : (δ/6)^n*(Real.exp (-3*D)/3)^(n+1) ≤ f r := by
    unfold f
    rw [ite_eq_left hR]
    exact mul_le_mul hm hLoc (by positivity) (kernelNormalizedMarkProduct_nonneg W r x.2)
  have hnn (κ : OpenPathEdgeAssignment n) : 0 ≤ f κ := by
    unfold f
    split
    · exact mul_nonneg (kernelNormalizedMarkProduct_nonneg W κ x.2) (kernelReferenceLocalProduct_pos a d z A y κ).le
    · exact le_rfl
  have hSum : f r ≤ ∑ κ : OpenPathEdgeAssignment n, f κ := Finset.single_le_sum (fun κ _ ↦ hnn κ) (Finset.mem_univ r)
  change _ ≤ kernelForcedEndpointFactor a d x.1 * ∑ κ : OpenPathEdgeAssignment n, f κ
  exact mul_le_mul hη (hF.trans hSum) (by positivity) (kernelForcedEndpointFactor_nonneg a d x.1)

noncomputable def kernelBalancedNormalizerLower (W n : ℕ) (δ D : ℝ) : ℝ :=
  ((Real.exp (-11)/((W : ℝ)+1)^4)^(n+1) * (1/3 : ℝ)^(W*2)) *
    ((δ/2)*((δ/6)^n*(Real.exp (-3*D)/3)^(n+1)))

theorem kernelBalancedNormalizerLower_pos (W n : ℕ) (δ D : ℝ) (hδ : 0 < δ) :
    0 < kernelBalancedNormalizerLower W n δ D := by
  unfold kernelBalancedNormalizerLower
  positivity

theorem kernelReferenceTableAngleWeight_nonneg (hk : 0 < k) (z : ℂ) (y : Fin n → ℝ)
    (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ≤1) (x : KernelFullTable n) :
    0 ≤ kernelReferenceTableAngleWeight k hk z y θ x := by
  unfold kernelReferenceTableAngleWeight
  exact add_nonneg (mul_nonneg hθ (kernelReferenceSignSum_nonneg _ _ z y x))
    (mul_nonneg (sub_nonneg.mpr hθ') (kernelReferenceSignSum_nonneg _ _ z y x))

/-- Uniform in the endpoint angle, the actual allocation normalizer is
bounded below by an explicit reference-witness probability. -/
theorem kernelReferenceTerminalMixture_lower (hk : 0 < k) (z : ℂ) (δ D : ℝ)
    (hδ : 0 < δ) (hz : ‖z‖^2≤1-δ) (hLarge : 6 ≤ δ*((k+1 : ℕ) : ℝ))
    (hD : 0 ≤ D) (y : Fin n → ℝ) (hy : ∀ i, |y i|≤D) (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ≤1) :
    kernelBalancedNormalizerLower (k+1) n δ D ≤ kernelReferenceTerminalMixture k hk z y θ := by
  let W := k+1
  let q := ‖z‖^2
  let x := kernelBalancedWitness W n q
  let a : Fin W := 0
  let d : Fin W := kernelReferenceTransverseIndex k hk
  let L := (δ/2)*((δ/6)^n*(Real.exp (-3*D)/3)^(n+1))
  have hW : 2 ≤ W := by unfold W; omega
  have hQ : 0 ≤ q := sq_nonneg _
  have hq' : q<1 := by unfold q; linarith only [hδ,hz]
  have hA := kernelBalancedUnforced_ge (by omega : 0 < W) hQ hδ hz
  have ha3 : 3 ≤ W-kernelBalancedLevel W q := by exact_mod_cast (show (3 : ℝ) ≤ ((W-kernelBalancedLevel W q : ℕ) : ℝ) by linarith only [hA,hLarge])
  have hx : x∈kernelFeasibleTables W n := kernelBalancedWitness_feasible (by omega) q hQ hq' ha3
  have hD0 := kernelBalancedWitness_signSum_lower hW a a z δ D hδ hz hLarge hD y hy
  have hD1 := kernelBalancedWitness_signSum_lower hW a d z δ D hδ hz hLarge hD y hy
  have hAweight : L ≤ kernelReferenceTableAngleWeight k hk z y θ x := by
    unfold kernelReferenceTableAngleWeight
    calc
      _ = θ*L+(1-θ)*L := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hD0 hθ) (mul_le_mul_of_nonneg_left hD1 (sub_nonneg.mpr hθ'))
  have hRef := kernelBalancedWitness_referenceWeight_lower (by omega : 0 < W) q hQ hq' ha3 (n := n)
  have hNN (b : KernelFullTable n) : 0 ≤ kernelFeasibleTableReferenceWeight W q b :=
    kernelReferenceTableProduct_nonneg (by positivity) _ _ _
  have hpoint : kernelBalancedNormalizerLower (k+1) n δ D ≤
      kernelFeasibleTableReferenceWeight W q x * kernelReferenceTableAngleWeight k hk z y θ x := by
    unfold kernelBalancedNormalizerLower
    exact mul_le_mul hRef hAweight (by positivity) (hNN x)
  rw [kernelReferenceTerminalMixture_eq_feasibleTableSum]
  exact hpoint.trans (Finset.single_le_sum (fun b _ ↦ mul_nonneg (hNN b)
    (kernelReferenceTableAngleWeight_nonneg hk z y θ hθ hθ' b)) hx)

end NHBandPoisson
