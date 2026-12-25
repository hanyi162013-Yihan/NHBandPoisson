module

public import NHBandPoisson.KernelGoodTransfer
public import NHBandPoisson.TransferContractionDerivative
public import NHBandPoisson.KernelBalancedWitnessNormalization

/-! Relative drift at one table after summing the orientation signs. -/

@[expose] public section

open scoped Matrix BigOperators

namespace NHBandPoisson

variable {W m k : ℕ}

noncomputable def kernelTableTransferFactor (W : ℕ) (q ε : ℝ) (y : Fin (m+1) → ℝ)
    (x : KernelFullTable (m+1)) (j : Fin m) : TransferFactor (Fin 2) :=
  ⟨kernelTableInterior W q y x j,kernelTableInteriorVariation W q y x j,ε⟩

noncomputable def kernelTableBadTransferCount (W : ℕ) (δ q ε : ℝ)
    (y : Fin (m+1) → ℝ) (x : KernelFullTable (m+1)) : ℕ :=
  (List.ofFn (kernelTableTransferFactor W q ε y x)).countP (fun r ↦ !(kernelGoodTransferFactor δ q ε r))

noncomputable def kernelTransferRunCost (δ : ℝ) : ℝ := 4*(kernelGoodTransferUpper δ/(δ/18))

theorem kernelTransferRunCost_nonneg {δ : ℝ} (hδ : 0 < δ) : 0 ≤ kernelTransferRunCost δ := by
  unfold kernelTransferRunCost
  positivity [kernelGoodTransferUpper_pos hδ]

theorem abs_kernelTableTransferVariation_le (W : ℕ) (δ q ε : ℝ)
    (hδ : 0 < δ) (hq : 0 ≤ q) (hq' : q<1) (hε : 0 ≤ ε)
    (y : Fin (m+1) → ℝ) (x : KernelFullTable (m+1)) (i j : Fin 2) :
    let l := List.ofFn (kernelTableTransferFactor W q ε y x)
    |transferProductVariation l i j| ≤
      (ε*m+kernelTransferRunCost δ+(14+kernelTransferRunCost δ)*kernelTableBadTransferCount W δ q ε y x)*
        transferProduct l i j := by
  let l := List.ofFn (kernelTableTransferFactor W q ε y x)
  let good := kernelGoodTransferFactor δ q ε
  have hmem {r : TransferFactor (Fin 2)} (hr : r ∈ l) :
      ∃ i, kernelTableTransferFactor W q ε y x i=r := List.mem_ofFn.mp hr
  have h (r : TransferFactor (Fin 2)) (hr : r ∈ l) (i j : Fin 2) : 0 ≤ r.matrix i j := by
    obtain ⟨a,rfl⟩ := hmem hr
    exact kernelTableInterior_nonneg q hq y x a i j
  have hError (r : TransferFactor (Fin 2)) (hr : r ∈ l) : r.relativeError = ε := by
    obtain ⟨a,rfl⟩ := hmem hr
    rfl
  have hBad (r : TransferFactor (Fin 2)) (hr : r∈l) (i j : Fin 2) : |r.derivative i j| ≤ 14*r.matrix i j := by
    obtain ⟨a,rfl⟩ := hmem hr
    exact abs_kernelTableInteriorVariation_le q hq y x a i j
  have H := abs_transferVariation_le_badCount (kernelReferenceGenerator q) l good
    (kernelGoodTransferUpper δ/(δ/18)) 1 ε 14
    (div_nonneg (kernelGoodTransferUpper_pos hδ).le (by positivity)) zero_le_one hε
    (abs_kernelReferenceGenerator_le_one hq hq') h
    (fun r _ hn i j k ↦ (kernelGoodTransferFactor_compare hδ hn i j k).1)
    (fun r _ hn i j k ↦ (kernelGoodTransferFactor_compare hδ hn i j k).2)
    (fun r hr _ ↦ hError r hr)
    (fun r hr hn i j ↦ by rw [hError r hr]; exact (kernelGoodTransferFactor_spec.mp hn i j).2.2)
    (fun r hr _ ↦ hBad r hr) i j
  norm_num [kernelTransferRunCost,l,kernelTableBadTransferCount,good] at H ⊢
  exact H

noncomputable def kernelTableDriftCost (W : ℕ) (δ q ε : ℝ)
    (y : Fin (m+1) → ℝ) (x : KernelFullTable (m+1)) : ℝ :=
  ε*m+(14+kernelTransferRunCost δ)*(1+kernelTableBadTransferCount W δ q ε y x)

theorem exists_kernelReferenceSignSum_derivative (a d : Fin W) (z : ℂ) (δ ε : ℝ)
    (hδ : 0 < δ) (hz : ‖z‖^2<1) (hε : 0 ≤ ε) (y : Fin (m+1) → ℝ) (x : KernelFullTable (m+1)) :
    ∃ D : ℝ, HasDerivAt (fun s : ℝ ↦ kernelReferenceSignSum a d z (fun e ↦ y e+s) x) D 0 ∧
      |D| ≤ kernelTableDriftCost W δ (‖z‖^2) ε y x * kernelReferenceSignSum a d z y x := by
  let q := ‖z‖^2
  let Y (s : ℝ) (e : Fin (m+1)) := y e+s
  let A (s : ℝ) := kernelTableStart a d z (Y s) x
  let B (s : ℝ) := kernelTableEnd a d z (Y s) x
  let T (j : Fin m) (s : ℝ) := kernelTableInterior W q (Y s) x j
  let M (s : ℝ) := (List.ofFn (fun j ↦ T j s)).prod
  let l := List.ofFn (kernelTableTransferFactor W q ε y x)
  let F := kernelForcedEndpointFactor a d x.1
  let C := ε*m+kernelTransferRunCost δ+(14+kernelTransferRunCost δ)*kernelTableBadTransferCount W δ q ε y x
  have hY : Y 0 = y := funext fun _ ↦ add_zero _
  have hM : M 0=transferProduct l := by
    simp only [M,T,l,hY,transferProduct,List.map_ofFn,Function.comp_def,kernelTableTransferFactor]
  choose α hα hα' using exists_kernelTableStart_derivative a d z y x
  choose β hβ hβ' using exists_kernelTableEnd_derivative a d z y x
  have hA i : 0 ≤ A 0 i := by simp only [A,hY]; exact kernelTableStart_nonneg a d z y x i
  have hB i : 0 ≤ B 0 i := by simp only [B,hY]; exact kernelTableEnd_nonneg a d z y x i
  have hα₂ i : |α i| ≤ 7*A 0 i := by simpa only [A,hY] using hα' i
  have hβ₂ i : |β i| ≤ 7*B 0 i := by simpa only [B,hY] using hβ' i
  have hNonneg (i j : Fin 2) : 0 ≤ M 0 i j := by
    rw [hM]
    apply transferProduct_apply_nonneg
    intro r hr i j
    obtain ⟨p,rfl⟩ := List.mem_ofFn.mp hr
    exact kernelTableInterior_nonneg q (sq_nonneg _) y x p i j
  have hDeriv (i j : Fin 2) : HasDerivAt (fun s ↦ M s i j) (transferProductVariation l i j) 0 := by
    have H := hasDerivAt_ofFn_transferProduct_entry T (kernelTableInteriorVariation W q y x) 0 ε
      (hasDerivAt_kernelTableInterior W q y x) i j
    change HasDerivAt (fun s ↦ M s i j)
      (transferProductVariation (List.ofFn (fun a ↦
        ⟨kernelTableInterior W q y x a,kernelTableInteriorVariation W q y x a,ε⟩)) i j) 0
    simpa only [M,T,hY] using H
  have hD (i j : Fin 2) : |transferProductVariation l i j| ≤ C*M 0 i j := by
    rw [hM]
    exact abs_kernelTableTransferVariation_le W δ q ε hδ (sq_nonneg _) hz hε y x i j
  obtain ⟨D,hD₁,hD₂⟩ := exists_transferContraction_derivative A B M α β (transferProductVariation l)
    0 7 7 C hA hB hNonneg hα hβ hDeriv hα₂ hβ₂ hD
  have hEq (s : ℝ) : kernelReferenceSignSum a d z (Y s) x = F*((A s ᵥ* M s) ⬝ᵥ B s) :=
    kernelReferenceSignSum_eq_transfer a d z (Y s) x
  have h0 : kernelReferenceSignSum a d z y x = F*((A 0 ᵥ* M 0) ⬝ᵥ B 0) := hY ▸ hEq 0
  have hF : 0 ≤ F := kernelForcedEndpointFactor_nonneg _ _ _
  refine ⟨F*D, ?_, ?_⟩
  · change HasDerivAt (fun s ↦ kernelReferenceSignSum a d z (Y s) x) (F*D) 0
    simpa only [hEq] using hD₁.const_mul F
  · rw [abs_mul,abs_of_nonneg hF,h0]
    have H := mul_le_mul_of_nonneg_left hD₂ hF
    refine H.trans_eq ?_
    unfold C kernelTableDriftCost
    ring

/-- The angle mixture has the same bound as its two endpoint branches. -/
theorem exists_kernelReferenceTableAngleWeight_derivative (hk : 0 < k) (z : ℂ) (δ ε : ℝ)
    (hδ : 0 < δ) (hz : ‖z‖^2<1) (hε : 0 ≤ ε) (y : Fin (m+1) → ℝ) (x : KernelFullTable (m+1))
    (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ≤1) :
    ∃ D : ℝ, HasDerivAt (fun s : ℝ ↦ kernelReferenceTableAngleWeight k hk z (fun e ↦ y e+s) θ x) D 0 ∧
      |D|≤kernelTableDriftCost (k+1) δ (‖z‖^2) ε y x * kernelReferenceTableAngleWeight k hk z y θ x := by
  obtain ⟨d,hd,hd'⟩ := exists_kernelReferenceSignSum_derivative (0 : Fin (k+1)) 0 z δ ε hδ hz hε y x
  obtain ⟨e,he,he'⟩ := exists_kernelReferenceSignSum_derivative 0 (kernelReferenceTransverseIndex k hk)
    z δ ε hδ hz hε y x
  refine ⟨θ*d+(1-θ)*e,(hd.const_mul θ).add (he.const_mul (1-θ)),?_⟩
  refine (abs_add_le ..).trans ?_
  have hθ₂ : 0 ≤ 1-θ := sub_nonneg.mpr hθ'
  rw [abs_mul,abs_mul,abs_of_nonneg hθ,abs_of_nonneg hθ₂]
  exact (add_le_add (mul_le_mul_of_nonneg_left hd' hθ) (mul_le_mul_of_nonneg_left he' hθ₂)).trans_eq (by
    unfold kernelReferenceTableAngleWeight
    ring)

end NHBandPoisson
