module

public import NHBandPoisson.GrowingDensityPinnedTableFactors
public import NHBandPoisson.KernelLocalDerivative

/-! A shift of one log increment differentiates exactly the two
incident row factors. The same uniform log-slope bound applies in
both branches, including on atypical tables. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

def growingDensityLogShift {n : ℕ} (y : Fin n → ℝ) (e : Fin n) (t : ℝ) (i : Fin n) : ℝ :=
  y i+if i=e then t else 0

@[simp] theorem growingDensityLogShift_zero {n : ℕ} (y : Fin n → ℝ) (e : Fin n) :
    growingDensityLogShift y e 0=y := by
  funext i
  simp [growingDensityLogShift]

theorem openPathIncidentLog_growingDensityLogShift {n : ℕ} (f : Fin n → Fin (n+1))
    (y : Fin n → ℝ) (e : Fin n) (i : Fin (n+1)) (t : ℝ) :
    openPathIncidentLog f (growingDensityLogShift y e t) i=
      openPathIncidentLog f y i+(if f e=i then (1:ℝ) else 0)*t := by
  unfold openPathIncidentLog growingDensityLogShift
  have h (j : Fin n) :
      (if f j=i then y j+(if j=e then t else 0) else 0)=
        (if f j=i then y j else 0)+(if j=e then (if f e=i then (1:ℝ) else 0)*t else 0) := by
    by_cases he : j=e
    · subst j
      split <;> simp
    · by_cases hj : f j=i <;> simp [he,hj]
  simp_rw [h,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

def growingDensityMaskedRowLogScore (J E : Finset (Fin 3)) (x y β q u v : ℝ) : ℝ :=
  deriv (fun t : ℝ ↦ Real.log (maskedReferenceLocalMinor J (x+u*t) (y+v*t) β q E)) 0

theorem hasDerivAt_growingDensityMaskedRowLogScore (J E : Finset (Fin 3))
    (hJ : 1∈J) (hE : 1∉E) (x y β q u v : ℝ) (hβ : 0≤β) (hq : 0≤q) :
    HasDerivAt (fun t : ℝ ↦ Real.log (maskedReferenceLocalMinor J (x+u*t) (y+v*t) β q E))
      (growingDensityMaskedRowLogScore J E x y β q u v) 0 := by
  have hf := differentiableAt_maskedReferenceLocalMinor J E ⟨1,hJ⟩ x y u v β q 0
  have hpos : 0<maskedReferenceLocalMinor J (x+u*0) (y+v*0) β q E :=
    maskedReferenceLocalMinor_pos J hJ _ _ hβ hq hE
  exact (hf.log hpos.ne').hasDerivAt

theorem abs_growingDensityMaskedRowLogScore_le (J E : Finset (Fin 3))
    (hJ : 1∈J) (hE : 1∉E) (x y β q u v : ℝ) (hβ : 0≤β) (hq : 0≤q) :
    |growingDensityMaskedRowLogScore J E x y β q u v|≤7*(|u|+|v|) := by
  let F (t : ℝ) := maskedReferenceLocalMinor J (x+u*t) (y+v*t) β q E
  have hf : DifferentiableAt ℝ F 0 := differentiableAt_maskedReferenceLocalMinor J E ⟨1,hJ⟩ x y u v β q 0
  have hF : 0<F 0 := maskedReferenceLocalMinor_pos J hJ _ _ hβ hq hE
  change |deriv (fun t ↦ Real.log (F t)) 0|≤_
  rw [(hf.hasDerivAt.log hF.ne').deriv,abs_div,abs_of_pos hF]
  apply (div_le_iff₀ hF).mpr
  simpa only [F,mul_zero,add_zero] using
    abs_deriv_maskedReferenceLocalMinor_le J E hJ hE x y u v β q hβ hq

variable {n : ℕ}

def growingDensityPinnedRowLogScore (W : ℕ) (r : Fin (n+1)) (b : Bool) (A : Fin (n+1) → ℕ)
    (q : ℝ) (y : Fin n → ℝ) (κ : OpenPathEdgeAssignment n) (e : Fin n) (i : Fin (n+1)) : ℝ :=
  growingDensityMaskedRowLogScore (openPathSlots i) (kernelOrientationSlots κ i)
    (openPathIncidentLog Fin.succ y i) (openPathIncidentLog Fin.castSucc y i)
    (growingDensityPinnedReferenceBeta W r b A i) q
    (if e.succ=i then 1 else 0) (if e.castSucc=i then 1 else 0)

theorem growingDensityPinnedReferenceBeta_nonneg (W : ℕ) (r : Fin (n+1)) (b : Bool)
    (A : Fin (n+1) → ℕ) (i : Fin (n+1)) : 0≤growingDensityPinnedReferenceBeta W r b A i := by
  unfold growingDensityPinnedReferenceBeta
  split <;> positivity

theorem growingDensityPinnedFixedSignRowFactor_pos (W : ℕ) (r : Fin (n+1)) (b : Bool)
    (A : Fin (n+1) → ℕ) (q : ℝ) (hq : 0≤q) (y : Fin n → ℝ) (κ : OpenPathEdgeAssignment n)
    (i : Fin (n+1)) : 0<growingDensityPinnedFixedSignRowFactor W r b A q y κ i :=
  maskedReferenceLocalMinor_pos _ (one_mem_openPathSlots i) _ _
    (growingDensityPinnedReferenceBeta_nonneg W r b A i) hq (center_notMem_kernelOrientationSlots κ i)

theorem hasDerivAt_growingDensityPinnedRowLogScore (W : ℕ) (r : Fin (n+1)) (b : Bool)
    (A : Fin (n+1) → ℕ) (q : ℝ) (hq : 0≤q) (y : Fin n → ℝ) (κ : OpenPathEdgeAssignment n)
    (e : Fin n) (i : Fin (n+1)) :
    HasDerivAt (fun t : ℝ ↦ Real.log
      (growingDensityPinnedFixedSignRowFactor W r b A q (growingDensityLogShift y e t) κ i))
      (growingDensityPinnedRowLogScore W r b A q y κ e i) 0 := by
  unfold growingDensityPinnedRowLogScore growingDensityPinnedFixedSignRowFactor
  simpa only [openPathIncidentLog_growingDensityLogShift] using hasDerivAt_growingDensityMaskedRowLogScore
    (openPathSlots i) (kernelOrientationSlots κ i) (one_mem_openPathSlots i)
    (center_notMem_kernelOrientationSlots κ i) (openPathIncidentLog Fin.succ y i)
    (openPathIncidentLog Fin.castSucc y i) (growingDensityPinnedReferenceBeta W r b A i) q
    (if e.succ=i then 1 else 0) (if e.castSucc=i then 1 else 0)
    (growingDensityPinnedReferenceBeta_nonneg W r b A i) hq

theorem growingDensityPinnedRowLogScore_eq_zero_of_not_incident (W : ℕ) (r : Fin (n+1))
    (b : Bool) (A : Fin (n+1) → ℕ) (q : ℝ) (y : Fin n → ℝ) (κ : OpenPathEdgeAssignment n)
    (e : Fin n) (i : Fin (n+1)) (h₁ : i≠e.succ) (h₂ : i≠e.castSucc) :
    growingDensityPinnedRowLogScore W r b A q y κ e i=0 := by
  simp [growingDensityPinnedRowLogScore,growingDensityMaskedRowLogScore,Ne.symm h₁,Ne.symm h₂]

theorem abs_growingDensityPinnedRowLogScore_le (W : ℕ) (r : Fin (n+1)) (b : Bool)
    (A : Fin (n+1) → ℕ) (q : ℝ) (hq : 0≤q) (y : Fin n → ℝ) (κ : OpenPathEdgeAssignment n)
    (e : Fin n) (i : Fin (n+1)) :
    |growingDensityPinnedRowLogScore W r b A q y κ e i|≤7 := by
  unfold growingDensityPinnedRowLogScore
  have h := abs_growingDensityMaskedRowLogScore_le (openPathSlots i) (kernelOrientationSlots κ i)
    (one_mem_openPathSlots i) (center_notMem_kernelOrientationSlots κ i) (openPathIncidentLog Fin.succ y i)
    (openPathIncidentLog Fin.castSucc y i) (growingDensityPinnedReferenceBeta W r b A i) q
    (if e.succ=i then 1 else 0) (if e.castSucc=i then 1 else 0)
    (growingDensityPinnedReferenceBeta_nonneg W r b A i) hq
  have hNe : e.succ≠e.castSucc := by simp [Fin.ext_iff]
  by_cases h₁ : e.succ=i
  · have h₂ : e.castSucc≠i := fun h' ↦ hNe (h₁.trans h'.symm)
    simpa [h₁,h₂] using h
  · by_cases h₂ : e.castSucc=i
    · simpa [h₁,h₂] using h
    · simp [h₁,h₂,growingDensityMaskedRowLogScore]

end NHBandPoisson
