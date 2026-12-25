module

public import NHBandPoisson.PoissonRatioPrefactor
public import NHBandPoisson.GrowingDensityPinnedAnalyticScore

/-! Differentiation of the integrated prefactor on arbitrary lines in increment space.
The omitted coordinate is integrated before taking the derivative. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


private theorem probe_diff_prod {ι : Type} {s : Finset ι} {f : ι → (Fin n → ℝ) → ℝ}
    {y : Fin n → ℝ} (h : ∀ i ∈ s, DifferentiableAt ℝ (f i) y) :
    DifferentiableAt ℝ (fun x ↦ ∏ i ∈ s, f i x) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi ↦ h _ (Finset.mem_insert_of_mem hi))

private theorem probe_diff_div {f g : (Fin n → ℝ) → ℝ} {y : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) (hne : g y ≠ 0) :
    DifferentiableAt ℝ (fun x ↦ f x/g x) y := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.fun_inv hne)

private theorem probe_vertex_diff (r : Fin (n+1)) (y : Fin n → ℝ) :
    DifferentiableAt ℝ (fun x ↦ openPathVertexRatio x r) y := by
  have hL (i : Fin n) : DifferentiableAt ℝ (fun x : Fin n → ℝ ↦
      if i.succ=r then Real.exp (-x i) else 0) y := by
    split <;> fun_prop
  have hR (i : Fin n) : DifferentiableAt ℝ (fun x : Fin n → ℝ ↦
      if i.castSucc=r then Real.exp (x i) else 0) y := by
    split <;> fun_prop
  exact ((differentiableAt_const (1:ℝ)).add (DifferentiableAt.fun_sum fun i _ ↦ hL i)).add
    (DifferentiableAt.fun_sum fun i _ ↦ hR i)

private theorem probe_minor_diff {u v : (Fin n → ℝ) → ℝ} (J E : Finset (Fin 3)) (hJ : J.Nonempty)
    (β q : ℝ) (y : Fin n → ℝ) (hu : DifferentiableAt ℝ u y) (hv : DifferentiableAt ℝ v y) :
    DifferentiableAt ℝ (fun x ↦ maskedReferenceLocalMinor J (u x) (v x) β q E) y := by
  have hN (j : Fin 3) : DifferentiableAt ℝ
      (fun x ↦ maskedShareNumerator J (u x) (v x) j) y := by
    unfold maskedShareNumerator shareNumerator
    split_ifs <;> fun_prop
  have hR (j : Fin 3) : DifferentiableAt ℝ
      (fun x ↦ shareRootRatio (u x) (v x) j) y := by
    unfold shareRootRatio
    split_ifs <;> fun_prop
  have hS (j : Fin 3) : DifferentiableAt ℝ
      (fun x ↦ maskedLocalShare J (u x) (v x) j) y :=
    probe_diff_div (hN j) (DifferentiableAt.fun_sum fun i _ ↦ hN i)
      (maskedShareDenominator_pos J hJ _ _).ne'
  have hSum (P : Finset (Fin 3)) : DifferentiableAt ℝ
      (fun x ↦ ∑ j ∈ P, maskedLocalShare J (u x) (v x) j) y :=
    DifferentiableAt.fun_sum fun j _ ↦ hS j
  exact (probe_diff_prod fun j _ ↦ hR j).mul
    ((hSum Eᶜ).add (((differentiableAt_const (β*q)).mul (hS 1)).mul (hSum E)))

theorem probe_branch_diff (r : Fin (n+1)) (b : Bool) (q : ℝ) (y : Fin n → ℝ) :
    DifferentiableAt ℝ (growingDensityPinnedBranchPrefactor W r b q) y := by
  have hE : DifferentiableAt ℝ (growingDensityPinnedMassExponent r) y := by
    have h (i : Fin n) : DifferentiableAt ℝ (fun x : Fin n → ℝ ↦
        if i.val < r.val then x i else -x i) y := by split <;> fun_prop
    exact probe_diff_div (DifferentiableAt.fun_sum fun i _ ↦ h i) (differentiableAt_const (2:ℝ)) (by norm_num)
  have hI (f : Fin n → Fin (n+1)) (j : Fin (n+1)) :
      DifferentiableAt ℝ (fun x ↦ openPathIncidentLog f x j) y := by
    unfold openPathIncidentLog
    apply DifferentiableAt.fun_sum
    intro i _
    split <;> fun_prop
  have hB (κ : OpenPathEdgeAssignment n) (A : Fin (n+1) → ℕ) (j : Fin (n+1)) :
      DifferentiableAt ℝ (fun x ↦ growingDensityPinnedFixedSignRowFactor W r b A q x κ j) y :=
    probe_minor_diff _ _ ⟨1,one_mem_openPathSlots j⟩ _ _ _ (hI _ _) (hI _ _)
  unfold growingDensityPinnedBranchPrefactor
  refine (hE.exp.mul (probe_vertex_diff r y)).mul (DifferentiableAt.fun_sum fun κ _ ↦ ?_)
  unfold growingDensityPinnedFixedSignTableNormalizer
  refine DifferentiableAt.fun_sum fun T _ ↦ ?_
  unfold growingDensityPinnedFixedSignTableWeight growingDensityPinnedFixedSignTableFactor
  exact (differentiableAt_const _).mul ((differentiableAt_const _).mul
    (probe_diff_prod fun j _ ↦ hB κ _ j))

theorem probe_marginal_log_diff (k : ℕ) (r : Fin (n+1)) {q δ : ℝ} (hδ : 0 < δ)
    (hq : q∈Icc 0 (1-δ)) (hw : 12 ≤ δ*((k:ℝ)+2)) (y : Fin n → ℝ) :
    DifferentiableAt ℝ (fun x ↦ Real.log (growingDensityPinnedMarginalPrefactor k r q x)) y := by
  have hV : DifferentiableAt ℝ (growingDensityIncrementTilt r q) y :=
    probe_diff_div (differentiableAt_const (3*q)) (probe_vertex_diff r y) (openPathVertexRatio_pos _ _).ne'
  have hI (a : ℕ) : DifferentiableAt ℝ
      (fun x ↦ growingDensityPinBetaMoment k a (growingDensityIncrementTilt r q x)) y :=
    (hasDerivAt_growingDensityPinBetaMoment k a _).differentiableAt.comp y hV
  have hB (b : Bool) := probe_branch_diff (W:=k+2) r b q y
  have hP : DifferentiableAt ℝ (growingDensityPinnedMarginalPrefactor k r q) y :=
    ((hB false).mul (hI 1)).add ((hB true).mul ((hI 0).sub (hI 1)))
  exact hP.log (growingDensityPinnedMarginalPrefactor_pos k r hδ hq hw y).ne'

theorem probe_line_deriv {F : (Fin (n+1) → ℝ) → ℝ} (y x : Fin (n+1) → ℝ) (t : ℝ)
    (hF : DifferentiableAt ℝ F (y+t • x)) :
    HasDerivAt (fun s : ℝ ↦ F (y+s • x))
      (∑ i, x i * growingDensityPartialDeriv i F (y+t • x)) t := by
  let z := y+t • x
  let L := fderiv ℝ F z
  have h (w v : Fin (n+1) → ℝ) (s : ℝ) :
      HasDerivAt (fun a : ℝ ↦ w+a • v) v s := by
    simpa using ((hasDerivAt_id' s).smul_const v).const_add w
  have hi (i : Fin (n+1)) : growingDensityPartialDeriv i F z = L (Pi.single i 1) := by
    have he : (fun a : ℝ ↦ openPathCoordinateShift z i a) =
        (fun a : ℝ ↦ z+a • Pi.single i 1) := by
      funext a j
      by_cases hji : j=i <;> simp [openPathCoordinateShift,hji]
    have hD : HasDerivAt (fun a ↦ F (openPathCoordinateShift z i a)) (L (Pi.single i 1)) 0 := by
      have ha := h z (Pi.single i 1) 0
      rw [← he] at ha
      have hF' : HasFDerivAt F L (openPathCoordinateShift z i 0) := by
        rw [openPathCoordinateShift_zero]
        exact hF.hasFDerivAt
      exact hF'.comp_hasDerivAt 0 ha
    rw [growingDensityPartialDeriv_eq_coordinate_deriv i F z hD.differentiableAt,hD.deriv]
  have hx : ∑ i, x i • (Pi.single i 1 : Fin (n+1) → ℝ) = x := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  have hL : L x = ∑ i, x i * growingDensityPartialDeriv i F z := by
    simp_rw [hi,← smul_eq_mul,← map_smul,← map_sum,hx]
  exact hL ▸ (show HasDerivAt (fun s : ℝ ↦ F (y+s • x)) (L x) t from
    hF.hasFDerivAt.comp_hasDerivAt t (h y x t))

end NHBandPoisson

