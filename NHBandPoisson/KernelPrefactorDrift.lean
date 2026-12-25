module

public import NHBandPoisson.KernelTerminalMixtureDrift

/-! The actual Appendix D prefactor has its prescribed bulk drift. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {k m : ℕ}

theorem openPathVertexRatio_end (y : Fin (m+1) → ℝ) :
    openPathVertexRatio y (Fin.last (m+1)) = 1+Real.exp (-y (Fin.last m)) := by
  unfold openPathVertexRatio
  have hR : openPathVertexRight y (Fin.last (m+1))=0 := by simp [openPathVertexRight]
  rw [hR,add_zero,← Fin.succ_last,openPathVertexLeft_succ]

theorem hasDerivAt_log_openPathPrefactorMass (y : Fin (m+1) → ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (openPathPrefactorMass (fun e ↦ y e+t)))
      (((m+1 : ℕ) : ℝ)/2-
        Real.exp (-y (Fin.last m))/(1+Real.exp (-y (Fin.last m)))) 0 := by
  let v := y (Fin.last m)
  have hExp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(v+t))) (-Real.exp (-v)) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add v).neg.exp)
  have hTerm := (hExp.const_add 1).log (by positivity)
  have hS : HasDerivAt (fun t : ℝ ↦ (∑ e : Fin (m+1), (y e+t))/2) (((m+1 : ℕ) : ℝ)/2) 0 := by
    have hSum := HasDerivAt.fun_sum (u := Finset.univ) fun e _ ↦ (hasDerivAt_id (0 : ℝ)).const_add (y e)
    simpa using hSum.div_const 2
  have hEq (t : ℝ) : Real.log (openPathPrefactorMass (fun e ↦ y e+t)) =
      (∑ e : Fin (m+1), (y e+t))/2+Real.log (1+Real.exp (-(v+t))) := by
    unfold openPathPrefactorMass
    rw [openPathVertexRatio_end,Real.log_mul (Real.exp_ne_zero _) (by positivity),Real.log_exp]
  simp only [hEq]
  simpa only [v,add_zero,neg_div,sub_eq_add_neg] using hS.fun_add hTerm

/-- The bulk prefactor drift can be estimated to any fixed relative tolerance. -/
theorem kernelReferencePrefactor_bulkDrift_of_tolerance (δ D ε₀ : ℝ) (hδ : 0 < δ) (hδ' : δ≤1) (hD : 0 ≤ D) (hε₀ : 0 < ε₀) :
    ∃ η > 0, ∃ C ≥ 0, ∃ B ≥ 0, ∃ W₀ : ℕ, ∀ k ≥ W₀, ∀ (hk : 0 < k)
      (z : ℂ) (_hz : ‖z‖^2≤1-δ) (m : ℕ) (y : Fin (m+1) → ℝ), (∀ i, |y i|≤D) →
      ∀ θ : ℝ, 0 ≤ θ → θ≤1 →
      ∃ a, HasDerivAt (fun t : ℝ ↦ Real.log (kernelReferencePrefactor k hk z (fun e ↦ y e+t) θ)) a 0 ∧
        |a-((m+1 : ℕ) : ℝ)/2| ≤ ε₀*((m+1 : ℕ) : ℝ)+C+B*kernelLargeIncrementCount η y := by
  let ε : ℝ := ε₀/4
  let M := 14+kernelTransferRunCost δ
  let τ : ℝ := ε₀/(8*M)
  have hM : 0 < M := by
    unfold M
    linarith only [kernelTransferRunCost_nonneg hδ]
  have hε : 0 < ε := by unfold ε; positivity
  have hτ : 0 < τ := by unfold τ; positivity
  obtain ⟨η,hη,hη',hCount⟩ := kernelTableBadTransferCount_le hδ hδ' hε
  obtain ⟨W₀,hMean⟩ := kernelNormalizedTable_expectedBad_eventually_le δ D η τ hδ hD hη hη' hτ
  let L := 64*Real.log 3/η^2
  let C := 1+M*(2+2*L)
  let B := 2*M
  refine ⟨η,hη,C,?_,B,by unfold B; positivity,W₀,?_⟩
  · unfold C L
    positivity [Real.log_pos (by norm_num : (1 : ℝ)<3)]
  intro k hk₀ hk z hz m y hy θ hθ hθ'
  have hq : ‖z‖^2<1 := by linarith only [hz,hδ]
  obtain ⟨a,ha,ha'⟩ := exists_log_kernelReferenceTerminalMixture_derivative hk z δ ε η hδ hq hε.le
    y θ hθ hθ' (hCount (k+1) (‖z‖^2) (by omega) (sq_nonneg _) hz m y)
  have hE := hMean k hk₀ (m+1) hk z hz y hy θ hθ hθ'
  let R := Real.exp (-y (Fin.last m))/(1+Real.exp (-y (Fin.last m)))
  have hR : 0≤R := by unfold R; positivity
  have hR' : R≤1 := by
    unfold R
    apply div_le_one_of_le₀ _ (by positivity)
    linarith
  have hEq (t : ℝ) : Real.log (kernelReferencePrefactor k hk z (fun e ↦ y e+t) θ) =
      Real.log (openPathPrefactorMass (fun e ↦ y e+t))+
      Real.log (kernelReferenceTerminalMixture k hk z (fun e ↦ y e+t) θ) := by
    unfold kernelReferencePrefactor
    exact Real.log_mul (openPathPrefactorMass_pos _).ne'
      (kernelReferenceTerminalMixture_pos hk z _ θ hθ hθ').ne'
  refine ⟨(((m+1 : ℕ) : ℝ)/2-R)+a,by simpa only [hEq] using (hasDerivAt_log_openPathPrefactorMass y).fun_add ha,?_⟩
  rw [show ((m+1 : ℕ) : ℝ)/2-R+a-((m+1 : ℕ) : ℝ)/2 = a-R by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hR]
  let X : ℝ := ∑ x ∈ kernelFeasibleTables (k+1) (m+1), kernelNormalizedTableWeight k hk z y θ x *
    kernelReferenceTableBadCount (k+1) (‖z‖^2) η x
  let P := kernelLargeIncrementCount η y
  have hX : X ≤ L+τ*((m+1+1 : ℕ) : ℝ) := hE
  have hMR := mul_le_mul_of_nonneg_left hX (show 0≤2*M by positivity)
  have hCoeff : 2*M*τ=ε₀/4 := by
    unfold τ
    field_simp [hM.ne']
    norm_num
  have hCoeff' : ε*(m : ℝ)+(2*M)*(τ*((m+1+1 : ℕ) : ℝ)) ≤ ε₀*((m+1 : ℕ) : ℝ) := by
    rw [← mul_assoc,hCoeff]
    push_cast
    unfold ε
    nlinarith only [hε₀, mul_nonneg hε₀.le (show 0≤(m : ℝ) by positivity)]
  have hA : |a| ≤ ε*(m : ℝ)+M*(2+2*P+2*X) := ha'
  calc
    |a|+R ≤ (ε*(m : ℝ)+M*(2+2*P+2*X))+1 := add_le_add hA hR'
    _ = (ε*(m : ℝ)+C-L*B+B*P)+(2*M)*X := by unfold C B; ring
    _ ≤ (ε*(m : ℝ)+C-L*B+B*P)+(2*M)*(L+τ*((m+1+1 : ℕ) : ℝ)) :=
      add_le_add_right hMR _
    _ = (ε*(m : ℝ)+(2*M)*(τ*((m+1+1 : ℕ) : ℝ)))+C+B*P := by unfold B; ring
    _ ≤ _ := add_le_add (add_le_add hCoeff' le_rfl) le_rfl

/-- On bounded profiles the drift error is at most one thirty-second of
the path length, a uniform constant, and a cost per large increment. -/
theorem kernelReferencePrefactor_bulkDrift (δ D : ℝ) (hδ : 0 < δ) (hδ' : δ≤1) (hD : 0 ≤ D) :
    ∃ η > 0, ∃ C ≥ 0, ∃ B ≥ 0, ∃ W₀ : ℕ, ∀ k ≥ W₀, ∀ (hk : 0 < k)
      (z : ℂ) (_hz : ‖z‖^2≤1-δ) (m : ℕ) (y : Fin (m+1) → ℝ), (∀ i, |y i|≤D) →
      ∀ θ : ℝ, 0 ≤ θ → θ≤1 →
      ∃ a, HasDerivAt (fun t : ℝ ↦ Real.log (kernelReferencePrefactor k hk z (fun e ↦ y e+t) θ)) a 0 ∧
        |a-((m+1 : ℕ) : ℝ)/2| ≤ ((m+1 : ℕ) : ℝ)/32+C+B*kernelLargeIncrementCount η y := by
  obtain ⟨η,hη,C,hC,B,hB,W₀,h⟩ := kernelReferencePrefactor_bulkDrift_of_tolerance δ D (1/32)
    hδ hδ' hD (by norm_num)
  refine ⟨η,hη,C,hC,B,hB,W₀,?_⟩
  intro k hk₀ hk z hz m y hy θ hθ hθ'
  obtain ⟨a,ha,ha'⟩ := h k hk₀ hk z hz m y hy θ hθ hθ'
  refine ⟨a,ha,ha'.trans_eq ?_⟩
  ring

end NHBandPoisson
