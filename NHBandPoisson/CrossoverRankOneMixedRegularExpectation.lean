module

public import NHBandPoisson.CrossoverRankOneMixedRegularGrades
public import NHBandPoisson.CrossoverRankOneMixedReferenceWeight
public import NHBandPoisson.CrossoverRankOneMixedReferenceGradeMeasurable

/-! The integrated regular mixed determinant is bounded in flat units
by summing its factorially dominated grades. -/

@[expose] public noncomputable section

open Matrix Polynomial MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 2800000 in
theorem exists_integral_norm_crossoverRankOneMixedReferencePolynomial_eval_le
    {δ T : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hT : 0<T) :
    ∃ ρ₀ d₀ r A B C D : ℝ, 0<ρ₀ ∧ 0<d₀ ∧ 0<r ∧ r<1 ∧
      0<A ∧ 0<B ∧ 0<C ∧ 0<D ∧ ∃ N : ℕ, ∀ k≥N,
      ∀ l : ℕ, 3≤l+1 → ((l+1:ℕ):ℝ)/((k+1:ℕ):ℝ)≤T →
      ∀ a z : ℂ, δ≤1-‖a‖^2 → δ≤1-‖z‖^2 → |‖z‖^2-‖a‖^2|≤d₀ →
      ∀ m : ℤ, ∀ ρ : ℝ, 0<ρ → ρ≤ρ₀ →
      let L := ((l+1:ℕ):ℝ)
      let W := ((k+1:ℕ):ℝ)
      let d := crossoverRankOneWindingMean (l+1) m
      let ν := crossoverGaussianBlockLaw (l+1)
      let P := crossoverRankOneMixedReferencePolynomial (l:=l) ρ k a z m
      Integrable (fun v ↦ (P v).eval 1) (ν.prod ν) ∧
        (∫ v,‖(P v).eval 1‖ ∂ν.prod ν) ≤ A*Real.exp
          (C*L*(|‖z‖^2-‖a‖^2|+r^(k+1))+B*L*‖z-a‖+D*(L/W+W*L*d^4+L*d^2)) := by
  obtain ⟨ρ₁,d₀,r,A₁,B₁,C,hρ₁,hd₀,hr,hr',hA₁,hB₁,hC,N₁,H₁⟩ :=
    exists_norm_coeff_crossoverRankOneMixedRegularGrade_le hδ hδ₁
  obtain ⟨ρ₂,J,D,hρ₂,hJ,hD,N₂,H₂⟩ :=
    exists_memLp_crossoverRankOneMixedReferenceGradeWeight hδ hδ₁ hT C hC.le
  obtain ⟨A₂,hA₂,B₂,hB₂,H₃⟩ :=
    exists_integral_crossoverRankOneGaussianGrade_comp_le (T:=T) hδ hδ₁
  let ρ₀ := min ρ₁ ρ₂
  let A := A₁*A₂*J
  let B := B₂*B₁
  have hJ₀ : 0<J := zero_lt_one.trans_le hJ
  have hA : 0<A := by unfold A; positivity
  have hB : 0<B := by unfold B; positivity
  refine ⟨ρ₀,d₀,r,A,B,C,D,lt_min hρ₁ hρ₂,hd₀,hr,hr',hA,hB,hC,hD,max N₁ N₂,?_⟩
  intro k hk l hl hTime a z ha hz hGap m ρ hρ hCut L W d ν P
  let V := (Fin (l+1)→ℝ) × (Fin (l+1)→ℝ)
  let μ := ν.prod ν
  let ξ := crossoverRankOneMixedReferenceFreePositive (l:=l) k a
  let Y := crossoverRankOneMixedReferenceAngular (l:=l) k z m
  let E := crossoverRankOneMixedReferenceQuadraticEnergy (l:=l) k a z m
  let w := crossoverRankOneMixedReferenceGradeWeight (l:=l) C ρ k a z m
  let G := C*L*(|‖z‖^2-‖a‖^2|+r^(k+1))
  let F := D*(L/W+W*L*d^4+L*d^2)
  let scale := A₁*Real.exp G
  let w₀ (v : V) := scale*w v
  let t : ℂ := (B₁:ℂ)*(z-a)
  let Q := A*Real.exp (G+F)
  have hscale : 0≤scale := by unfold scale; positivity
  have hQ : 0≤Q := by unfold Q; positivity
  have hW : 0<W := Nat.cast_pos.mpr (Nat.succ_pos k)
  have ha' : ‖a‖^2≤1-δ := by linarith only [ha]
  have hTime' : ((l:ℝ)+1)/W≤T := by simpa only [W,Nat.cast_succ] using hTime
  have hξ : Measurable ξ := measurable_crossoverRankOneMixedReferenceFreePositive k a
  have hLaw : μ.map ξ=ginibreScalarTangentFreeLaw l (‖a‖^2) W :=
    map_crossoverRankOneMixedReferenceFreePositive hδ hδ₁ k a ha (by omega)
  obtain ⟨hWlp,hWnorm⟩ := H₂ k ((le_max_right _ _).trans hk) l hl hTime
    a z ha hz m ρ hρ (hCut.trans (min_le_right _ _))
  have hWlp₀ : MemLp w₀ 2 μ := hWlp.const_mul scale
  have hW₀ (v : V) : 0≤w₀ v :=
    mul_nonneg hscale (crossoverRankOneMixedReferenceGradeWeight_nonneg _ _ _ _ _ _ _)
  have hSq : Real.sqrt (∫ v,w₀ v^2 ∂μ)≤scale*(J*Real.exp F) := by
    simp only [w₀,mul_pow,integral_const_mul]
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hscale]
    exact mul_le_mul_of_nonneg_left hWnorm hscale
  have ht : ‖t‖=B₁*‖z-a‖ := by
    unfold t
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hB₁.le]
  have hP (p : ℕ) (v : V) :
      ‖(P v).coeff p‖≤(w₀ v*Real.exp (ginibreScalarDiagonalIntervalSupport p (ξ v)))*
        ((L*‖t‖)^p/(p.factorial:ℝ)) := by
    by_cases hv : v∈crossoverRankOneMixedRegularChartReference ρ k a z m
    · let b := crossoverRankOneMixedReferencePositive k a v
      have hb : crossoverRankOneFreeArray (ξ v)=b :=
        crossoverRankOneFreeArray_mixedReferencePositive k a v
      have hb' : Fin.snoc (α:=fun _ ↦ ℝ) (ξ v) (-∑ i,ξ v i)=b := hb
      have hy := sum_crossoverRankOneMixedReferenceAngular k z m v
      have hLocal (i : Fin (l+1)) : |b i|≤ρ₁ ∧ |Y v i|≤ρ₁ := by
        have h := (show |b i|+|Y v i|≤ρ from hv i).trans
          (hCut.trans (min_le_left _ _))
        exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans h,
          (le_add_of_nonneg_left (abs_nonneg _)).trans h⟩
      have hLocal' (i : Fin (l+1)) : |crossoverRankOneFreeArray (ξ v) i|≤ρ₁ ∧ |Y v i|≤ρ₁ := by
        rw [hb]
        exact hLocal i
      have h := H₁ k ((le_max_left _ _).trans hk) l hl a z ha hz hGap
        (ξ v) (Y v) m hy hLocal' p
      change ‖(crossoverRankOneFlatSourcePolynomial (ξ v) (Y v) (z-a)
        (ginibreFlatAugmentedSiteEdge (l+1) a).det
        (crossoverRankOneRegularSiteEdge (crossoverRankOneFreeArray (ξ v)) (Y v)
          (crossoverRankOneFiniteRegularMean k z (Y v)) a)).coeff p‖≤_ at h
      simp only [hb,hb'] at h
      let M₁ := ginibreScalarDiagonalIntervalSupport 1 (ξ v)
      let Mₚ := ginibreScalarDiagonalIntervalSupport p (ξ v)
      let U := (B₁*L*‖z-a‖)^p/(p.factorial:ℝ)
      change _≤A₁*Real.exp (C*(E v+L*(|‖z‖^2-‖a‖^2|+r^(k+1)))+3*M₁+Mₚ)*U at h
      simp only [P,crossoverRankOneMixedReferencePolynomial,Polynomial.coeff_C_mul,norm_mul]
      refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq ?_
      rw [ht,show L*(B₁*‖z-a‖)=B₁*L*‖z-a‖ by ring]
      change _=(w₀ v*Real.exp Mₚ)*U
      unfold w₀ scale w crossoverRankOneMixedReferenceGradeWeight
      rw [show C*(E v+L*(|‖z‖^2-‖a‖^2|+r^(k+1)))+3*M₁+Mₚ=
        G+C*E v+3*M₁+Mₚ by unfold G; ring,Real.exp_add,Real.exp_add,Real.exp_add]
      ring
    · have hZero : crossoverRankOneMixedCutLikelihood ρ k a z m v=0 :=
        Set.indicator_of_notMem hv _
      simp only [P,crossoverRankOneMixedReferencePolynomial,Polynomial.coeff_C_mul,hZero,zero_mul,norm_zero]
      positivity [hW₀ v]
  have hI (p : ℕ) : Integrable (fun v ↦ (P v).coeff p) μ ∧
      (∫ v,‖(P v).coeff p‖ ∂μ)≤Q*((B*L*‖z-a‖)^p/(p.factorial:ℝ)) := by
    have hMeas : Measurable (fun v ↦ (P v).coeff p) :=
      measurable_coeff_crossoverRankOneMixedReferencePolynomial hl ρ k a z m p
    obtain ⟨hInt,hBd⟩ := H₃ l p (sq_nonneg ‖a‖) ha' hW hTime' μ ξ hξ hLaw t w₀
      (fun v ↦ (P v).coeff p) hWlp₀ hW₀ hMeas.aestronglyMeasurable
      (by simpa only [L,Nat.cast_succ] using hP p)
    refine ⟨hInt,hBd.trans ?_⟩
    have hL : (l:ℝ)+1=L := by simp only [L,Nat.cast_succ]
    rw [hL,ht,show B₂*(L*(B₁*‖z-a‖))=B*L*‖z-a‖ by unfold B; ring]
    have hConst : Real.sqrt (∫ v,w₀ v^2 ∂μ)*A₂≤Q := by
      refine (mul_le_mul_of_nonneg_right hSq hA₂.le).trans_eq ?_
      unfold scale Q A
      rw [Real.exp_add]
      ring
    exact mul_le_mul_of_nonneg_right hConst (by positivity)
  obtain ⟨hIP,hBP⟩ := integral_norm_polynomial_eval_one_le_exp P (2*(l+1)+2)
    (natDegree_crossoverRankOneMixedReferencePolynomial_le ρ k a z m)
    hQ (show 0≤B*L*‖z-a‖ by positivity) (fun p _ ↦ (hI p).1)
      (fun p _ ↦ (hI p).2)
  refine ⟨hIP,hBP.trans_eq ?_⟩
  unfold Q
  rw [mul_assoc,← Real.exp_add]
  congr 2
  ring

end NHBandPoisson
