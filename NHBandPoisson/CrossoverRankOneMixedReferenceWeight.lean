module

public import NHBandPoisson.CrossoverRankOneMixedReferencePolynomial
public import NHBandPoisson.CrossoverRankOneMixedReferenceEnergy
public import NHBandPoisson.CrossoverRankOneGaussianGradeBound

/-! The likelihood, quadratic determinant remainder, and first
interval support have a uniformly controlled product in L². -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "V" => (J→ℝ) × (J→ℝ)

theorem map_crossoverRankOneMixedReferenceFreePositive
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (k : ℕ) (a : ℂ)
    (ha : δ≤1-‖a‖^2) (hL : 2≤l+1) :
    let ν := crossoverGaussianBlockLaw (l+1)
    (ν.prod ν).map (crossoverRankOneMixedReferenceFreePositive k a) =
      ginibreScalarTangentFreeLaw l (‖a‖^2) ((k+1:ℕ):ℝ) := by
  intro ν
  let f (x : J→ℝ) (i : Fin l) := crossoverRankOneScalarReference (‖a‖^2) ((k+1:ℕ):ℝ) x i.castSucc
  have hf : Measurable f := measurable_pi_iff.mpr (fun i ↦
    (measurable_pi_apply i.castSucc).comp (continuous_crossoverRankOneScalarReference _ _).measurable)
  change (ν.prod ν).map (f ∘ Prod.fst)=_
  rw [← Measure.map_map hf measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]
  have ha' : ‖a‖^2≤1-δ := by linarith only [ha]
  exact map_crossoverPinnedScalarReference_free_eq_freeIncrementLaw (sq_nonneg _)
    hδ hδ₁ ha' (Nat.cast_pos.mpr (Nat.succ_pos k)) hL

def crossoverRankOneMixedReferenceQuadraticEnergy
    (k : ℕ) (a z : ℂ) (m : ℤ) (v : V) : ℝ :=
  ∑ i, ((crossoverRankOneMixedReferencePositive k a v i)^2+
    (crossoverRankOneMixedReferenceAngular k z m v i)^2)

def crossoverRankOneMixedReferenceGradeWeight
    (C ρ : ℝ) (k : ℕ) (a z : ℂ) (m : ℤ) (v : V) : ℝ :=
  ‖crossoverRankOneMixedCutLikelihood ρ k a z m v‖*
    Real.exp (C*crossoverRankOneMixedReferenceQuadraticEnergy k a z m v)*
    Real.exp (3*ginibreScalarDiagonalIntervalSupport 1
      (crossoverRankOneMixedReferenceFreePositive k a v))

theorem crossoverRankOneMixedReferenceGradeWeight_nonneg
    (C ρ : ℝ) (k : ℕ) (a z : ℂ) (m : ℤ) (v : V) :
    0≤crossoverRankOneMixedReferenceGradeWeight C ρ k a z m v := by
  unfold crossoverRankOneMixedReferenceGradeWeight
  positivity

set_option maxHeartbeats 2700000 in
theorem exists_memLp_crossoverRankOneMixedReferenceGradeWeight
    {δ T : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hT : 0<T) (C : ℝ) (hC : 0≤C) :
    ∃ ρ₀ J₀ D : ℝ, 0<ρ₀ ∧ 1≤J₀ ∧ 0<D ∧ ∃ N : ℕ, ∀ k≥N,
      ∀ l : ℕ, 3≤l+1 → ((l+1:ℕ):ℝ)/((k+1:ℕ):ℝ)≤T →
      ∀ a z : ℂ, δ≤1-‖a‖^2 → δ≤1-‖z‖^2 → ∀ m : ℤ, ∀ ρ : ℝ, 0<ρ → ρ≤ρ₀ →
      let L := ((l+1:ℕ):ℝ)
      let W := ((k+1:ℕ):ℝ)
      let d := crossoverRankOneWindingMean (l+1) m
      let ν := crossoverGaussianBlockLaw (l+1)
      let w := crossoverRankOneMixedReferenceGradeWeight (l:=l) C ρ k a z m
      MemLp w 2 (ν.prod ν) ∧
        Real.sqrt (∫ v,w v^2 ∂ν.prod ν)≤J₀*Real.exp (D*(L/W+W*L*d^4+L*d^2)) := by
  obtain ⟨ρ₀,Cs,hρ₀,hCs,Ns,Hs⟩ :=
    exists_integral_cut_crossoverRankOneMixedScalarLikelihood_pow_le hδ hδ₁ 4
  obtain ⟨Ce,hCe,Ne,He⟩ :=
    exists_integrable_and_integral_exp_crossoverRankOneMixedReferenceEnergy_le hδ hδ₁
      (8*C) (mul_nonneg (by norm_num) hC)
  obtain ⟨C₁,hC₁,C₂,hC₂,H₁⟩ := exists_integral_exp_ginibreScalarDiagonalIntervalSupport_le hδ hδ₁
  let J₀ := Real.exp (C₁*24*Real.sqrt T+C₂*24^2*T)
  let D := Cs+Ce
  have hJ₀ : 1≤J₀ := Real.one_le_exp (by positivity)
  have hD : 0<D := add_pos hCs hCe
  refine ⟨ρ₀,J₀,D,hρ₀,hJ₀,hD,max Ns Ne,?_⟩
  intro k hk l hl hRatio a z ha hz m ρ hρ hCut L W d ν w
  let Ω := (Fin (l+1)→ℝ) × (Fin (l+1)→ℝ)
  let μ := ν.prod ν
  let ξ := crossoverRankOneMixedReferenceFreePositive (l:=l) k a
  let f (v : Ω) := ‖crossoverRankOneMixedCutLikelihood ρ k a z m v‖
  let g (v : Ω) := Real.exp (C*crossoverRankOneMixedReferenceQuadraticEnergy k a z m v)
  let h (v : Ω) := Real.exp (3*ginibreScalarDiagonalIntervalSupport 1 (ξ v))
  have hW : 0<W := Nat.cast_pos.mpr (Nat.succ_pos k)
  have ha' : ‖a‖^2≤1-δ := by linarith only [ha]
  have hz' : ‖z‖^2≤1-δ := by linarith only [hz]
  have hξ : Measurable ξ := measurable_crossoverRankOneMixedReferenceFreePositive k a
  have hLaw : μ.map ξ=ginibreScalarTangentFreeLaw l (‖a‖^2) W :=
    map_crossoverRankOneMixedReferenceFreePositive hδ hδ₁ k a ha (by omega)
  obtain ⟨hFI,hFB⟩ := Hs k ((le_max_left _ _).trans hk) l hl a z ha hz m hρ hCut
  have hf4 :
      (fun v ↦ f v^4)=(crossoverRankOneMixedRegularChartReference ρ k a z m).indicator
        (fun v ↦ ‖Complex.exp (crossoverRankOneMixedScalarLogReference k a z m v)‖^4) := by
    funext v
    unfold f crossoverRankOneMixedCutLikelihood
    by_cases hv : v∈crossoverRankOneMixedRegularChartReference ρ k a z m
    · rw [Set.indicator_of_mem hv,Set.indicator_of_mem hv]
    · simp [hv]
  have hI₄ : Integrable (fun v ↦ f v^4) μ := hf4.symm ▸ hFI
  have hB₄ : (∫ v,f v^4 ∂μ)≤Real.exp (Cs*(L/W+W*L*d^4+L*d^2)) := by
    rw [hf4]
    exact hFB
  obtain ⟨hGI,hGB⟩ := He k ((le_max_right _ _).trans hk) l (sq_nonneg ‖a‖) ha'
    (sq_nonneg ‖z‖) hz' d
  have hg8 (v : Ω) : g v^8=Real.exp ((8*C)*crossoverRankOneMixedReferenceQuadraticEnergy k a z m v) := by
    unfold g
    rw [← Real.exp_nat_mul]
    push_cast
    congr 1 <;> ring
  have hI₈ : Integrable (fun v ↦ g v^8) μ := by
    simp_rw [hg8]
    exact hGI
  have hB₈ : (∫ v,g v^8 ∂μ)≤Real.exp (Ce*(L/W+L*d^2)) := by
    simp_rw [hg8]
    exact hGB
  obtain ⟨hHInt,hHBound⟩ := H₁ l (sq_nonneg ‖a‖) ha' hW 1 (t:=24) (by norm_num)
  let H (x : Fin l→ℝ) := Real.exp (24*ginibreScalarDiagonalIntervalSupport 1 x)
  have hHMap : Integrable H (μ.map ξ) := hLaw.symm ▸ hHInt
  have hh8 (v : Ω) : h v^8=H (ξ v) := by
    unfold h H
    rw [← Real.exp_nat_mul]
    congr 1 <;> norm_num <;> ring
  have hH₈ : Integrable (fun v ↦ h v^8) μ := by
    simp_rw [hh8]
    exact hHMap.comp_measurable hξ
  have hHB₈ : (∫ v,h v^8 ∂μ)≤J₀ := by
    simp_rw [hh8]
    rw [← integral_map hξ.aemeasurable hHMap.aestronglyMeasurable,hLaw]
    refine hHBound.trans (Real.exp_le_exp.mpr ?_)
    have hTime : ((l:ℝ)+1)/W≤T := by simpa only [W,Nat.cast_succ] using hRatio
    simp only [Nat.cast_one,mul_one]
    gcongr
  have hf : Measurable f := (measurable_crossoverRankOneMixedCutLikelihood ρ k a z m).norm
  have hE : Measurable (crossoverRankOneMixedReferenceQuadraticEnergy (l:=l) k a z m) := by
    unfold crossoverRankOneMixedReferenceQuadraticEnergy
    exact Finset.measurable_fun_sum _ (fun i _ ↦
      (((measurable_pi_apply i).comp (measurable_crossoverRankOneMixedReferencePositive k a)).pow_const 2).add
        (((measurable_pi_apply i).comp (measurable_crossoverRankOneMixedReferenceAngular k z m)).pow_const 2))
  have hg : Measurable g := (hE.const_mul C).exp
  have hh : Measurable h :=
    (((measurable_ginibreScalarDiagonalIntervalSupport 1).comp hξ).const_mul 3).exp
  obtain ⟨hLp,hSq⟩ := memLp_two_mul_three_and_integral_sq_le hf.aestronglyMeasurable
    hg.aestronglyMeasurable hh.aestronglyMeasurable hI₄ hI₈ hH₈
  refine ⟨hLp,?_⟩
  let E := L/W+W*L*d^4+L*d^2
  let M := J₀*Real.exp (D*E)
  have hE₀ : 0≤E := by unfold E; positivity
  have hM : 1≤M := one_le_mul_of_one_le_of_one_le hJ₀ (Real.one_le_exp (by positivity))
  have hCut₄ : (∫ v,f v^4 ∂μ)≤M := by
    refine hB₄.trans ((Real.exp_le_exp.mpr ?_).trans (le_mul_of_one_le_left (Real.exp_nonneg _) hJ₀))
    exact mul_le_mul_of_nonneg_right (by unfold D; linarith only [hCe]) hE₀
  have hCut₈ : (∫ v,g v^8 ∂μ)≤M := by
    refine hB₈.trans ((Real.exp_le_exp.mpr ?_).trans (le_mul_of_one_le_left (Real.exp_nonneg _) hJ₀))
    have h₁ : L/W+L*d^2≤E := by unfold E; linarith only [show 0≤W*L*d^4 by positivity]
    exact mul_le_mul (by unfold D; linarith only [hCs]) h₁ (by positivity) hD.le
  have hCutH : (∫ v,h v^8 ∂μ)≤M :=
    hHB₈.trans (le_mul_of_one_le_right (zero_le_one.trans hJ₀) (Real.one_le_exp (by positivity)))
  have hBound : (∫ v,w v^2 ∂μ)≤M := hSq.trans (by linarith only [hCut₄,hCut₈,hCutH])
  exact (Real.sqrt_le_sqrt hBound).trans (Real.sqrt_le_self_iff.mpr (Or.inr hM))

end NHBandPoisson
