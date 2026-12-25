module

public import NHBandPoisson.CrossoverRankOneQuadraticFixedWindingLimit

/-! Uniform first moments and probability tails of the squared
increment energy on the paired Gaussian reference. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "μ" => Measure.pi (fun _ : J ↦ gaussianReal 0 1)

def crossoverRankOneReferenceEnergy {L : ℕ} (w : ℕ → ℝ) (W t : ℝ)
    (x : (Fin L → ℝ)×(Fin L → ℝ)) : ℝ :=
  ∑ i, ((crossoverRankOneReferenceIncrement w W true x i)^2+
    (crossoverRankOneReferenceIncrement w W false x i+t)^2)

theorem integrable_and_integral_crossoverRankOneReferenceEnergy (w : ℕ → ℝ) {W : ℝ} (hW : 0≤W) (t : ℝ) :
    let w' := crossoverPinnedScalarFilter (l+1) w
    let E := crossoverRankOneReferenceEnergy (L:=l+1) w' W t
    Integrable E (Measure.prod μ μ) ∧
      (∫ x, E x ∂(Measure.prod μ μ))=
        2*(((l+1:ℕ):ℝ)/W)*crossoverScalarFilterVariance (l+1) w'+((l+1:ℕ):ℝ)*t^2 := by
  intro w' E
  let X (i : J) (x : J → ℝ) := crossoverFilteredInnovation (finRotate (l+1)).symm
    (Finset.range (l+1)) w' x i
  let E₀ (x : J → ℝ) := ∑ i, (X i x)^2/W
  have hI (i : J) : Integrable (fun x ↦ (X i x)^2/W) μ := by
    have h := integrable_crossoverFilteredScalar_mul w' i i
    simpa only [← pow_two,X] using h.div_const W
  have hE₀ : Integrable E₀ μ := integrable_finsetSum _ (fun i _ ↦ hI i)
  have hMean : (∫ x, E₀ x ∂μ)=(((l+1:ℕ):ℝ)/W)*crossoverScalarFilterVariance (l+1) w' := by
    unfold E₀
    rw [integral_finsetSum _ (fun i _ ↦ hI i)]
    simp only [integral_div,X,integral_crossoverFilteredScalar_sq,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have hEq (x : (J → ℝ)×(J → ℝ)) : E x=E₀ x.1+E₀ x.2+((l+1:ℕ):ℝ)*t^2 := by
    let Y := crossoverRankOneReferenceIncrement w' W false x
    have hY : (∑ i, Y i)=0 := sum_crossoverRankOneReferenceIncrement_pinned_zero w W false x
    have hSq (s : Bool) (i : J) :
        (crossoverRankOneReferenceIncrement w' W s x i)^2=X i (if s then x.1 else x.2)^2/W := by
      simp only [crossoverRankOneReferenceIncrement,X,div_pow,Real.sq_sqrt hW]
    have hy (i : J) : (Y i+t)^2=(Y i)^2+(2*t)*Y i+t^2 := by ring
    change (∑ i, ((crossoverRankOneReferenceIncrement w' W true x i)^2+(Y i+t)^2))=_
    simp only [hy,hSq,show ∀ i, (Y i)^2=X i x.2^2/W from fun i ↦ hSq false i,
      ite_true,Finset.sum_add_distrib,← Finset.mul_sum,hY,mul_zero,zero_add,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,E₀,add_assoc]
  have hP : Integrable (fun x : (J → ℝ)×(J → ℝ) ↦ E₀ x.1+E₀ x.2) (Measure.prod μ μ) :=
    (hE₀.comp_fst μ).add (hE₀.comp_snd μ)
  have hC : Integrable (fun _ : (J → ℝ)×(J → ℝ) ↦ ((l+1:ℕ):ℝ)*t^2) (Measure.prod μ μ) :=
    integrable_const _
  refine ⟨(hP.add hC).congr (ae_of_all _ fun x ↦ (hEq x).symm),?_⟩
  simp_rw [hEq]
  rw [integral_add hP hC]
  have hIF : Integrable (fun x : (J → ℝ)×(J → ℝ) ↦ E₀ x.1) (Measure.prod μ μ) := hE₀.comp_fst μ
  have hIS : Integrable (fun x : (J → ℝ)×(J → ℝ) ↦ E₀ x.2) (Measure.prod μ μ) := hE₀.comp_snd μ
  rw [integral_add hIF hIS,integral_fun_fst ( «μ»:=μ) (ν:=μ) E₀,
    integral_fun_snd ( «μ»:=μ) (ν:=μ) E₀,integral_const]
  simp only [probReal_univ,one_smul,hMean]
  ring

theorem measureReal_crossoverRankOneReferenceEnergy_tail_le (w : ℕ → ℝ) {W : ℝ} (hW : 0≤W)
    (t : ℝ) {M : ℝ} (hM : 0<M) :
    let w' := crossoverPinnedScalarFilter (l+1) w
    let E := crossoverRankOneReferenceEnergy (L:=l+1) w' W t
    (Measure.prod μ μ).real {x | M<E x}≤
      (2*(((l+1:ℕ):ℝ)/W)*crossoverScalarFilterVariance (l+1) w'+((l+1:ℕ):ℝ)*t^2)/M := by
  intro w' E
  obtain ⟨hI,hMean⟩ := integrable_and_integral_crossoverRankOneReferenceEnergy (l:=l) w hW t
  have hE (x : (J → ℝ)×(J → ℝ)) : 0≤E x := Finset.sum_nonneg (fun _ _ ↦ by positivity)
  have hMark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hE) hI M
  rw [hMean] at hMark
  have hSub : {x | M<E x}⊆{x | M≤E x} := by
    intro x hx
    exact (show M<E x from hx).le
  refine (measureReal_mono hSub).trans ?_
  exact (le_div_iff₀ hM).mpr (by rwa [mul_comm])

end NHBandPoisson
