module

public import NHBandPoisson.GinibreFrameTangentTilt

/-! The clipped likelihood converges in quadratic mean at the frame scale. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

theorem exists_ginibreFrameTangentLikelihood_sq_error_le
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) :
    ∃ ε₀ C : ℝ, 0<ε₀ ∧ 0<C ∧
      ∀ {n : ℕ}, 3≤n+1 → ∀ {q W ε : ℝ}, 0≤q → q≤1-δ → 0<W → 0<ε → ε≤ε₀ →
      let μ := ginibrePositiveFrameTangentGaussian (k+1) n q W
      let Z (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) :=
        Real.exp (-W*ginibreFrameTangentClippedRemainder ε q x)
      let a := C*(n+1)/W
      Integrable (fun x ↦ (Z x-1)^2) μ ∧
        (∫ x, (Z x-1)^2 ∂μ)≤Real.exp (2*a)-2*Real.exp (-a)+1 := by
  obtain ⟨ε₀,C,hε₀,hC,hTilt⟩ :=
    exists_integral_exp_ginibreFrameTangentClippedRemainder_bounds hδ hδ' k 2
  refine ⟨ε₀,C,hε₀,hC,?_⟩
  intro n hn q W ε hq hq' hW hε hCut μ Z a
  have h₁ := hTilt hn hq hq' hW hε hCut (s:=-1) (by norm_num)
  have h₂ := hTilt hn hq hq' hW hε hCut (s:=-2) (by norm_num)
  have h1e (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) :
      Z x=Real.exp ((-1:ℝ)*W*ginibreFrameTangentClippedRemainder ε q x) := by
    simp only [Z,neg_mul,one_mul]
  have h2e (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) :
      (Z x)^2=Real.exp ((-2:ℝ)*W*ginibreFrameTangentClippedRemainder ε q x) := by
    unfold Z
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have hI₁ : Integrable Z μ := by simpa only [← h1e] using h₁.1
  have hI₂ : Integrable (fun x ↦ (Z x)^2) μ := by simpa only [← h2e] using h₂.1
  have hL : Real.exp (-a)≤∫ x, Z x ∂μ := by
    simpa only [abs_neg,abs_one,mul_one,a,← h1e] using h₁.2.1
  have hU : (∫ x, (Z x)^2 ∂μ)≤Real.exp (2*a) := by
    have he : C*(2:ℝ)*(n+1)/W=2*a := by unfold a; ring
    simpa only [abs_neg,abs_of_nonneg (show (0:ℝ)≤2 by norm_num),he,← h2e] using h₂.2.2
  have hId (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) :
      (Z x-1)^2=(Z x)^2-2*Z x+1 := by ring
  have hA := hI₂.sub (hI₁.const_mul (2:ℝ))
  have hB : Integrable (fun _ : GinibreHermitianComponent (k+1) → RingIncrements (n+1) ↦ (1:ℝ))
      μ := integrable_const _
  simp_rw [hId]
  refine ⟨hA.add hB,?_⟩
  have hAdd := integral_add hA hB
  change (∫ x, (Z x)^2-2*Z x+1 ∂μ)=(∫ x, (Z x)^2-2*Z x ∂μ)+(∫ _, (1:ℝ) ∂μ) at hAdd
  have hSub := integral_sub hI₂ (hI₁.const_mul (2:ℝ))
  change (∫ x, (Z x)^2-2*Z x ∂μ)=(∫ x, (Z x)^2 ∂μ)-(∫ x, 2*Z x ∂μ) at hSub
  rw [hAdd,hSub,integral_const_mul,integral_const]
  simp only [probReal_univ,one_smul]
  linarith only [hL,hU]

end NHBandPoisson
