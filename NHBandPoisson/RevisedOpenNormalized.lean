module

public import NHBandPoisson.RevisedOpenMarkedLimit
public import NHBandPoisson.GrowingDensityRootGroupedCofactor
public import NHBandPoisson.MassEnergyScores

/-! Standardization of the two insertions in the path amplitude basis.
The spectral insertion and the centered block insertion acquire the same
deterministic mass and variance factor. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal Matrix

namespace NHBandPoisson.RevisedOpen

variable {W n : ℕ} {μ : Fin (n+1) → ℝ}

def normalized (a : Fin W) (μ : Fin (n+1) → ℝ) (Y : BandMatrix W (n+1)) :=
  Y * openPathAmplitudeBasis a μ * openKernelStandardize a

def normalization (W : ℕ) (μ : Fin (n+1) → ℝ) : ℝ :=
  (3*W:ℝ)^Fintype.card (Site W (n+1)) * ∏ b,μ b

theorem normalization_pos (hW : 0<W) (hμ : ∀ b, 0<μ b) : 0<normalization W μ :=
  mul_pos (by positivity) (Finset.prod_pos fun i _ ↦ hμ i)

theorem trace_update (I : Finset (Fin (n+1))) (Y : BandMatrix W (n+1))
    (v : BandVector W (n+1)) (i : Site W (n+1)) (hi : v i≠0) (hY : Y *ᵥ v=0) :
    (Y.updateCol i (keepBlocks (· ∈ I) v)).det=
      (∑ b ∈ I, ∑ j : Fin W, Y.adjugate (b,j) (b,j))*v i := by
  rw [← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec,Matrix.mulVec_apply,dotProduct,
    Fintype.sum_prod_type,Finset.sum_mul,← Finset.sum_filter_of_ne (p:=fun b ↦ b ∈ I)]
  · simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [keepBlocks,hb,ite_true]
      exact (adjugate_apply_mul_kernelCoord Y v hY (b,j) i (b,j) hi).symm
  · intro b _ hb
    by_contra hn
    simp [keepBlocks,hn] at hb

def traceColumn (a : Fin W) (μ : Fin (n+1) → ℝ) (I : Finset (Fin (n+1))) :=
  (Real.sqrt (3*W):ℂ) • keepBlocks (· ∈ I) (alignedVector a μ)

theorem normalized_update (a : Fin W) (Y : BandMatrix W (n+1)) (v : BandVector W (n+1)) :
    let i := (Fin.last n,a)
    (normalized a μ Y).updateCol i ((Real.sqrt (3*W):ℂ) • v)=
      (Real.sqrt (3*W):ℂ) • (Y.updateCol i v * openPathAmplitudeBasis a μ) := by
  intro i
  rw [updateCol_mul_openPathAmplitudeBasis]
  ext r c
  by_cases hc : c=i
  · subst c
    simp [i]
  · simp only [Matrix.updateCol_ne hc,Matrix.smul_apply,smul_eq_mul]
    simp [normalized,openKernelStandardize,Matrix.mul_diagonal,show c≠(Fin.last n,a) from hc,mul_comm]

theorem normalized_trace (a : Fin W) (I : Finset (Fin (n+1))) (hμ : ∀ b,0<μ b)
    (Y : BandMatrix W (n+1)) (hY : Y *ᵥ alignedVector a μ=0) :
    ‖((normalized a μ Y).updateCol (Fin.last n,a) (traceColumn a μ I)).det‖^2=
      normalization W μ * traceNumerator I Y := by
  let v := alignedVector a μ
  let i := (Fin.last n,a)
  have hi : v i≠0 := by
    simp [v,i,alignedVector,(Real.sqrt_pos.2 (hμ _)).ne']
  have hmass : ‖v i‖^2=μ (Fin.last n) := by
    simp [v,i,alignedVector,Complex.norm_real,Real.norm_eq_abs,Real.sq_sqrt (hμ _).le]
  unfold traceColumn
  rw [normalized_update,Matrix.det_smul,norm_mul,mul_pow,norm_pow,← pow_mul,mul_comm _ 2,pow_mul,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity),
    norm_det_mul_openPathAmplitudeBasis_sq _ _ _ (fun b ↦ (hμ b).le),
    trace_update I Y v i hi hY,norm_mul,mul_pow _ _ 2,hmass,normalization,Fin.prod_univ_castSucc]
  unfold traceNumerator
  ring

theorem aligned_neighborhood (a : Fin W) (hμ : ∀ b,0<μ b) (b : Fin (n+1)) :
    openKernelNeighborMass (alignedVector a μ) b = openPathMassNeighborhood μ b := by
  have he : blockMass (alignedVector a μ)=μ := funext fun c ↦ blockMass_alignedVector a μ c (hμ c).le
  have h := openKernelNeighborMass_div_eq_openPathVertexRatio (alignedVector a μ)
    (by rw [he]; exact hμ) b
  rw [he] at h
  exact (div_left_inj' (hμ b).ne').mp (h.trans (openPathVertexRatio_eq_massNeighborhood μ hμ b))


theorem row_anchor (a : Fin W) (hμ : ∀ b,0<μ b) (Y : BandMatrix W (n+1))
    (hY : Y *ᵥ alignedVector a μ=0) (d : Site W (n+1)) :
    rowMarkedJacobianNumerator OpenAdjacent Y d * (3*W:ℝ) * μ (Fin.last n)=
      openPathMassNeighborhood μ d.1 * ‖Y.adjugate (Fin.last n,a) d‖^2 := by
  let v := alignedVector a μ
  let i := (Fin.last n,a)
  have hi : v i≠0 := by
    simp [v,i,alignedVector,(Real.sqrt_pos.2 (hμ _)).ne']
  have hmass : ‖v i‖^2=μ (Fin.last n) := by
    simp [v,i,alignedVector,Complex.norm_real,Real.norm_eq_abs,Real.sq_sqrt (hμ _).le]
  have he (j : OpenKernelActive d) :
      ‖Y.adjugate j.val d‖^2 * μ (Fin.last n) = ‖v j.val‖^2 * ‖Y.adjugate i d‖^2 := by
    rw [← hmass,← mul_pow,← norm_mul,adjugate_apply_mul_kernelCoord Y v hY _ _ _ hi,
      norm_mul,mul_pow,mul_comm]
  have hs : (∑ j : OpenKernelActive d, ‖v j.val‖^2)=openPathMassNeighborhood μ d.1 := by
    rw [← aligned_neighborhood a hμ,← Equiv.sum_comp (openKernelActiveBlockEquiv d).symm,
      Fintype.sum_prod_type]
    rfl
  have hW : 0<W := Fin.pos a
  unfold rowMarkedJacobianNumerator
  rw [div_mul_cancel₀ _ (by positivity),Finset.sum_mul,← hs,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ he j

theorem normalized_row (a : Fin W) (hμ : ∀ b,0<μ b)
    (Y : BandMatrix W (n+1)) (hY : Y *ᵥ alignedVector a μ=0) (d : Site W (n+1)) :
    openPathMassNeighborhood μ d.1 * ‖(normalized a μ Y).adjugate (Fin.last n,a) d‖^2=
      normalization W μ * rowMarkedJacobianNumerator OpenAdjacent Y d := by
  let i := (Fin.last n,a)
  have hc : Fintype.card (Site W (n+1)) = Fintype.card (DeletedSite i)+1 := by
    have h : 0<Fintype.card (Site W (n+1)) := Fintype.card_pos_iff.mpr ⟨i⟩
    simp only [DeletedSite,Fintype.card_subtype_compl,Fintype.card_subtype_eq]
    omega
  rw [normalized,openKernelStandardize,norm_openCofactor_mul_standardize_sq _ a d (3*W) (by positivity),
    norm_openCofactor_mul_amplitudeBasis_sq _ a μ (fun b ↦ (hμ b).le),← mul_assoc,← mul_assoc,
    ← row_anchor a hμ Y hY d,normalization,hc,pow_succ,Fin.prod_univ_castSucc]
  ring

theorem normalized_block (a : Fin W) (hμ : ∀ b,0<μ b) (b : Fin (n+1))
    (Y : BandMatrix W (n+1)) (hY : Y *ᵥ alignedVector a μ=0) :
    openPathMassNeighborhood μ b * (∑ j : Fin W, ‖(normalized a μ Y).adjugate (Fin.last n,a) (b,j)‖^2)=
      normalization W μ * blockNumerator b Y := by
  rw [blockNumerator,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ normalized_row a hμ Y hY (b,j)

end NHBandPoisson.RevisedOpen
