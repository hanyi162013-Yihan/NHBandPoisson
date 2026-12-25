module

public import NHBandPoisson.GinibreFrameTriangularHaar
public import NHBandPoisson.HermitianConeInvertibleInvariance
public import NHBandPoisson.HermitianConeOpenPath

/-! Independent triangular Haar increments reproduce the anchored positive-cone field exactly. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Matrix
open scoped ENNReal

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "X" => HermitianMatrixCoordinates k

def ginibreFrameHaarCoordinateMeasure (k : ℕ) : Measure (HermitianMatrixCoordinates k) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (ginibreFrameHaarLogDensity x)))

instance (k : ℕ) : SigmaFinite (ginibreFrameHaarCoordinateMeasure k) := by
  unfold ginibreFrameHaarCoordinateMeasure
  infer_instance

theorem map_ginibreFrameGramCoordinates_haar :
    (ginibreFrameHaarCoordinateMeasure k).map ginibreFrameGramCoordinates=hermitianConeMeasure k := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hF : Measurable (fun x ↦ f (ginibreFrameGramCoordinates x)) :=
    hf.comp measurable_ginibreFrameGramCoordinates
  have hW : Measurable (fun x : X ↦ ENNReal.ofReal (Real.exp (ginibreFrameHaarLogDensity x))) :=
    (Real.continuous_exp.comp continuous_ginibreFrameHaarLogDensity).measurable.ennreal_ofReal
  rw [lintegral_map hf measurable_ginibreFrameGramCoordinates,ginibreFrameHaarCoordinateMeasure,
    lintegral_withDensity_eq_lintegral_mul _ hW hF]
  exact (lintegral_hermitianConeMeasure_eq_ginibreFrameHaar k hf).symm

def ginibreFrameHaarPath : (n : ℕ) → M → (Fin n → X) → Fin n → X
  | 0, _, x => x
  | n+1, H, x =>
      let U := H*ginibreFrameTriangular (x 0)
      Fin.cons (hermitianMatrixReadout (U*Uᴴ))
        (ginibreFrameHaarPath n U (Fin.tail x))

theorem measurable_ginibreFrameHaarPath (n : ℕ) :
    Measurable (fun p : M × (Fin n → X) ↦ ginibreFrameHaarPath n p.1 p.2) := by
  induction n with
  | zero => exact measurable_snd
  | succ n ih =>
    let P := M × (Fin (n+1) → X)
    let V (p : P) := p.1*ginibreFrameTriangular (p.2 0)
    have hV : Measurable V := measurable_matrixMul_complex measurable_fst
      (continuous_ginibreFrameTriangular_allRanks.measurable.comp
        ((measurable_pi_apply 0).comp measurable_snd))
    have hg : Measurable (fun p : P ↦ hermitianMatrixReadout (V p*(V p)ᴴ)) :=
      (continuous_hermitianMatrixReadout k).measurable.comp
        (measurable_matrixMul_complex hV (continuous_id.matrix_conjTranspose.measurable.comp hV))
    have hT : Measurable (fun p : P ↦ Fin.tail p.2) :=
      measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.succ).comp measurable_snd
    have ht : Measurable (fun p : P ↦ ginibreFrameHaarPath n (V p) (Fin.tail p.2)) :=
      ih.comp (hV.prodMk hT)
    apply measurable_pi_iff.mpr
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact hg
    · exact (measurable_pi_apply j).comp ht

theorem measurePreserving_ginibreFrameHaarPath (n : ℕ) {H : M} (hH : IsUnit H) :
    MeasurePreserving (ginibreFrameHaarPath n H)
      (Measure.pi (fun _ : Fin n ↦ ginibreFrameHaarCoordinateMeasure k))
      (Measure.pi (fun _ : Fin n ↦ hermitianConeMeasure k)) := by
  let ρ := ginibreFrameHaarCoordinateMeasure k
  let μ := hermitianConeMeasure k
  have hM (m : ℕ) (A : M) : Measurable (ginibreFrameHaarPath m A) :=
    (measurable_ginibreFrameHaarPath m).comp (measurable_const.prodMk measurable_id)
  refine ⟨hM n H,?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (hM n H)]
  induction n generalizing H with
  | zero =>
    have he : (Measure.pi (fun _ : Fin 0 ↦ ρ) : Measure (Fin 0 → X)) =
        Measure.pi (fun _ : Fin 0 ↦ μ) := by congr 1; funext i; exact Fin.elim0 i
    rw [he]
    rfl
  | succ n ih =>
    change (∫⁻ x, f (ginibreFrameHaarPath (n+1) H x) ∂Measure.pi (fun _ : Fin (n+1) ↦ ρ)) =
      ∫⁻ x, f x ∂Measure.pi (fun _ : Fin (n+1) ↦ μ)
    have hfH : Measurable (fun x ↦ f (ginibreFrameHaarPath (n+1) H x)) := hf.comp (hM _ _)
    rw [lintegral_pi_fin_cons ρ n hfH,lintegral_pi_fin_cons μ n hf]
    let V (a : X) := H*ginibreFrameTriangular a
    let B (a : X) := hermitianMatrixReadout (V a*(V a)ᴴ)
    let F (p : X × (Fin n → X)) := f (Fin.cons p.1 p.2)
    have hF : Measurable F := by
      apply hf.comp
      apply measurable_pi_iff.mpr
      intro i
      refine Fin.cases measurable_fst (fun j ↦ ?_) i
      exact (measurable_pi_apply j).comp measurable_snd
    let G (a : X) := ∫⁻ x, F (a,x) ∂Measure.pi (fun _ : Fin n ↦ μ)
    have hG : Measurable G := hF.lintegral_prod_right'
    have hStep (a : X) : (∫⁻ x, f (ginibreFrameHaarPath (n+1) H (Fin.cons a x))
          ∂Measure.pi (fun _ : Fin n ↦ ρ))=G (B a) := by
      have hN : IsUnit (V a) := hH.mul (isUnit_ginibreFrameTriangular a)
      have hFb : Measurable (fun x ↦ F (B a,x)) := hF.comp (measurable_const.prodMk measurable_id)
      have hIH := ih hN (f:=fun x ↦ F (B a,x)) hFb
      have he (x : Fin n → X) : ginibreFrameHaarPath (n+1) H (Fin.cons a x) =
          Fin.cons (B a) (ginibreFrameHaarPath n (V a) x) := by
        simp only [ginibreFrameHaarPath,Fin.cons_zero,Fin.tail_cons,B,V]
      simp_rw [he]
      exact hIH
    simp_rw [hStep]
    have hB : B=(hermitianMatrixCongruence H) ∘ ginibreFrameGramCoordinates := by
      funext a
      unfold B V
      rw [Function.comp_apply,hermitianMatrixCongruence_apply,
        hermitianMatrixOfCoordinates_ginibreFrameGramCoordinates,Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    have hL : Measurable (hermitianMatrixCongruence H) :=
      (hermitianMatrixCongruence H).toContinuousLinearMap.continuous.measurable
    have hMap : ρ.map B=μ := by
      rw [hB,← Measure.map_map hL measurable_ginibreFrameGramCoordinates,
        map_ginibreFrameGramCoordinates_haar,map_hermitianConeMeasure_congruence_isUnit hH]
    have hBm : Measurable B := by rw [hB]; exact hL.comp measurable_ginibreFrameGramCoordinates
    change (∫⁻ a, G (B a) ∂ρ)=∫⁻ a, G a ∂μ
    rw [← lintegral_map hG hBm,hMap]

end NHBandPoisson
