module

public import NHBandPoisson.GinibreFrameSpectralChart
public import NHBandPoisson.GinibreFrameTailComparison

/-! The congruence-invariant Gram chart satisfies the integrated positive-frame tail bound. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal ComplexOrder

namespace NHBandPoisson

variable {k n L : ℕ}
local notation "I" => Fin (k+1)
local notation "M" => Matrix I I ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)

def ginibreFrameGramPairInside (r : ℝ) (A B : M) : Prop :=
  (B-(Complex.ofReal (Real.exp (-r))) • A).PosSemidef ∧
    ((Complex.ofReal (Real.exp r)) • A-B).PosSemidef

theorem ginibreFrameGramPairInside_congruence {r : ℝ} {A B : M}
    (h : ginibreFrameGramPairInside r A B) (T : M) :
    ginibreFrameGramPairInside r (T*A*Tᴴ) (T*B*Tᴴ) := by
  constructor
  · simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul] using
      h.1.mul_mul_conjTranspose_same T
  · simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul] using
      h.2.mul_mul_conjTranspose_same T

private theorem ginibreFrameGramPairInside_of_log_eigenvalues (A : M) (hA : A.PosDef) (r : ℝ)
    (h : ∀ i, |Real.log (hA.isHermitian.eigenvalues i)|≤r) :
    ginibreFrameGramPairInside r 1 A := by
  let U := hA.isHermitian.eigenvectorUnitary
  let x := hA.isHermitian.eigenvalues
  let D : M := Matrix.diagonal (fun i ↦ Complex.ofReal (x i))
  have hE : (U:M)*D*(U:M)ᴴ=A := hA.isHermitian.spectral_theorem.symm
  have hO : (U:M)*1*(U:M)ᴴ=1 := by rw [Matrix.mul_one,complexUnitary_mul_conjTranspose U]
  have hC (b : ℝ) : (Complex.ofReal b) • (1:M)=Matrix.diagonal (fun _ ↦ Complex.ofReal b) := by
    ext i j
    by_cases hij : i=j
    · subst j; simp
    · simp [Matrix.diagonal_apply_ne _ hij,Matrix.one_apply_ne hij]
  have hL (i : I) : Real.exp (-r) ≤ x i := by
    have h' := Real.exp_le_exp.mpr (abs_le.mp (h i)).1
    simpa only [Real.exp_log (hA.eigenvalues_pos i),x] using h'
  have hU (i : I) : x i ≤ Real.exp r := by
    have h' := Real.exp_le_exp.mpr (abs_le.mp (h i)).2
    simpa only [Real.exp_log (hA.eigenvalues_pos i),x] using h'
  have hD : ginibreFrameGramPairInside r 1 D := by
    constructor
    · rw [hC]
      change (Matrix.diagonal (fun i : I ↦ Complex.ofReal (x i)) -
        Matrix.diagonal (fun _ : I ↦ Complex.ofReal (Real.exp (-r)))).PosSemidef
      rw [Matrix.diagonal_sub]
      apply Matrix.PosSemidef.diagonal
      intro i
      simp only [← Complex.ofReal_sub]
      exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hL i),rfl⟩
    · rw [hC]
      change (Matrix.diagonal (fun _ : I ↦ Complex.ofReal (Real.exp r)) -
        Matrix.diagonal (fun i : I ↦ Complex.ofReal (x i))).PosSemidef
      rw [Matrix.diagonal_sub]
      apply Matrix.PosSemidef.diagonal
      intro i
      simp only [← Complex.ofReal_sub]
      exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hU i),rfl⟩
  have hh := ginibreFrameGramPairInside_congruence hD (U:M)
  rwa [hE,hO] at hh

theorem frameMassAction_lower_bound_of_gramPairOutside
    (e : Equiv.Perm (Fin L)) (H : Fin L → Mˣ) {r : ℝ}
    (hr : 0≤r) (i : Fin L)
    (hi : ¬ginibreFrameGramPairInside r (frameMassGram (H i)) (frameMassGram (H (e i)))) :
    (schurScalarCoercivityConstant/2)*min (r^2) r ≤
      frameMassAction (frameMassGram ∘ H) (frameMassThreePointAverage e (frameMassGram ∘ H)) := by
  let g := frameMassIncrement e H i
  let B := frameMassGram g
  have hB := frameMassGram_posDef g
  have hBad : ∃ b : I, r < |Real.log (hB.isHermitian.eigenvalues b)| := by
    by_contra! h
    have hInside := ginibreFrameGramPairInside_of_log_eigenvalues B hB r h
    have hInside' := ginibreFrameGramPairInside_congruence hInside (H i:M)
    have hN : H i*g=H (e i) := by
      dsimp only [g,frameMassIncrement]
      rw [← mul_assoc,mul_inv_cancel,one_mul]
    have hEq : (H i:M)*B*(H i:M)ᴴ=frameMassGram (H (e i)) := by
      rw [← hN]
      simp only [B,frameMassGram,Units.val_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [Matrix.mul_one,hEq] at hInside'
    exact hi hInside'
  obtain ⟨b,hb⟩ := hBad
  exact frameMassAction_lower_bound_of_increment_log_eigenvalue e H hr i b hb

def ginibreAnchoredFrameOutsideGramChart (r : ℝ) : Set (Fin n → X) :=
  ⋃ i : Fin (n+1), {y | ¬ginibreFrameGramPairInside r (anchoredConeField y i)
    (anchoredConeField y (finRotate (n+1) i))}

private theorem continuous_anchoredConeField_at_site (i : Fin (n+1)) :
    Continuous (fun y : Fin n → X ↦ anchoredConeField y i) := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact continuous_const
  · exact (continuous_hermitianMatrixOfCoordinates _).comp (continuous_apply j)

theorem measurableSet_ginibreAnchoredFrameOutsideGramChart (r : ℝ) :
    MeasurableSet (ginibreAnchoredFrameOutsideGramChart (k:=k) (n:=n) r) := by
  unfold ginibreAnchoredFrameOutsideGramChart
  apply MeasurableSet.iUnion
  intro i
  let F (y : Fin n → X) := anchoredConeField y i
  let G (y : Fin n → X) := anchoredConeField y (finRotate (n+1) i)
  have hF : Continuous F := continuous_anchoredConeField_at_site i
  have hG : Continuous G := continuous_anchoredConeField_at_site (finRotate (n+1) i)
  have h₁ := hG.sub (hF.const_smul (Complex.ofReal (Real.exp (-r))))
  have h₂ := (hF.const_smul (Complex.ofReal (Real.exp r))).sub hG
  exact ((Matrix.posSemidef_is_closed.preimage h₁).inter
    (Matrix.posSemidef_is_closed.preimage h₂)).measurableSet.compl

theorem anchored_frameMassAction_lower_bound_of_outsideGramChart {r : ℝ}
    (hr : 0≤r) {y : Fin n → X} (hy : y ∈ ginibreAnchoredFrameOutsideGramChart r)
    (hPos : ∀ i, (hermitianMatrixOfCoordinates (y i)).PosDef) :
    (schurScalarCoercivityConstant/2)*min (r^2) r ≤ frameMassAction (anchoredConeField y)
      (frameMassThreePointAverage (finRotate (n+1)) (anchoredConeField y)) := by
  let A := anchoredConeField y
  let e := finRotate (n+1)
  have hA (i : Fin (n+1)) : (A i).PosDef :=
    Fin.cases Matrix.PosDef.one (fun j ↦ hPos j) i
  choose T hT hSq using fun i ↦ exists_posDef_squareRoot (hA i)
  let H (i : Fin (n+1)) : Mˣ := (hT i).isUnit.unit
  have hGram (i : Fin (n+1)) : frameMassGram (H i)=A i := by
    have hEq : (H i:M)=T i := (hT i).isUnit.unit_spec
    unfold frameMassGram
    rw [hEq,(hT i).isHermitian,hSq i]
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
  change ¬ginibreFrameGramPairInside r (A i) (A (e i)) at hi
  rw [← hGram i,← hGram (e i)] at hi
  have hh := frameMassAction_lower_bound_of_gramPairOutside e H hr i hi
  change _ ≤ frameMassAction A (frameMassThreePointAverage e A)
  rw [show A=frameMassGram ∘ H from (funext hGram).symm]
  exact hh

theorem lintegral_ginibrePositiveFrameConeWeight_outsideGramChart
    (W w : ℕ) (hW : 0<W) (hw : k+1<w) (hkw : 2*(k+1)≤w) {a q c r : ℝ} (ha : 0<a)
    (haW : a*(W:ℝ)≤w) (hq : 0≤q) (hc : 0≤c) (hr : 0≤r)
    (hWidth : ((6*w:ℕ):ℝ)+c≤(1-q)*W) :
    (∫⁻ y in ginibreAnchoredFrameOutsideGramChart (k:=k) (n:=n) r,
       ginibrePositiveFrameConeWeight W q (anchoredConeField y)
        ∂Measure.pi (fun _ : Fin n ↦ hermitianConeMeasure (k+1))) ≤
      ENNReal.ofReal (ginibreFlatPositiveFrameGaussianVolume (k+1) (n+1) W*
        Real.exp (-c*((schurScalarCoercivityConstant/2)*min (r^2) r)+
          (n:ℝ)*ginibreFrameTailRate (k+1) a)) :=
  lintegral_ginibrePositiveFrameConeWeight_actionTail_le_gaussianVolume W w hW hw hkw ha
    haW hq hc hWidth (measurableSet_ginibreAnchoredFrameOutsideGramChart r)
      (fun _ hy hP ↦ anchored_frameMassAction_lower_bound_of_outsideGramChart hr hy hP)

end NHBandPoisson
