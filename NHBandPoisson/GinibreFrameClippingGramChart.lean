module

public import NHBandPoisson.GinibreFrameGramLocalInverse
public import NHBandPoisson.GinibreFrameClippingBox
public import NHBandPoisson.GinibrePositiveFrameOffChart

/-! A fixed Gram chart is contained in the clipping box after exact closure. -/

@[expose] public noncomputable section

open Matrix Set
open scoped ComplexOrder Matrix.Norms.L2Operator Topology

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin (k+1)
local notation "M" => Matrix I I ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "K" => GinibreHermitianComponent (k+1)
local notation "U" => (K → RingIncrements (n+1))

theorem log_eigenvalues_le_of_ginibreFrameGramPairInside {r : ℝ} {A : M} (hA : A.PosDef)
    (h : ginibreFrameGramPairInside r 1 A) (i : I) :
    |Real.log (hA.isHermitian.eigenvalues i)|≤r := by
  let Q := hA.isHermitian.eigenvectorUnitary
  let x := hA.isHermitian.eigenvalues
  let D : M := Matrix.diagonal (fun i ↦ Complex.ofReal (x i))
  have hE : (Q:M)*D*(Q:M)ᴴ=A := hA.isHermitian.spectral_theorem.symm
  have hO : (Q:M)ᴴ*(Q:M)=1 := complexUnitary_conjTranspose_mul Q
  have hD : (Q:M)ᴴ*A*((Q:M)ᴴ)ᴴ=D := by
    rw [← hE,Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc (Q:M)ᴴ ((Q:M)*D) (Q:M)ᴴ,← Matrix.mul_assoc (Q:M)ᴴ (Q:M) D,
      hO,one_mul,Matrix.mul_assoc,hO,mul_one]
  have hI : (Q:M)ᴴ*1*((Q:M)ᴴ)ᴴ=1 := by
    rw [Matrix.mul_one,Matrix.conjTranspose_conjTranspose,hO]
  have hInside := ginibreFrameGramPairInside_congruence h (Q:M)ᴴ
  rw [hD,hI] at hInside
  have hC (b : ℝ) : (Complex.ofReal b) • (1:M)=Matrix.diagonal (fun _ ↦ Complex.ofReal b) := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp
    · simp [Matrix.diagonal_apply_ne _ hij,Matrix.one_apply_ne hij]
  obtain ⟨hLo,hHi⟩ := hInside
  rw [hC,Matrix.diagonal_sub] at hLo hHi
  have hL := (Complex.nonneg_iff.mp ((Matrix.posSemidef_diagonal_iff.mp hLo) i)).1
  have hH := (Complex.nonneg_iff.mp ((Matrix.posSemidef_diagonal_iff.mp hHi) i)).1
  simp only [Complex.sub_re,Complex.ofReal_re] at hL hH
  apply abs_le.mpr
  constructor
  · apply Real.exp_le_exp.mp
    rw [Real.exp_log (hA.eigenvalues_pos i)]
    exact sub_nonneg.mp hL
  · apply Real.exp_le_exp.mp
    rw [Real.exp_log (hA.eigenvalues_pos i)]
    exact sub_nonneg.mp hH

theorem exists_ginibreFrameGramChart_radius {ε : ℝ} (hε : 0<ε) :
    ∃ r > (0:ℝ), ∀ x : HermitianMatrixCoordinates (k+1),
      ginibreFrameGramPairInside r 1 (frameMassGram (ginibreFrameTriangularUnit x)) →
        ∀ p, |ginibreHermitianTangentComponent x p|≤ε := by
  let F := ginibreFrameCoordinatesOfGram (k+1) ∘ hermitianMatrixReadout (n:=k+1)
  have hF : ContinuousAt F (1:M) :=
    (continuousAt_ginibreFrameCoordinatesOfGram_readout_one (k+1)).comp
      (continuous_hermitianMatrixReadout (k+1)).continuousAt
  have hF₀ : F 1=0 := ginibreFrameCoordinatesOfGram_readout_one (k+1)
  have hNear (p : K) : ∀ᶠ A : M in 𝓝 (1:M), |ginibreHermitianTangentComponent (F A) p|<ε := by
    let T := (ginibreHermitianTangentComponentLinear p).toContinuousLinearMap
    have hT := continuous_abs.continuousAt.comp (T.continuous.continuousAt.comp hF)
    have h₀ : |T (F 1)|<ε := by simpa only [hF₀,map_zero,abs_zero] using hε
    exact hT.eventually (Iio_mem_nhds h₀)
  obtain ⟨d,hd,hBox⟩ := Metric.eventually_nhds_iff_ball.mp (Filter.eventually_all.mpr hNear)
  let r := Real.log (1+d/2)
  have hr : 0<r := Real.log_pos (by linarith)
  refine ⟨r,hr,?_⟩
  intro x hx p
  let A := frameMassGram (ginibreFrameTriangularUnit x)
  have hA := frameMassGram_posDef (ginibreFrameTriangularUnit x)
  have hNorm := norm_posDef_sub_one_le_of_log_eigenvalues A hA hr.le
    (log_eigenvalues_le_of_ginibreFrameGramPairInside hA hx)
  have hExp : Real.exp r-1=d/2 := by
    rw [Real.exp_log (by linarith : 0<1+d/2)]
    ring
  have hDist : A ∈ Metric.ball 1 d := by
    rw [hExp] at hNorm
    rw [Metric.mem_ball,dist_eq_norm]
    exact hNorm.trans_lt (by linarith)
  have hR : F A=x := ginibreFrameCoordinatesOfGram_leftInverse (k+1) x
  simpa only [hR] using (hBox A hDist p).le

theorem ginibreFrameGramPairInside_increment (e : Equiv.Perm (Fin (n+1))) (H : Fin (n+1) → Mˣ)
    {r : ℝ} (i : Fin (n+1))
    (h : ginibreFrameGramPairInside r (frameMassGram (H i)) (frameMassGram (H (e i)))) :
    ginibreFrameGramPairInside r 1 (frameMassGram (frameMassIncrement e H i)) := by
  have hGram (V T : M) : T*(V*Vᴴ)*Tᴴ=(T*V)*(T*V)ᴴ := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hv : ((H i)⁻¹:Mˣ).val*(H i).val=1 := by simp
  have h' := ginibreFrameGramPairInside_congruence h ((H i)⁻¹:Mˣ).val
  simpa only [frameMassGram,hGram,hv,Matrix.conjTranspose_one,Matrix.one_mul,frameMassIncrement,
    Units.val_mul] using h'

theorem exists_ginibreFrameClippingBox_compl_subset_outsideGramChart
    {ε : ℝ} (hε : 0<ε) (k : ℕ) :
    ∃ r > (0:ℝ), ∀ (n : ℕ) (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)),
      x ∉ ginibreFrameClippingBox (k:=k) ε →
      ginibreFrameHaarPath n 1
          (ginibreFrameSuccessiveClosure n (k+1) (ginibreFrameTangentFreeCoordinates x)).1 ∈
        ginibreAnchoredFrameOutsideGramChart (k:=k) r := by
  obtain ⟨r,hr,hRadius⟩ := exists_ginibreFrameGramChart_radius (k:=k) hε
  refine ⟨r,hr,?_⟩
  intro n x hOut
  contrapose! hOut
  let y := (ginibreFrameSuccessiveClosure n (k+1) (ginibreFrameTangentFreeCoordinates x)).1
  let H := ginibreFrameUnitPath n 1 y
  let e := finRotate (n+1)
  have hP (i : Fin (n+1)) :
      ginibreFrameGramPairInside r (frameMassGram (H i)) (frameMassGram (H (e i))) := by
    by_contra hi
    apply hOut
    apply Set.mem_iUnion.mpr
    refine ⟨i,?_⟩
    simpa only [Set.mem_ofPred_eq,anchoredConeField_ginibreFrameHaarPath,Function.comp_apply] using hi
  intro i p
  have hi := ginibreFrameGramPairInside_increment e H i (hP i)
  have he := ginibreFrameCloseCoordinates_increment y i
  change (frameMassIncrement e H i).val=ginibreFrameTriangular (ginibreFrameClosedTangentField x i) at he
  apply hRadius (ginibreFrameClosedTangentField x i) _ p
  simpa only [frameMassGram,he,ginibreFrameTriangularUnit_val] using hi

end NHBandPoisson
