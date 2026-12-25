module

public import NHBandPoisson.SchurFlagFrameCoercivity
public import NHBandPoisson.GinibrePositiveFrameCyclicExpansion

/-! Off the identity Gram chart, a relative increment incurs a fixed spectral action gap. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k L : ℕ}
local notation "I" => Fin (k+1)
local notation "M" => Matrix I I ℂ

private theorem abs_exp_sub_one_bound {s r : ℝ} (hs : |s|≤r) :
    |Real.exp s-1|≤Real.exp r-1 := by
  apply abs_le.mpr
  constructor
  · have h : Real.exp (-r)≤Real.exp s := Real.exp_le_exp.mpr (abs_le.mp hs).1
    have h' : 2≤Real.exp r+Real.exp (-r) := by
      have h₁ := Real.add_one_le_exp r
      have h₂ := Real.add_one_le_exp (-r)
      linarith
    linarith
  · exact sub_le_sub_right (Real.exp_le_exp.mpr (abs_le.mp hs).2) 1

theorem norm_posDef_sub_one_le_of_log_eigenvalues (A : M) (hA : A.PosDef) {r : ℝ}
    (hr : 0≤r) (hs : ∀ i, |Real.log (hA.isHermitian.eigenvalues i)|≤r) :
    ‖A-1‖≤Real.exp r-1 := by
  let U := hA.isHermitian.eigenvectorUnitary
  let x := hA.isHermitian.eigenvalues
  let d : I → ℂ := fun i ↦ Complex.ofReal (x i-1)
  let D : M := Matrix.diagonal d
  have hU : (U:M)*(U:M)ᴴ=1 := complexUnitary_mul_conjTranspose U
  have hU' : ‖(U:M)‖=1 := CStarRing.norm_coe_unitary U
  have hD : ‖D‖≤Real.exp r-1 := by
    unfold D
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hr))).mpr
    intro i
    change ‖Complex.ofReal (x i-1)‖≤_
    have hPos : 0<x i := hA.eigenvalues_pos i
    rw [Complex.norm_real,Real.norm_eq_abs,← Real.exp_log hPos]
    exact abs_exp_sub_one_bound (hs i)
  have hEq : A-1=(U:M)*D*(U:M)ᴴ := by
    let v : I → ℂ := fun i ↦ Complex.ofReal (x i)
    have hE : A=(U:M)*Matrix.diagonal v*(U:M)ᴴ :=
      hA.isHermitian.spectral_theorem
    have hDV : D=Matrix.diagonal v-1 := by
      ext i j
      by_cases hij : i=j
      · subst j
        simp [D,d,v,Complex.ofReal_sub]
      · simp [D,d,v,Matrix.diagonal_apply_ne _ hij,Matrix.one_apply_ne hij]
    rw [hE,hDV,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hU]
  rw [hEq]
  calc
    _ ≤ ‖(U:M)*D‖*‖(U:M)ᴴ‖ := norm_mul_le _ _
    _ ≤ (‖(U:M)‖*‖D‖)*‖(U:M)ᴴ‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ _ := by rw [Matrix.l2_opNorm_conjTranspose,hU',one_mul,mul_one]; exact hD

theorem frameMassAction_lower_bound_of_increment_log_eigenvalue
    (e : Equiv.Perm (Fin L)) (H : Fin L → Mˣ) {r : ℝ}
    (hr : 0≤r) (i : Fin L) (b : I)
    (hb : r < |Real.log ((frameMassGram_posDef (frameMassIncrement e H i)).isHermitian.eigenvalues b)|) :
    (schurScalarCoercivityConstant/2)*min (r^2) r ≤
      frameMassAction (frameMassGram ∘ H) (frameMassThreePointAverage e (frameMassGram ∘ H)) := by
  let B := fun j ↦ frameMassGram (frameMassIncrement e H j)
  let G (j : Fin L) := frameMassLogSpectralCost (B j) (frameMassGram_posDef _)
  let s := Real.log ((frameMassGram_posDef (frameMassIncrement e H i)).isHermitian.eigenvalues b)
  have hSq : r^2≤s^2 := by rw [← sq_abs s]; exact pow_le_pow_left₀ hr hb.le 2
  have hCost (j : Fin L) : 0≤G j := Finset.sum_nonneg fun _ _ ↦ le_min (sq_nonneg _) (abs_nonneg _)
  have hm : min (r^2) r ≤ G i := by
    let f (p : I) := Real.log ((frameMassGram_posDef (frameMassIncrement e H i)).isHermitian.eigenvalues p)
    let cost (p : I) := min ((f p)^2) |f p|
    change min (r^2) r ≤ ∑ p : I, cost p
    calc
      _ ≤ cost b := min_le_min hSq hb.le
      _ ≤ _ := Finset.single_le_sum (f:=cost) (fun p _ ↦ le_min (sq_nonneg _) (abs_nonneg _)) (Finset.mem_univ b)
  have hAll : min (r^2) r≤∑ j, G j :=
    hm.trans (Finset.single_le_sum (fun j _ ↦ hCost j) (Finset.mem_univ i))
  exact (mul_le_mul_of_nonneg_left hAll (by positivity [schurScalarCoercivityConstant_pos])).trans
    (frameMassAction_lower_bound_increments e H)

theorem frameMassAction_lower_bound_of_increment_outside_gramChart
    (e : Equiv.Perm (Fin L)) (H : Fin L → Mˣ) {r : ℝ}
    (hr : 0≤r) (i : Fin L)
    (hi : Real.exp r-1 < ‖ginibrePositiveLeftGramDeviation (frameMassIncrement e H i)‖) :
    (schurScalarCoercivityConstant/2)*min (r^2) r ≤
      frameMassAction (frameMassGram ∘ H) (frameMassThreePointAverage e (frameMassGram ∘ H)) := by
  have hBad : ∃ b : I, r < |Real.log ((frameMassGram_posDef
      (frameMassIncrement e H i)).isHermitian.eigenvalues b)| := by
    by_contra! h
    apply not_lt_of_ge (norm_posDef_sub_one_le_of_log_eigenvalues _ (frameMassGram_posDef _) hr h) hi
  obtain ⟨b,hb⟩ := hBad
  exact frameMassAction_lower_bound_of_increment_log_eigenvalue e H hr i b hb

end NHBandPoisson
