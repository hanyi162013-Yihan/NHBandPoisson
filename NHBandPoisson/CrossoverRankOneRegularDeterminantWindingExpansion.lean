module

public import NHBandPoisson.CrossoverRankOneRadialDeterminantTransfer
public import NHBandPoisson.CrossoverRankOneQuadraticFixedWindingLimit

/-! The finite-width regular determinant is the flat determinant
times the exact winding sign and the quadratic likelihood, up to
the cubic local error and the exponentially small radial error. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

theorem exists_crossoverRankOneRegularDeterminant_winding_expansion {δ : ℝ}
    (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ ε r C : ℝ, 0<ε ∧ 0<r ∧ r<1 ∧ 0<C ∧ ∃ N : ℕ,
      ∀ k≥N, ∀ n : ℕ, 3≤n+1 → ∀ a : ℂ, δ≤1-‖a‖^2 →
      ∀ (b y : Fin (n+1) → ℝ) (m : ℤ), (∑ i, b i)=0 → (∑ i, y i)=2*Real.pi*(m:ℝ) →
      ∀ {ρ : ℝ}, 0≤ρ → ρ≤ε → (∀ i, |b i|≤ρ ∧ |y i|≤ρ) →
      let D₀ := ginibreFlatAugmentedSiteEdge (n+1) a
      let D := crossoverRankOneRegularSiteEdge b y (crossoverRankOneFiniteRegularMean k a y) a
      let Q := crossoverRankOneRegularQuadraticTrace a b y
      ∃ e : ℂ, D.det/D₀.det=(-1:ℂ)^m*Complex.exp (Q+e) ∧
        ‖e‖≤C*(ρ*(∑ i, ((b i)^2+(y i)^2))+((n+1:ℕ):ℝ)*r^(k+1)) := by
  obtain ⟨C₁,ε₁,hC₁,hε₁,HQ⟩ := exists_crossoverRankOneRegularQuadraticDeterminant hδ
  obtain ⟨ε₂,r,C₂,hε₂,hr₀,hr₁,hC₂,N,HR⟩ :=
    exists_crossoverRankOneRegularSiteEdge_finite_radial_log_error hδ hδ₁
  let ε := min ε₁ ε₂
  let C := C₁+C₂
  have hC : 0<C := add_pos_of_nonneg_of_pos hC₁ hC₂
  refine ⟨ε,r,C,lt_min hε₁ hε₂,hr₀,hr₁,hC,N,?_⟩
  intro k hk n hn a ha b y m hb hy ρ hρ hρ' hSize D₀ D Q
  let A := crossoverRankOneRegularSiteEdge b y (crossoverRankOneRegularMean a y) a
  let B := crossoverRankOneRegularLinearMatrix a b y
  let U := crossoverRankOneRegularQuadraticMatrix a b y
  let L := (D₀⁻¹*B).trace
  obtain ⟨z,hDet,hZ⟩ := HQ n hn a ha b y hρ (hρ'.trans (min_le_left _ _)) hSize
  obtain ⟨w,hRad,hW⟩ := HR k hk n hn a ha b y (fun i ↦
    ⟨(hSize i).1.trans (hρ'.trans (min_le_right _ _)),(hSize i).2.trans (hρ'.trans (min_le_right _ _))⟩)
  have hD₀ := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le n a hδ ha).1
  have hS : Complex.exp L=(-1:ℂ)^m :=
    exp_trace_crossoverRankOneRegularLinearMatrix_of_winding a hD₀ b y m hb hy
  have hTr : (D₀⁻¹*(B+U)).trace-((D₀⁻¹*B)*(D₀⁻¹*B)).trace/2=L+Q := by
    unfold L Q crossoverRankOneRegularQuadraticTrace
    change (D₀⁻¹*(B+U)).trace-((D₀⁻¹*B)*(D₀⁻¹*B)).trace/2 =
      (D₀⁻¹*B).trace+((D₀⁻¹*U).trace-((D₀⁻¹*B)*(D₀⁻¹*B)).trace/2)
    rw [Matrix.mul_add,Matrix.trace_add]
    ring
  change A.det=D₀.det*Complex.exp z at hDet
  change D.det=A.det*Complex.exp w at hRad
  have hE : ‖z-(L+Q)‖≤C₁*ρ*(∑ i, ((b i)^2+(y i)^2)) := by
    change ‖z-((D₀⁻¹*(B+U)).trace-((D₀⁻¹*B)*(D₀⁻¹*B)).trace/2)‖≤_ at hZ
    simpa only [hTr] using hZ
  let e := (z-(L+Q))+w
  refine ⟨e,?_,?_⟩
  · rw [hRad,hDet]
    have hSum : z+w=L+(Q+e) := by unfold e; ring
    have hd : D₀.det≠0 := hD₀.ne_zero
    calc
      _ = Complex.exp (z+w) := by rw [Complex.exp_add]; field_simp [hd]
      _ = _ := by rw [hSum,Complex.exp_add,hS]
  · refine (norm_add_le _ _).trans ((add_le_add hE hW).trans ?_)
    unfold C
    have hSS : (0:ℝ)≤∑ i, ((b i)^2+(y i)^2) := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hrn : 0≤r^(k+1) := pow_nonneg hr₀.le _
    nlinarith only [mul_nonneg hC₂.le (mul_nonneg hρ hSS),
      mul_nonneg hC₁ (mul_nonneg (Nat.cast_nonneg (n+1) : (0:ℝ)≤(n+1:ℕ)) hrn)]

end NHBandPoisson
