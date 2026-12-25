module

public import NHBandPoisson.CrossoverRankOneRegularLikelihoodMoments
public import NHBandPoisson.CrossoverGaussianWindingSum

/-! The Gaussian winding action absorbs the costs of the
regular likelihood and yields an absolute summable envelope. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace NHBandPoisson

theorem abs_crossoverRankOneWindingMean_le_of_chart {l k : ℕ} {ρ : ℝ} {a : ℂ} {m : ℤ}
    {x : (Fin (l+1) → ℝ) × (Fin (l+1) → ℝ)}
    (hx : x∈crossoverRankOneRegularChartReference ρ k a m) :
    |crossoverRankOneWindingMean (l+1) m|≤ρ := by
  apply abs_crossoverPinnedShift_le_of_chart (q:=‖a‖^2) (W:=((k+1:ℕ):ℝ)) x.2
  intro i
  exact (le_add_of_nonneg_left (abs_nonneg (crossoverRankOneScalarReference
    (‖a‖^2) ((k+1:ℕ):ℝ) x.1 i))).trans (hx i)

theorem crossoverRankOneCutRegularLikelihood_eq_zero_of_winding {l : ℕ}
    (ρ : ℝ) (k : ℕ) (a : ℂ) (m : ℤ) (h : ρ < |crossoverRankOneWindingMean (l+1) m|)
    (x : (Fin (l+1) → ℝ) × (Fin (l+1) → ℝ)) :
    crossoverRankOneCutRegularLikelihood ρ k a m x=0 := by
  have hx : x∉crossoverRankOneRegularChartReference ρ k a m := fun hx ↦
    (not_le_of_gt h) (abs_crossoverRankOneWindingMean_le_of_chart hx)
  unfold crossoverRankOneCutRegularLikelihood crossoverRankOneCutScalarLikelihood
  rw [indicator_of_notMem hx,zero_mul]

def crossoverRankOneReferenceWindingWeight (q W : ℝ) (L : ℕ) (m : ℤ) : ℝ :=
  Real.exp (-((1-q)/3)*W*(L:ℝ)*(crossoverRankOneWindingMean L m)^2)

theorem crossoverRankOneReferenceWindingWeight_eq (q W : ℝ) (L : ℕ) (m : ℤ)
    (hq : q<1) (hW : 0<W) (hL : 0<L) :
    crossoverRankOneReferenceWindingWeight q W L m =
      crossoverGaussianWindingWeight (3*((L:ℝ)/W)/(2*(1-q))) m := by
  unfold crossoverRankOneReferenceWindingWeight crossoverGaussianWindingWeight crossoverRankOneWindingMean
  congr 1
  have hl : (L:ℝ)≠0 := Nat.cast_ne_zero.mpr hL.ne'
  have hq' : 1-q≠0 := (sub_pos.mpr hq).ne'
  field_simp [hl,hW.ne',hq']

theorem crossoverRankOneReferenceWindingWeight_mul_exp_cost_le
    {l : ℕ} {q W δ A C : ℝ} (m : ℤ)
    (hW : 0<W) (hA : 0<A) (hδ : 0<δ) (hC : 0≤C) (hQ : δ≤1-q)
    (hR : ((l+1:ℕ):ℝ)/W≤A)
    (hSmall : C*(crossoverRankOneWindingMean (l+1) m)^2≤δ/12)
    (hWide : C≤(δ/12)*W) :
    let L := ((l+1:ℕ):ℝ)
    let d := crossoverRankOneWindingMean (l+1) m
    crossoverRankOneReferenceWindingWeight q W (l+1) m*
      Real.exp (C*(L/W+W*L*d^4+L*d^2)) ≤
      Real.exp (C*A)*crossoverGaussianWindingWeight (3*A/δ) m := by
  intro L d
  let E := (2*Real.pi*(m:ℝ))^2
  have hL₀ : 0<L := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hD : W*L*d^2=(W/L)*E := by
    unfold d E crossoverRankOneWindingMean
    change W*L*(2*Real.pi*(m:ℝ)/L)^2=W/L*(2*Real.pi*(m:ℝ))^2
    field_simp [hL₀.ne']
  have hInv : 1/A≤W/L := by
    apply (div_le_div_iff₀ hA hL₀).2
    simpa only [one_mul,mul_comm W A] using (div_le_iff₀ hW).mp hR
  have hC₄ : C*(W*L*d^4)≤(δ/12)*(W*L*d^2) := by
    have hh := mul_le_mul_of_nonneg_right hSmall (show 0≤W*L*d^2 by positivity)
    calc
      _ = (C*d^2)*(W*L*d^2) := by ring
      _ ≤ _ := hh
  have hC₂ : C*(L*d^2)≤(δ/12)*(W*L*d^2) := by
    have hh := mul_le_mul_of_nonneg_right hWide (show 0≤L*d^2 by positivity)
    exact hh.trans_eq (by ring)
  have hQ₂ : (δ/3)*(W*L*d^2)≤((1-q)/3)*(W*L*d^2) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hQ (by norm_num)) (by positivity)
  have hE₀ : (δ/6)*(E/A)≤(δ/6)*(W*L*d^2) := by
    rw [hD,show E/A=(1/A)*E by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hInv (show 0≤E from sq_nonneg _)) (by positivity)
  have hExp : -((1-q)/3)*W*L*d^2+C*(L/W+W*L*d^4+L*d^2)≤C*A-(δ/6)*(E/A) := by
    have hCA := mul_le_mul_of_nonneg_left hR hC
    nlinarith only [hCA,hC₄,hC₂,hQ₂,hE₀]
  unfold crossoverRankOneReferenceWindingWeight
  rw [← Real.exp_add]
  refine (Real.exp_le_exp.mpr hExp).trans_eq ?_
  unfold crossoverGaussianWindingWeight
  rw [← Real.exp_add]
  congr 1
  unfold E
  field_simp [hA.ne',hδ.ne']
  ring

set_option maxHeartbeats 2400000 in
theorem exists_integral_norm_crossoverRankOneCutRegularLikelihood_winding_le
    {δ A : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hA : 0<A) :
    ∃ r K : ℝ, 0<r ∧ 0<K ∧ ∃ N : ℕ, ∀ k≥N,
      ∀ l : ℕ, 3≤l+1 → ((l+1:ℕ):ℝ)/((k+1:ℕ):ℝ)≤A →
      ∀ a : ℂ, δ≤1-‖a‖^2 → ∀ m : ℤ, ∀ {ρ : ℝ}, 0<ρ → ρ≤r →
      let W := ((k+1:ℕ):ℝ)
      let ν := crossoverGaussianBlockLaw (l+1)
      let U := crossoverRankOneCutRegularLikelihood (l:=l) ρ k a m
      Integrable U (ν.prod ν) ∧
        crossoverRankOneReferenceWindingWeight (‖a‖^2) W (l+1) m*
          (∫ x, ‖U x‖ ∂ν.prod ν)≤K*crossoverGaussianWindingWeight (3*A/δ) m := by
  obtain ⟨r₀,C,K₀,hr₀,hC,hK₀,N₀,H⟩ :=
    exists_integral_norm_pow_crossoverRankOneCutRegularLikelihood_le hδ hδ₁ hA (p:=1) (by decide)
  let r := min r₀ (Real.sqrt (δ/(12*C)))
  let K := K₀*Real.exp (C*A)
  obtain ⟨N₁,hN₁⟩ := exists_nat_gt (12*C/δ)
  refine ⟨r,K,lt_min hr₀ (Real.sqrt_pos.mpr (by positivity)),
    mul_pos hK₀ (Real.exp_pos _),max N₀ N₁,?_⟩
  intro k hk l hL hRatio a ha m ρ hρ hCut W ν U
  let L := ((l+1:ℕ):ℝ)
  let q := ‖a‖^2
  let d := crossoverRankOneWindingMean (l+1) m
  have hW : 0<W := Nat.cast_pos.mpr (Nat.succ_pos _)
  obtain ⟨hI,hM⟩ := H k ((le_max_left _ _).trans hk) l hL hRatio a ha m hρ
    (hCut.trans (min_le_left _ _))
  have hI' : Integrable (fun x ↦ ‖U x‖) (ν.prod ν) := by simpa only [pow_one] using hI
  refine ⟨(integrable_norm_iff (measurable_crossoverRankOneCutRegularLikelihood hL _ _ _ _).aestronglyMeasurable).mp hI',?_⟩
  by_cases hd : |d|≤ρ
  · have hSmall : C*d^2≤δ/12 := by
      have hSq := pow_le_pow_left₀ (abs_nonneg d)
        (hd.trans (hCut.trans (min_le_right _ _))) 2
      rw [sq_abs,Real.sq_sqrt (show 0≤δ/(12*C) by positivity)] at hSq
      refine (mul_le_mul_of_nonneg_left hSq hC.le).trans_eq ?_
      field_simp [hC.ne']
    have hWide : C≤(δ/12)*W := by
      have h := hN₁.le.trans ((Nat.cast_le.mpr ((le_max_right _ _).trans hk)).trans
        (Nat.cast_le.mpr (Nat.le_succ k)))
      change 12*C/δ≤W at h
      have h' := (div_le_iff₀ hδ).mp h
      linarith only [h']
    have hQ : δ≤1-q := ha
    have hR : L/W≤A := hRatio
    have hM' : (∫ x, ‖U x‖ ∂ν.prod ν)≤K₀*Real.exp (C*(L/W+W*L*d^4+L*d^2)) := by
      simpa only [pow_one] using hM
    have hWinding := crossoverRankOneReferenceWindingWeight_mul_exp_cost_le m hW hA hδ hC.le
      hQ hR hSmall hWide
    refine (mul_le_mul_of_nonneg_left hM' (Real.exp_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hWinding hK₀.le).trans_eq (by unfold K; ring)
  · have hU : ∀ x, U x=0 := crossoverRankOneCutRegularLikelihood_eq_zero_of_winding _ _ _ _
      (lt_of_not_ge hd)
    simp only [hU,norm_zero,integral_zero,mul_zero]
    exact mul_nonneg (mul_nonneg hK₀.le (Real.exp_nonneg _)) (Real.exp_nonneg _)

end NHBandPoisson
