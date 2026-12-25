module

public import NHBandPoisson.CrossoverBulkRectangularReadout

/-! On an angular sector, the normalized radial estimate has an
exponential price in the angular energy and a separate tail factor
for each rectangular Wishart radius outside its chart. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped BigOperators ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "U[" k "]" => ComplexUnitary F[k]
local notation "Node[" k "]" => (F[k]×F[k]→Fin ((k+1)*(k+1)+1))

set_option maxHeartbeats 7100000 in
theorem exists_lintegral_crossoverBulkRadialAngularSector_le (k p : ℕ)
    {r A B H : ℝ} (hr : 0<r) (hA : 0≤A) (hB : 0≤B) :
    ∃ W₀ : ℕ, ∃ q₀ ρ₀ C K T β : ℝ, 0<q₀ ∧ 0<ρ₀ ∧ 0<C ∧ 1≤K ∧ 0<T ∧ 0<β ∧
      ∀ {l n W : ℕ}, 3≤l+1 → W₀≤W → n≤W → (l+1:ℝ)/W≤H →
      ∀ (s : ℂ) (z : F[k]→ℂ) (Y : J[l]→U[k]) (D d E : Finset J[l]) (t : d→Node[k])
        (e c ρ : ℝ),
      ‖s‖≤1 → (∀ j,‖z j‖≤1) → e^2≤1 → 0≤c → c*(8*(k+1:ℝ)^2)≤β →
      0≤ρ → ρ≤ρ₀ → (∀ j,‖z j-s‖≤ρ) →
      (∀ i∉D,ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i)<q₀) →
      let a := crossoverCompactDamagedPairSet D
      let g := Finset.univ \ a
      let b := (a∪d)∪E
      let ξ := ginibreRingRadialShift z Y
      let R := crossoverBulkCenteredRectangularReadout g d ξ t (‖s‖^2) e
      let μ := Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))
      (∫⁻ S in {S : J[l]→M[k] | crossoverWishartRadiusDefectSites (r/2) S=E},
          (∏ i∈a,crossoverBulkDamagedRadialPenalty n (r/2) c (S i)) *
          ENNReal.ofReal (Real.exp (A*|ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r (R S))|+
            B*ginibreWishartFieldClippedOperatorEnergy (R S))) *
          ENNReal.ofReal (∏ i∈crossoverWishartRadiusDefectSites r (R S),(1+‖R S i‖)^p) ∂μ) ≤
        ENNReal.ofReal (C * Real.exp (C*(∑ i,ginibreRingAngularGap Y i)+C*((l+1:ℝ)*ρ)+C*b.card) *
          K^(p*b.card) * (T*Real.exp (-β*W))^E.card) := by
  obtain ⟨q₀,R,C₀,hq₀,hR,hC₀,HShift⟩ := exists_crossoverBulk_radialShift_bounds_on_step_sector k hr
  obtain ⟨W₀,C₁,T,β,hC₁,hT,hβ,HBound⟩ :=
    exists_lintegral_crossoverBulkCenteredRectangularRadialSector_le (k:=k) p (H:=H) hr hA hB
  let P := A+2*B
  let Q := A*((3/2:ℝ)*(k+1:ℝ)*r)+3*B
  let C := 1+C₁+P*C₀+Q
  let K := (4+(k+1:ℝ)^3+r/2)*(2+r/2)
  have hP : 0≤P := by unfold P; positivity
  have hQ : 0≤Q := by unfold Q; positivity
  have hK : 1≤K := by
    unfold K
    exact one_le_mul_of_one_le_of_one_le
      (by nlinarith only [pow_nonneg (by positivity : 0≤(k+1:ℝ)) 3,hr])
      (by linarith only [hr])
  refine ⟨W₀,q₀,min R 1,C,K,T,β,hq₀,lt_min hR zero_lt_one,by unfold C; positivity,
    hK,hT,hβ,?_⟩
  intro l n W hN hW hn hAspect s z Y D d E t e c ρ hs hz he hc hcβ hρ hρ₀ hOff hstep a g b ξ read μ
  classical
  have ha : Finset.univ \ g=a := by ext i; simp [g]
  have hs' : ‖s‖^2≤1 := pow_le_one₀ (norm_nonneg _) hs
  have hShift := HShift hN s z Y D hs hz hstep ρ hρ (hρ₀.trans (min_le_left _ _)) hOff
  have hξ (i : J[l]) (hi : i∈g) : ‖ξ i-‖s‖^2 • (1:M[k])‖≤r/2 :=
    (hShift i (Finset.mem_sdiff.mp hi).2).2.1
  have h := HBound hW hn hAspect g d E ξ t (‖s‖^2) e c (sq_nonneg _) hs' he hc hcβ hξ
  dsimp only at h
  rw [ha] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  let v := Finset.univ \ b
  let η (i : J[l]) := ‖s‖^2 • (1:M[k])-ξ i
  let G := ∑ i,ginibreRingAngularGap Y i
  let m : ℝ := (l+1:ℝ)*ρ
  have hρ₁ : ρ≤1 := hρ₀.trans (min_le_right _ _)
  have hm : 0≤m := by unfold m; positivity
  have hG : 0≤G := Finset.sum_nonneg (fun i _ ↦ (ginibreRingAngularGap_range Y i).1)
  have hv (i : J[l]) (hi : i∈v) : i∉a := by
    intro h
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hSum (f : J[l]→ℝ)
      (hf : ∀ i∈v,f i≤C₀*(ginibreRingAngularGap Y i+ρ)) : (∑ i∈v,f i)≤C₀*(G+m) := by
    refine (Finset.sum_le_sum hf).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hC₀.le
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ ↦
      add_nonneg (ginibreRingAngularGap_range Y i).1 hρ)).trans_eq ?_
    simp [G,m,Finset.sum_add_distrib,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.cast_add]
  have hTr (i : J[l]) (hi : i∈v) : |(η i).trace.re|≤C₀*(ginibreRingAngularGap Y i+ρ) := by
    have hNeg : η i=-(ξ i-‖s‖^2 • (1:M[k])) := by unfold η; abel
    rw [hNeg,Matrix.trace_neg,Complex.neg_re,abs_neg]
    exact (hShift i (hv i hi)).2.2.2
  have hEnergy (i : J[l]) (hi : i∈v) : ‖η i‖^2≤C₀*(ginibreRingAngularGap Y i+ρ) := by
    unfold η
    rw [norm_sub_rev]
    refine ((hShift i (hv i hi)).2.2.1).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC₀.le)
    rw [pow_two]
    exact mul_le_of_le_one_right hρ hρ₁
  have hTr' := mul_le_mul_of_nonneg_left (hSum _ hTr) hA
  have hE' := mul_le_mul_of_nonneg_left (hSum _ hEnergy) (show 0≤2*B by positivity)
  let Z := A*((∑ i∈v,|(η i).trace.re|)+((3/2:ℝ)*(k+1:ℝ)*r)*(b.card:ℝ)) +
    B*(2*(∑ i∈v,‖η i‖^2)+3*(b.card:ℝ))
  change C₁*Real.exp Z*K^(p*b.card)*(T*Real.exp (-β*W))^E.card ≤
    C*Real.exp (C*G+C*m+C*b.card)*K^(p*b.card)*(T*Real.exp (-β*W))^E.card
  have hBoundZ : Z≤P*C₀*(G+m)+Q*b.card := by unfold Z P Q; linarith only [hTr',hE']
  have hCP : P*C₀≤C := by unfold C; linarith only [hQ,hC₁]
  have hCQ : Q≤C := by unfold C; linarith only [mul_nonneg hP hC₀.le,hC₁]
  have hCC : C₁≤C := by unfold C; linarith only [mul_nonneg hP hC₀.le,hQ]
  have h₁ := mul_le_mul_of_nonneg_right hCP (add_nonneg hG hm)
  have h₂ := mul_le_mul_of_nonneg_right hCQ (Nat.cast_nonneg (α:=ℝ) b.card)
  have hZ : Z≤C*G+C*m+C*b.card := by linarith only [hBoundZ,h₁,h₂]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul hCC (Real.exp_le_exp.mpr hZ) (Real.exp_nonneg _) (hC₁.le.trans hCC))
    (pow_nonneg (zero_le_one.trans hK) _)) (by positivity)

end NHBandPoisson
