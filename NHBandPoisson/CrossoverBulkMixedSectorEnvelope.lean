module

public import NHBandPoisson.CrossoverBulkRadialAngularSector

/-! Summing the rectangular Wishart sectors preserves the polynomial
weight of every exceptional radial row in a mixed contour term. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped BigOperators ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "Node[" k "]" => (F[k]×F[k]→Fin ((k+1)*(k+1)+1))

variable {k l : ℕ}

def crossoverBulkRadialDeterminantWeight (r A B v : ℝ) (p : ℕ) (R : J[l]→M[k]) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (A*|ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r R)|+
    B*ginibreWishartFieldClippedOperatorEnergy R)) *
    ∏ i,crossoverWishartRadiusDefectWeight r v p (R i)

theorem measurable_crossoverBulkRadialDeterminantWeight (r A B v : ℝ) (p : ℕ) :
    Measurable (crossoverBulkRadialDeterminantWeight (k:=k) (l:=l) r A B v p) := by
  unfold crossoverBulkRadialDeterminantWeight
  exact ((((continuous_abs.measurable.comp (measurable_ginibreWishartFieldCenteredTrace.comp
    (measurable_crossoverWishartRadiusClip r))).const_mul A).add
    (measurable_ginibreWishartFieldClippedOperatorEnergy.const_mul B)).exp.ennreal_ofReal).mul
      (Finset.measurable_fun_prod _ fun i _ ↦
        (measurable_crossoverWishartRadiusDefectWeight r v p).comp (measurable_pi_apply i))

theorem crossoverBulkRadialDeterminantWeight_eq (r A B v : ℝ) (hv : 0≤v) (p : ℕ) (R : J[l]→M[k]) :
    let E := crossoverWishartRadiusDefectSites r R
    crossoverBulkRadialDeterminantWeight r A B v p R =
      ENNReal.ofReal (Real.exp (A*|ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r R)|+
        B*ginibreWishartFieldClippedOperatorEnergy R)) *
      (ENNReal.ofReal (v^(p*E.card)) * ENNReal.ofReal (∏ i∈E,(1+‖R i‖)^p)) := by
  classical
  intro E
  unfold crossoverBulkRadialDeterminantWeight
  congr 1
  have he : (∏ i,crossoverWishartRadiusDefectWeight r v p (R i)) =
      ∏ i∈E,ENNReal.ofReal ((v*(1+‖R i‖))^p) := by
    unfold E crossoverWishartRadiusDefectSites
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : crossoverWishartRadiusDefect r R i
    · rw [ite_eq_left hi,crossoverWishartRadiusDefectWeight,ite_eq_left (show r<‖R i-1‖ from hi)]
    · rw [ite_eq_right hi,crossoverWishartRadiusDefectWeight,ite_eq_right (show ¬r<‖R i-1‖ from hi)]
  rw [he,← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity)]
  simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_const,← pow_mul]
  exact ENNReal.ofReal_mul (pow_nonneg hv _)

theorem crossoverWishartRadiusDefectSites_centeredRectangular_subset
    (g d : Finset J[l]) (ξ : J[l]→M[k]) (t : d→Node[k]) {q e r : ℝ}
    (hξ : ∀ i∈g,‖ξ i-q • (1:M[k])‖≤r/2) (S : J[l]→M[k]) :
    crossoverWishartRadiusDefectSites r (crossoverBulkCenteredRectangularReadout g d ξ t q e S) ⊆
      ((Finset.univ \ g)∪d)∪crossoverWishartRadiusDefectSites (r/2) S := by
  intro i hi
  by_contra hn
  have hg : i∈g := by
    by_contra hg
    exact hn (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [hg])))
  have hd : i∉d := fun h ↦ hn (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hS : ‖S i-1‖≤r/2 := le_of_not_gt fun h ↦
    hn (Finset.mem_union_right _ ((mem_crossoverWishartRadiusDefectSites S i).mpr h))
  have hDist : ‖crossoverBulkCenteredRectangularReadout g d ξ t q e S i-1‖≤r := by
    rw [crossoverBulkCenteredRectangularReadout_intact g d ξ t q e S hg hd,
      show S i+(q • (1:M[k])-ξ i)-1=(S i-1)+(q • (1:M[k])-ξ i) by abel]
    have hOther : ‖q • (1:M[k])-ξ i‖≤r/2 := (norm_sub_rev _ _).trans_le (hξ i hg)
    exact (norm_add_le _ _).trans ((add_le_add hS hOther).trans_eq (by ring))
  exact (not_lt_of_ge hDist) ((mem_crossoverWishartRadiusDefectSites _ _).mp hi)

set_option maxHeartbeats 8000000 in
theorem exists_lintegral_crossoverBulkMixedSectorEnvelope_le (k p : ℕ)
    {r A B H qMax : ℝ} (hr : 0<r) (hA : 0≤A) (hB : 0≤B) (hrq : r≤1-qMax) :
    ∃ W₀ : ℕ, ∃ C K L₀ U β : ℝ, 0<C ∧ 1≤K ∧ 0≤L₀ ∧ 0<U ∧ 0<β ∧
      ∀ {l n : ℕ}, 3≤l+1 → W₀≤k+1+n → (l+1:ℝ)/(k+1+n:ℕ)≤H →
      ∀ (g d : Finset J[l]) (ξ : J[l]→M[k]) (t : d→Node[k]) (z : F[k]→ℂ)
        (Y : J[l]→ComplexUnitary F[k]) (q e c v : ℝ),
        0≤q → q≤1 → 0≤e → (∀ j,‖z j‖≤e) → e^2≤qMax →
        0≤c → c≤ginibreRingRadialAngularRate (k+1) (r/2) qMax → c*(8*(k+1:ℝ)^2)≤β →
        1≤v → (∀ i∈g,‖ξ i-q • (1:M[k])‖≤r/2) →
      let w : ℝ := (k+1+n:ℕ)
      let a := Finset.univ \ g
      let η (i : J[l]) := q • (1:M[k])-ξ i
      let L := A*(∑ i∈g,|(η i).trace.re|)+2*B*(∑ i∈g,‖η i‖^2)
      let f (R : J[l]→M[k]) := crossoverBulkRadialDeterminantWeight r A B v p
        (fun i ↦ R i+q • (1:M[k]))
      (∫⁻ R : J[l]→M[k], (∏ i∈a, ENNReal.ofReal (‖ginibreRingOrdinaryRedistributedFactor z R Y i‖^n)) *
        f (crossoverBulkMixedRadialReadout g d ξ t R) ∂Measure.pi (crossoverBulkMixedRadialLaw w n g)) ≤
      (∏ i∈a, ginibreWishartTiltMass w (k+1) n *
        ENNReal.ofReal (Real.exp (w*(k+1:ℝ)*e^2-c*(n:ℝ)*ginibreRingAngularGap Y i))) *
      (ENNReal.ofReal (C*Real.exp L)*∑ E : Finset J[l],
        ENNReal.ofReal ((Real.exp L₀*(v*K)^p)^((a∪d∪E).card) * (U*Real.exp (-β*w))^E.card)) := by
  obtain ⟨W₀,C,U,β,hC,hU,hβ,HBound⟩ :=
    exists_lintegral_crossoverBulkCenteredRectangularRadialSector_le (k:=k) p (H:=H) hr hA hB
  let K := (4+(k+1:ℝ)^3+r/2)*(2+r/2)
  let L₀ := A*((3/2:ℝ)*(k+1:ℝ)*r)+3*B
  have hL₀ : 0≤L₀ := by unfold L₀; positivity
  have hK : 1≤K := by unfold K; nlinarith only [hr,pow_nonneg (by positivity : 0≤(k+1:ℝ)) 3]
  refine ⟨W₀,C,K,L₀,U,β,hC,hK,hL₀,hU,hβ,?_⟩
  intro l n hL hW₀ hAspect g d ξ t z Y q e c v hq hq₁ he hz heq hc hc' hcβ hv hξ w a η L f
  classical
  have hW : 0<w := by unfold w; positivity
  have he₁ : e^2≤1 := heq.trans (by linarith only [hrq,hr])
  have hf : Measurable f :=
    (measurable_crossoverBulkRadialDeterminantWeight r A B v p).comp
      (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).add_const _)
  have hMix := lintegral_crossoverBulkMixedRadial_le_rectangular hL hW n z Y he hz heq
    (half_pos hr) (by linarith only [hrq]) hc hc' g d ξ t f hf
  let Read := crossoverBulkCenteredRectangularReadout g d ξ t q e
  let μ := Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw w (k+1+n) (k+1))
  let m (S : J[l]→M[k]) := (∏ i∈a,crossoverBulkDamagedRadialPenalty n (r/2) c (S i)) *
    crossoverBulkRadialDeterminantWeight r A B v p (Read S)
  let T₀ := ∏ i∈a, ginibreWishartTiltMass w (k+1) n *
    ENNReal.ofReal (Real.exp (w*(k+1:ℝ)*e^2-c*(n:ℝ)*ginibreRingAngularGap Y i))
  have hReadEq (S : J[l]→M[k]) :
      f (crossoverBulkMixedRadialReadout g d (fun i ↦ if i∈g then ξ i else 0) t
        (fun i ↦ if i∈g then S i else S i-((e^2:ℝ):ℂ) • (1:M[k]))) =
      crossoverBulkRadialDeterminantWeight r A B v p (Read S) := by
    unfold f Read crossoverBulkCenteredRectangularReadout
    congr 1
  dsimp only at hMix
  simp_rw [hReadEq] at hMix
  change _≤T₀*(∫⁻ S,m S ∂μ) at hMix
  refine hMix.trans (mul_le_mul' le_rfl ?_)
  let Sector (E : Finset J[l]) := {S : J[l]→M[k] | crossoverWishartRadiusDefectSites (r/2) S=E}
  have hCover : (⋃ E : Finset J[l],Sector E)=univ := by
    ext S
    simp only [mem_iUnion,mem_univ,iff_true]
    exact ⟨crossoverWishartRadiusDefectSites (r/2) S,rfl⟩
  have hPart := lintegral_iUnion_le (μ:=μ) Sector m
  rw [hCover,Measure.restrict_univ,tsum_fintype] at hPart
  rw [Finset.mul_sum]
  refine hPart.trans (Finset.sum_le_sum fun E _ ↦ ?_)
  let b := a∪d∪E
  let vE := Finset.univ \ b
  let s (S : J[l]→M[k]) := (∏ i∈a,crossoverBulkDamagedRadialPenalty n (r/2) c (S i)) *
    ENNReal.ofReal (Real.exp (A*|ginibreWishartFieldCenteredTrace
      (crossoverWishartRadiusClip r (Read S))|+B*ginibreWishartFieldClippedOperatorEnergy (Read S))) *
    ENNReal.ofReal (∏ i∈crossoverWishartRadiusDefectSites r (Read S),(1+‖Read S i‖)^p)
  let Z := A*((∑ i∈vE,|(η i).trace.re|)+((3/2:ℝ)*(k+1:ℝ)*r)*(b.card:ℝ)) +
    B*(2*(∑ i∈vE,‖η i‖^2)+3*(b.card:ℝ))
  have hInt : (∫⁻ S in Sector E,m S ∂μ)≤ENNReal.ofReal (v^(p*b.card))*(∫⁻ S in Sector E,s S ∂μ) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (measurableSet_crossoverWishartRadiusDefectSector _ _) ?_
    intro S hS
    have hE : crossoverWishartRadiusDefectSites (r/2) S=E := hS
    have hV := crossoverWishartRadiusDefectSites_centeredRectangular_subset g d ξ t (e:=e) hξ S
    rw [hE] at hV
    have hPow : ENNReal.ofReal (v^(p*(crossoverWishartRadiusDefectSites r (Read S)).card)) ≤
        ENNReal.ofReal (v^(p*b.card)) :=
      ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hv
        (Nat.mul_le_mul_left _ (Finset.card_le_card hV)))
    unfold m s
    rw [crossoverBulkRadialDeterminantWeight_eq r A B v (zero_le_one.trans hv)]
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' hPow le_rfl))).trans_eq ?_
    ac_rfl
  have hBound := HBound hW₀ (Nat.le_add_left n (k+1)) hAspect g d E ξ t q e c hq hq₁ he₁ hc hcβ hξ
  change (∫⁻ S in Sector E,s S ∂μ)≤ENNReal.ofReal (C*Real.exp Z*K^(p*b.card)*
    (U*Real.exp (-β*w))^E.card) at hBound
  have hvE : vE⊆g := by
    intro i hi
    by_contra hg
    exact (Finset.mem_sdiff.mp hi).2
      (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [a,hg])))
  have hTr := Finset.sum_le_sum_of_subset_of_nonneg hvE (fun i _ _ ↦ abs_nonneg ((η i).trace.re))
  have hEn := Finset.sum_le_sum_of_subset_of_nonneg hvE (fun i _ _ ↦ sq_nonneg ‖η i‖)
  have hZ : Z≤L+L₀*b.card := by
    have h₁ := mul_le_mul_of_nonneg_left hTr hA
    have h₂ := mul_le_mul_of_nonneg_left hEn (show 0≤2*B by positivity)
    unfold Z L L₀
    linarith only [h₁,h₂]
  refine (hInt.trans (mul_le_mul' le_rfl hBound)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  let tail := (U*Real.exp (-β*w))^E.card
  change v^(p*b.card)*(C*Real.exp Z*K^(p*b.card)*tail) ≤
    (C*Real.exp L)*((Real.exp L₀*(v*K)^p)^b.card*tail)
  calc
    _ ≤ v^(p*b.card)*(C*Real.exp (L+L₀*b.card)*K^(p*b.card)*tail) := by gcongr
    _ = _ := by
      rw [Real.exp_add,mul_comm L₀ (b.card:ℝ),Real.exp_nat_mul]
      simp only [mul_pow,← pow_mul]
      ring

end NHBandPoisson
