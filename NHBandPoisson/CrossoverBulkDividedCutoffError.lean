module

public import NHBandPoisson.CrossoverBulkContourDensityComparison
public import NHBandPoisson.CrossoverBulkCutoffSchedule
public import NHBandPoisson.CrossoverBulkPhysicalAngularCover

/-! The arbitrary-rank divided density along a moving bulk center
converges for every fixed traceless microscopic offset. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal NNReal Topology ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "J[" l "]" => Fin (l+1)
local notation "Y[" l "]" => J[l]→G


set_option maxHeartbeats 18000000 in
theorem exists_tendsto_crossoverBulkDivided_cutoffError
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (r L : ℕ→ℕ) (hr : Tendsto r atTop atTop) (hL : Tendsto L atTop atTop)
    (hSize : ∀ n,0<L n) (hRank : ∀ n,k+1<r n+1)
    (hRatio : Tendsto (fun n ↦ (L n+2:ℝ)/((r n+1:ℕ):ℝ)) atTop (𝓝 τ))
    {V : ℝ} (hV : 0≤V) :
    let l n := 1+L n
    let W n := r n+1
    let p n := W n-(k+1)
    let q n := ‖a n‖^2
    ∃ RMax : ℝ,0<RMax ∧
      ∀ rGram R b : ℝ,0<rGram → 0<R → R≤RMax → 0<b →
      (∀ᶠ n in atTop,MeasurableSet (crossoverBulkPhysicalAngularChart k (l n) (q n) R b)) →
      ∀ (m : ℕ→ℕ) (e : ∀ n,(F⊕Fin (m n))≃Site (k+1+p n) (l n+1))
        (i₀ : ∀ n,SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport (e n)))
        (d : ℕ→F→ℂ) (hd : ∀ᶠ n in atTop, ‖d n‖≤V ∧ (Matrix.diagonal (d n)).trace=0),
      let z n (i : F) := crossoverMicroscopicTestPoint (l n+1) (W n:ℝ) (a n) (d n i)
      let χ n := crossoverBulkAngularHeightCutoff (crossoverBulkPhysicalAngularChart k (l n) (q n) R b)
      Tendsto (fun n ↦
        (((schurFlagFiniteDividedDensity (e n) (i₀ n) (z n)).toReal:ℂ)-
          ginibreSchurHaarTranslatedDividedValue (e n) (i₀ n) (z n) rGram (χ n))/
        (ginibreMicroscopicDividedScale (k+1) (W n*(l n+1)):ℂ)) atTop (𝓝 0) := by
  intro l W p q
  let C := τ+1
  let B₀ := Real.sqrt (2/τ)
  let Hρ := V*Real.sqrt C
  have hC : 0<C := by unfold C; positivity
  have hB₀ : 0≤B₀ := Real.sqrt_nonneg _
  have hHρ : 0≤Hρ := mul_nonneg hV (Real.sqrt_nonneg _)
  obtain ⟨qCut,ρMax,hqCut,hρMax,HCut⟩ :=
    exists_crossoverBulkIntegratedCutoff_le k hδ hδ₁ hC hV hB₀ hHρ
  obtain ⟨RMax,hRMax,HSmall⟩ := exists_crossoverBulkPhysicalAngularChart_subset_regular (k:=k) hqCut
  refine ⟨RMax,hRMax,?_⟩
  intro rGram R b hrGram hR hRMax' hb hAMeas
  obtain ⟨qCover,hqCover,HCover⟩ := exists_crossoverBulkPhysicalAngularChart_of_small_steps
    k hR hb (sub_nonneg.mpr hδ₁) (sub_lt_self 1 hδ)
  let qOut := min qCover qCut
  have hqOut : 0<qOut := lt_min hqCover hqCut
  obtain ⟨bL,rL,hbL,hrL,A₀,B₁,P,Q,R₀,β,c,σ,hA₀,hB₁,hP,hQ,hR₀,hβ,hc,hσ,HCut⟩ := HCut rGram hrGram
  intro m e i₀ d hd z χ
  let W₀ n := (k+1+p n:ℕ)
  have hWp n : W₀ n=W n := Nat.add_sub_of_le (hRank n).le
  have hW n : 0<W n := Nat.succ_pos _
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_add_left _ _) hL
  have hLn n : 3≤l n+1 := by have := hSize n; unfold l; omega
  have hWideNat : Tendsto W atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ (r n)) hr
  have hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hWideNat
  have hp : Tendsto p atTop atTop := tendsto_atTop.2 fun d ↦ by
    filter_upwards [hWideNat.eventually_ge_atTop (k+1+d)] with n hn
    have := hWp n
    unfold W₀ at this
    omega
  have hRat : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ) := by
    refine hRatio.congr fun n ↦ ?_
    congr 1
    simp only [l,Nat.cast_add,Nat.cast_one]
    ring
  have hq n : q n∈Icc (0:ℝ) (1-δ) := ⟨sq_nonneg _,by unfold q; linarith only [hBulk n]⟩
  have hQlim : Tendsto q atTop (𝓝 (‖a₀‖^2)) := ha.norm.pow 2
  obtain ⟨M₀,hM₀,hMass₀⟩ := exists_tendsto_ginibreFrameTrueTangentMeasure_univ k (fun _ ↦ 0)
    (q₀:=0) le_rfl hδ hδ₁ (fun _ ↦ le_rfl) (fun _ ↦ sub_nonneg.mpr hδ₁)
    tendsto_const_nhds l W hl hW hWide hτ hRat
  obtain ⟨M₁,hM₁,hMass₁⟩ := exists_tendsto_ginibreFrameTrueTangentMeasure_univ k q
    (sq_nonneg ‖a₀‖) hδ hδ₁ (fun n ↦ (hq n).1) (fun n ↦ (hq n).2)
    hQlim l W hl hW hWide hτ hRat
  have hWide' : Tendsto (fun n ↦ (l n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hl
  let AR n := crossoverBulkPhysicalAngularChart k (l n) (q n) R b
  let ε n := (Real.sqrt ((l n+1:ℝ)*W n))⁻¹
  let ρ n := V*ε n
  let E n := ‖a n‖+ρ n
  let S n : ℂ := (ginibreMicroscopicDividedScale (k+1) (W n*(l n+1)):ℂ)
  let f n := ((schurFlagFiniteDividedDensity (e n) (i₀ n) (z n)).toReal:ℂ)/S n
  let g n := ginibreSchurHaarTranslatedDividedValue (e n) (i₀ n) (z n) rGram (χ n)/S n
  let j := Fintype.card (GinibreHermitianComponent (k+1))
  let t := Fintype.card ((F×F)⊕(F×F))
  let h := Fintype.card (FlagLowerEntry (k+1))
  have hLbound : ∀ᶠ n : ℕ in atTop,((l n+1:ℕ):ℝ)≤C*W n := by
    filter_upwards [hRat.eventually_le_const (show τ<C from lt_add_one _)] with n hn
    simpa only [Nat.cast_succ] using (div_le_iff₀ (Nat.cast_pos.mpr (hW n))).mp hn
  suffices Tendsto (fun n ↦ f n-g n) atTop (𝓝 0) by
    simpa only [f,g,sub_div] using this
  apply tendsto_crossoverBulkContourDefectError (fun n ↦ (W n:ℝ)) (fun n ↦ l n+1)
    hWide (A:=2*A₀) hC.le hB₁.le hLbound (2*j+6*t+h) (6*t) (4*t) t
    hP hQ hR₀ hβ (show 0<c*qOut/8 by positivity) hσ
  have hSched := eventually_crossoverBulkCutoffSchedule k hδ hδ₁ hτ hV l W hW hWide hRat a hBulk ρMax hρMax
  filter_upwards [hp.eventually HCut,hSched,hAMeas,hl.eventually_ge_atTop bL,
    hWide'.eventually_ge_atTop (4*Real.pi/rL),
    hWideNat.eventually_ge_atTop (6*(Module.finrank ℝ (HermitianMatrixCoordinates (k+1))+(k+1)+1)),
    hMass₀.eventually_const_lt (ENNReal.ofReal_pos.mpr hM₀),hMass₀.eventually_lt_const ENNReal.ofReal_lt_top,
    hMass₁.eventually_const_lt (ENNReal.ofReal_pos.mpr hM₁),hMass₁.eventually_lt_const ENNReal.ofReal_lt_top,hd]
    with n hCut hSched hMeas hL₀ hL₁ hW₁ hM₀₀ hM₀T hM₁₀ hM₁T hd
  obtain ⟨hAsp,hε,hE,hE',hB,hScale,hρ,hρ',hρL,hVε,hz₀⟩ := hSched
  have hπ : Real.pi/(l n+1:ℝ)≤rL/4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hh := (div_le_iff₀ hrL).mp hL₁
    nlinarith only [hh,hrL,Nat.cast_nonneg (α:=ℝ) (l n)]
  obtain ⟨hdV,hTr⟩ := hd
  have hz₀' := hz₀ (d n) hdV
  have hE₁ : E n≤1 := (sq_le_sq₀ hE zero_le_one).mp (by linarith only [hE',hδ])
  let U := ginibreCyclicHeightIncrements ⁻¹' AR n
  have hU : MeasurableSet U := measurable_ginibreCyclicHeightIncrements hMeas
  have hUin (Y : Y[l n]) (hY : ∀ i,ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i)<qOut) : Y∈U :=
    HCover (l n) (q n) (hq n) _ (fun i ↦ (hY i).trans_le (min_le_left _ _))
  have hUout (Y : Y[l n]) (hY : Y∈U) (i : J[l n]) :
      ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i)<qCut :=
    lt_of_not_ge (fun hh ↦ HSmall (l n) (q n) R b hRMax' Y hY ⟨i,hh⟩)
  have hWn : k+1+p n=W n := hWp n
  have hCut' := hCut (hLn n) (Nat.le_succ_of_le hL₀) hπ (by simpa only [hWn] using hAsp)
    (a n) (hBulk n) (d n) hdV hTr (ε n) (E n) (ρ n) hε hE hE' le_rfl (by simpa only [hWn] using hB)
    (by simpa only [hWn] using hScale) hρ hρ' le_rfl hρL hVε hz₀' U qOut hqOut (min_le_right _ _) hU hUin hUout
    (hWn.symm ▸ hM₀₀.ne') (by simpa only [hWn] using hM₀T.ne)
  have hSize : k+1+m n=W₀ n*(l n+1) := by
    have hc := Fintype.card_congr (e n)
    simpa [Site,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,W₀,Nat.mul_comm] using hc
  have hForm := enorm_crossoverBulkDensity_sub_retained_eq_contour_error (e n) (i₀ n)
    hSize (hLn n) (a n) hδ hδ₁ (hq n).2 (by simpa only [hWn] using hW₁)
    hε.ne' (d n) (fun i ↦ (hz₀' i).trans hE₁) rGram (AR n) hMeas
    (hWn.symm ▸ hM₁₀.ne') (by simpa only [hWn] using hM₁T.ne) hCut'.1 hCut'.2.1
  have hEn := hForm.trans_le hCut'.2.2
  have hS (n : ℕ) : z n = fun i ↦ a n+(ε n:ℂ)*d n i := rfl
  let bound := 2*A₀*(W n:ℝ)^(2*j+6*t+h)*Real.exp (B₁*Real.sqrt (W n))*
    ((1+P*(W n:ℝ)^(6*t)*Real.exp (-β*W n))^(l n+1)*
      (1+Q*(W n:ℝ)^(4*t)*Real.exp (-(c*qOut/8)*W n))^(l n+1)*
      (1+R₀*(W n:ℝ)^t*Real.exp (-σ*W n))^(l n+1)-1)
  have hErrNorm : ‖f n-g n‖ₑ ≤ ENNReal.ofReal bound := by
    unfold f g
    rw [← sub_div,hS]
    simpa only [hWn,l,W₀,S,χ,ε,E,bound,Nat.cast_succ] using hEn
  rw [← ofReal_norm] at hErrNorm
  apply (ENNReal.ofReal_le_ofReal_iff ?_).mp hErrNorm
  have hWn₀ : 0≤(W n:ℝ) := Nat.cast_nonneg _
  apply mul_nonneg (by positivity)
  apply sub_nonneg.mpr
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
      (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))
    (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))

end NHBandPoisson
