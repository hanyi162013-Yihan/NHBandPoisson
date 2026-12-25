module

public import NHBandPoisson.PoissonFullRangeWindowMean
public import NHBandPoisson.PoissonPartitionWindowMass

/-! Proposition C.1 in uniform epsilon form. The ring and every leaf
of the chosen partition lie in the same range of lengths. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

/-- The one-point convergence assertion of Proposition C.1, with
n ≤ W^(5/3) written using integer powers. -/
def PoissonColumnOnePoint (d : ℕ→ℕ→ℂ→ℝ≥0∞) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ ε>0,∃ M : ℕ,∀ W n : ℕ,
    1≤W → M*W≤n → n^3≤W^5 → ∀ z∈bulk δ,|(d W n z).toReal-Real.pi⁻¹|<ε

theorem poissonNear_length_cube_le {W L : ℕ} (hW : 1≤W) (hNear : poissonAspectRoot W L^3≤(W:ℝ)) :
    L^3≤W^5 := by
  let b := poissonAspectRoot W L
  have hw : (0:ℝ)<W := by exact_mod_cast (show 0<W from hW)
  have h₀ : 0≤b := by unfold b poissonAspectRoot; positivity
  have hl : (W:ℝ)*b^2=(L:ℝ) := by
    unfold b
    rw [poissonAspectRoot_sq hW,mul_div_cancel₀ _ hw.ne']
  have h : (L:ℝ)^3≤(W:ℝ)^5 := by
    calc
      _ = (W:ℝ)^3*(b^3)^2 := by rw [← hl]; ring
      _ ≤ (W:ℝ)^3*(W:ℝ)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hNear 2) (by positivity)
      _ = _ := by ring
  exact_mod_cast h

theorem poissonNear_minimumLength_mul {W L M : ℕ} (h : (M:ℝ)≤poissonAspectRoot W L) :
    M*W≤poissonNearBlocks W L := by
  apply Nat.le_floor
  rw [Nat.cast_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem poissonNearOnePoint_of_column (h : PoissonColumnOnePoint finiteRingDensity) :
    PoissonNearOnePoint := by
  intro δ hδ hδ' W L hW hL _ hb hNear
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨M,hM⟩ := h δ hδ hδ' ε hε
  filter_upwards [hb.eventually_ge_atTop (M:ℝ),hb.eventually_ge_atTop 2] with n hn hn' z hz
  rw [dist_comm,Real.dist_eq]
  have hLe := (poissonNearBlocks_bounds (hW n) hn' (hNear n)).2.1
  exact hM _ _ (hW n) ((poissonNear_minimumLength_mul hn).trans hLe)
    (poissonNear_length_cube_le (hW n) (hNear n)) _ hz

theorem poissonNear_leafOnePoint_of_column (h : PoissonColumnOnePoint finiteOpenDensity)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) {W L : ℕ→ℕ} (hW : ∀ n,1≤W n)
    (hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop)
    (hNear : ∀ n,poissonAspectRoot (W n) (L n)^3≤(W n:ℝ))
    (P : ∀ n,OpenPathPartition (L n))
    (hP : ∀ᶠ n in atTop,IsPoissonNearPartition (W n) (L n) (P n))
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,∀ i : (P n).Leaf,∀ w∈bulk δ,
      |(finiteOpenDensity (W n) ((P n).leafLength i) w).toReal-Real.pi⁻¹|<ε := by
  obtain ⟨M,hM⟩ := h δ hδ hδ' ε hε
  filter_upwards [hb.eventually_ge_atTop (M:ℝ),hP] with n hn hp i
  have hl : (P n).leafLength i≤L n := le_trans (Nat.le_add_left _ _) ((P n).leafStart_add_leafLength_le i)
  exact hM _ _ (hW n) ((poissonNear_minimumLength_mul hn).trans
    ((P n).leafLength_ge_of_minimumLength hp.2.1 i))
    ((Nat.pow_le_pow_left hl 3).trans (poissonNear_length_cube_le (hW n) (hNear n)))

set_option maxHeartbeats 1300000 in
theorem poissonLeafMean_sub_volume_le {W L : ℕ} (hW : 1≤W) (hL : 1≤L)
    (P : OpenPathPartition L) (hP : P.minimumLength 1)
    {t ν : ℝ} (ht : 0<t) (he : t^2=((W*L:ℕ):ℝ)*ν)
    (z : ℂ) {R ε : ℝ} (hε : 0<ε) {B : Set ℂ} (hB : MeasurableSet B)
    (hSub : B⊆closedBall (0:ℂ) R)
    (hClose : ∀ j : P.Leaf,∀ u∈closedBall (0:ℂ) R,
      |(finiteOpenDensity W (P.leafLength j) (z+u/(t:ℂ))).toReal/ν-1|≤
        ε/(volume.real (closedBall (0:ℂ) R)+1)) :
    |(∫ A : BandMatrix W L,∑ j,B.indicator (1:ℂ→ℝ) (P.unfoldedRingLeafEigenvalues t z A j)
        ∂matrixLaw W L)-volume.real B|≤ε := by
  let U : Unit→Set ℂ := fun _ ↦ B
  have hEq (A : BandMatrix W L) :
      (∑ j,B.indicator (1:ℂ→ℝ) (P.unfoldedRingLeafEigenvalues t z A j))=
        (P.unfoldedRingLeafWindowCountVector t z U A ():ℝ) :=
    (P.unfoldedRingLeafWindowCountVector_cast_eq_sum t z U A ()).symm
  simp_rw [hEq]
  rw [P.integral_unfoldedRingLeafWindowCountVector_eq_sum W t z (fun _ ↦ hB) ()]
  let N : ℝ := ((W*L:ℕ):ℝ)
  let a (j : P.Leaf) := ((W*P.leafLength j:ℕ):ℝ)/N
  have hN : 0<N := by unfold N; exact_mod_cast Nat.mul_pos hW hL
  have hSum : ∑ j,a j=1 := by
    unfold a
    rw [← Finset.sum_div,← Nat.cast_sum,← Finset.mul_sum,P.sum_leafLength,div_self hN.ne']
  let d (j : P.Leaf) (u : ℂ) := (finiteOpenDensity W (P.leafLength j) (z+u/(t:ℂ))).toReal/ν
  have hExp (j : P.Leaf) :
      (∫ A : BandMatrix W (P.leafLength j),(scaledBandWindowCount t z B A:ℝ)
        ∂openMatrixLaw W (P.leafLength j))=a j*(∫ u in B,d j u) := by
    have hl : 0<P.leafLength j := P.leafLength_ge_of_minimumLength hP j
    rw [integral_scaledOpenWindowCount_eq_density hW hl ht z hB,he]
    unfold d a
    rw [integral_div,div_mul_eq_div_div]
    unfold N
    ring
  change |(∑ j : P.Leaf,∫ A : BandMatrix W (P.leafLength j),(scaledBandWindowCount t z B A:ℝ)
    ∂openMatrixLaw W (P.leafLength j))-volume.real B|≤ε
  simp_rw [hExp]
  have hArea : volume.real B=∑ j,a j*volume.real B := by rw [← Finset.sum_mul,hSum,one_mul]
  rw [hArea,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g:=fun j ↦ a j*ε) ?_).trans_eq (by rw [← Finset.sum_mul,hSum,one_mul]))
  intro j _
  have ha : 0≤a j := by unfold a; positivity
  have hl : 0<P.leafLength j := P.leafLength_ge_of_minimumLength hP j
  have hd : Continuous (d j) := ((continuous_finiteOpenDensity_toReal hW hl).comp
    (continuous_const.add (continuous_id.div_const _))).div_const _
  rw [← mul_sub,abs_mul,abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left (abs_integral_density_sub_area_lt hd hε hB hSub (hClose j)).le ha

set_option maxHeartbeats 1100000 in
theorem poissonNear_leafWindowMean (hOpen : PoissonColumnOnePoint finiteOpenDensity)
    {δ a : ℝ} (hδ : 0<δ) (hδ' : δ<1) (ha : 0<a)
    {W L : ℕ→ℕ} (hW : ∀ n,1≤W n) (hL : ∀ n,1≤L n)
    (hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop)
    (hNear : ∀ n,poissonAspectRoot (W n) (L n)^3≤(W n:ℝ))
    (P : ∀ n,OpenPathPartition (L n))
    (hP : ∀ᶠ n in atTop,IsPoissonNearPartition (W n) (L n) (P n))
    {z : ℕ→ℂ} (hz : ∀ n,z n∈bulk δ)
    {ν t : ℕ→ℝ} (hν : ∀ n,a≤ν n) (hLim : Tendsto ν atTop (𝓝 Real.pi⁻¹))
    (ht : ∀ n,0<t n) (hTop : Tendsto t atTop atTop)
    (he : ∀ n,t n^2=((W n*L n:ℕ):ℝ)*ν n) {R ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,∀ B : Set ℂ,MeasurableSet B→B⊆closedBall (0:ℂ) R →
    |(∫ A : BandMatrix (W n) (L n),
        ∑ j,B.indicator (1:ℂ→ℝ) ((P n).unfoldedRingLeafEigenvalues (t n) (z n) A j)
        ∂matrixLaw (W n) (L n))-volume.real B|≤ε := by
  let η := ε/(volume.real (closedBall (0:ℂ) R)+1)
  have hη : 0<η := by unfold η; positivity
  have hη' : 0<η*a/2 := by positivity
  filter_upwards [poissonNear_leafOnePoint_of_column hOpen (δ:=δ/2) (by positivity)
    (by linarith) hW hb hNear P hP hη',Metric.tendsto_nhds.mp hLim _ hη',
    hTop.eventually_ge_atTop (8*R/δ),hP] with n hn hν' hs hp B hB hSub
  apply poissonLeafMean_sub_volume_le (hW n) (hL n) (P n)
    ((P n).minimumLength_mono ((hW n).trans hp.1) hp.2.1) (ht n) (he n) (z n) hε hB hSub
  intro j u hu
  have hGeo : (‖(0:ℂ)‖+R)/t n≤δ/8 := by
    simp only [norm_zero,zero_add]
    apply (div_le_iff₀ (ht n)).mpr
    linarith [(div_le_iff₀ hδ).mp hs]
  have hw : z n+u/(t n:ℂ)∈bulk (δ/2) := by
    apply unfolded_closedBall_subset_bulk hδ hδ'.le (ht n) (hz n) hGeo
    rw [mem_closedBall,dist_zero_right] at hu
    simpa only [zero_div,add_zero,mem_closedBall,dist_eq_norm,add_sub_cancel_left,
      norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (ht n)] using
      div_le_div_of_nonneg_right hu (ht n).le
  let d := (finiteOpenDensity (W n) ((P n).leafLength j) (z n+u/(t n:ℂ))).toReal
  have hd : dist d Real.pi⁻¹<η*a/2 := by rw [Real.dist_eq]; exact hn j _ hw
  have hν₀ := ha.trans_le (hν n)
  rw [div_sub_one hν₀.ne',abs_div,abs_of_pos hν₀,div_le_iff₀ hν₀,← Real.dist_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hν n) hη.le)
  change dist d (ν n)≤η*a
  linarith [dist_triangle_right d (ν n) Real.pi⁻¹]

end NHBandPoisson
