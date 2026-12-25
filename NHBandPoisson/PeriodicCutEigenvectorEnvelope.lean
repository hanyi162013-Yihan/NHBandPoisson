module

public import NHBandPoisson.PeriodicSiteCutDistance
public import NHBandPoisson.PathPartitionEigenvectorMass
public import NHBandPoisson.CorollaryThreeSeven
public import NHBandPoisson.PoissonCollarScale

/-! Exponential eigenvector envelopes combined with small collar mass
give polynomially small entries at the cut sites. -/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {W L : ℕ} [NeZero L]

noncomputable def cyclicEdgeCollar (E : Finset (Fin L)) (r : ℕ) : Finset (Fin L) :=
  E.biUnion (fun b ↦ cyclicBlockBall b r)

theorem mem_cyclicEdgeCollar {E : Finset (Fin L)} {r : ℕ} {b : Fin L} :
    b∈cyclicEdgeCollar E r ↔ ∃ a∈E,cyclicBlockDistance a b≤r := by
  simp only [cyclicEdgeCollar,Finset.mem_biUnion,mem_cyclicBlockBall]

theorem card_cyclicEdgeCollar_le (E : Finset (Fin L)) (r : ℕ) :
    (cyclicEdgeCollar E r).card≤E.card*(2*r+1) := by
  unfold cyclicEdgeCollar
  calc
    _≤∑ a∈E,(cyclicBlockBall a r).card := Finset.card_biUnion_le
    _≤∑ _a∈E,(2*r+1) := Finset.sum_le_sum fun a _ ↦ card_cyclicBlockBall_le a r
    _=_ := by simp [Finset.sum_const]

theorem cyclicLabelCollar_subset_cyclicEdgeCollar {I : Type*} {f : Fin L → I}
    {E : Finset (Fin L)} (hE : cyclicLabelBoundary f⊆E) (r : ℕ) :
    cyclicLabelCollar f r⊆cyclicEdgeCollar E r := by
  intro b hb
  obtain ⟨a,ha,hd⟩ := mem_cyclicLabelCollar.mp hb
  exact mem_cyclicEdgeCollar.mpr ⟨a,hE ha,hd⟩

theorem cyclicBlockBall_subset_cyclicEdgeCollar_of_mem
    {E : Finset (Fin L)} {x : Fin L} {r : ℕ} (hx : x∈cyclicEdgeCollar E r) :
    cyclicBlockBall x r⊆cyclicEdgeCollar E (2*r) := by
  obtain ⟨a,ha,hax⟩ := mem_cyclicEdgeCollar.mp hx
  intro b hb
  have hxb := mem_cyclicBlockBall.mp hb
  exact mem_cyclicEdgeCollar.mpr ⟨a,ha,(cyclicBlockDistance_triangle a x b).trans (by omega)⟩

theorem outside_cyclicEdgeCollar_siteDistance_ge [NeZero (L*W)] {E : Finset (Fin L)}
    {x y : Site W L} {r s : ℕ} (hr : s≤r)
    (hx : x.1∉cyclicEdgeCollar E r) (hy : y.1∈cyclicEdgeCollar E s) :
    W*(r-s)≤cyclicSiteDistance x y := by
  apply outside_cyclicBlockBall_siteDistance_ge
  intro h
  obtain ⟨a,ha,hay⟩ := mem_cyclicEdgeCollar.mp hy
  have hxy := mem_cyclicBlockBall.mp h
  rw [cyclicBlockDistance_comm] at hxy
  exact hx (mem_cyclicEdgeCollar.mpr ⟨a,ha,(cyclicBlockDistance_triangle a y.1 x.1).trans (by omega)⟩)

omit [NeZero L] in
theorem cyclicSiteEnvelope_le_of_dist [NeZero (L*W)] {x y : Site W L} {K : ℕ}
    (hW : 0<W) {B c : ℝ} (hB : 0≤B) (hc : 0≤c) (hDist : W*K≤cyclicSiteDistance x y) :
    B*Real.exp (-c*(cyclicSiteDistance x y:ℝ)/(W:ℝ)^2)≤
      B*Real.exp (-c*(K:ℝ)/(W:ℝ)) := by
  have hW' : (0:ℝ)<W := by exact_mod_cast hW
  have hDist' : (W:ℝ)*K≤cyclicSiteDistance x y := by exact_mod_cast hDist
  apply mul_le_mul_of_nonneg_left _ hB
  apply Real.exp_le_exp.mpr
  rw [div_le_div_iff₀ (sq_pos_of_pos hW') hW']
  nlinarith [mul_nonneg hc (sub_nonneg.mpr hDist')]

theorem blockBallMass_ge_of_uniform_tail {x : Fin L} {r : ℕ} {v : BandVector W L}
    (hv : totalMass v=1) {T : ℝ}
    (hTail : ∀ y : Site W L,y.1∉cyclicBlockBall x r → ‖v y‖≤T) :
    1-(W*L:ℕ)*T^2≤∑ b∈cyclicBlockBall x r,blockMass v b := by
  classical
  let S := cyclicBlockBall x r
  let F := Finset.univ \ S
  have hF : ∀ b∈F, blockMass v b≤W*T^2 := by
    intro b hb
    unfold blockMass
    calc
      _≤∑ _a : Fin W,T^2 := Finset.sum_le_sum fun a _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (hTail (b,a) (Finset.mem_sdiff.mp hb).2) 2
      _=_ := by simp [nsmul_eq_mul]
  have hOut : (∑ b∈F,blockMass v b)≤(W*L:ℕ)*T^2 := by
    calc
      _≤∑ _b∈F,(W:ℝ)*T^2 := Finset.sum_le_sum hF
      _=(F.card:ℝ)*((W:ℝ)*T^2) := by simp [nsmul_eq_mul]
      _≤(L:ℝ)*((W:ℝ)*T^2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (Finset.card_le_univ F).trans_eq (Fintype.card_fin L)
      _=_ := by push_cast; ring
  have hSum : (∑ b∈F,blockMass v b)+(∑ b∈S,blockMass v b)=1 := by
    rw [Finset.sum_sdiff (Finset.subset_univ S)]
    exact hv
  linarith

theorem small_entries_on_cuts_of_envelope [NeZero (L*W)]
    {x : Site W L} (E : Finset (Fin L)) {r s : ℕ} (hrs : s≤r) {v : BandVector W L}
    (hW : 0<W) (hv : totalMass v=1) {B c : ℝ} (hB : 0≤B) (hc : 0≤c)
    (hV : ∀ y : Site W L,‖v y‖≤B*Real.exp (-c*(cyclicSiteDistance x y:ℝ)/(W:ℝ)^2))
    (hSmall : (W*L:ℕ)*(B*Real.exp (-c*(r:ℝ)/(W:ℝ)))^2<3/4)
    (hMass : (∑ b∈cyclicEdgeCollar E (2*r),blockMass v b)≤1/4) :
    x.1∉cyclicEdgeCollar E r ∧
      ∀ y : Site W L,y.1∈cyclicEdgeCollar E s →
        ‖v y‖≤B*Real.exp (-c*((r-s:ℕ):ℝ)/(W:ℝ)) := by
  have hBall := blockBallMass_ge_of_uniform_tail (x:=x.1) (r:=r) hv (fun y hy ↦
      (hV y).trans (cyclicSiteEnvelope_le_of_dist hW hB hc (outside_cyclicBlockBall_siteDistance_ge hy)))
  have hx : x.1∉cyclicEdgeCollar E r := by
    intro hx
    have hLe : (∑ b∈cyclicBlockBall x.1 r,blockMass v b)≤
        ∑ b∈cyclicEdgeCollar E (2*r),blockMass v b :=
      Finset.sum_le_sum_of_subset_of_nonneg (cyclicBlockBall_subset_cyclicEdgeCollar_of_mem hx)
        (fun b _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith only [hBall,hSmall,hMass,hLe]
  exact ⟨hx,fun y hy ↦ (hV y).trans
    (cyclicSiteEnvelope_le_of_dist hW hB hc (outside_cyclicEdgeCollar_siteDistance_ge hrs hx hy))⟩

theorem envelope_at_poissonCollarBlocks_sub_one_le {a c D K : ℝ} (ha : c*a=D+K)
    (hc : 0≤c) {W N : ℕ} (hW : 0<W) (hN : 0<N) :
    Real.exp c*(N:ℝ)^D*
      Real.exp (-c*((poissonCollarBlocks a W N-1:ℕ):ℝ)/(W:ℝ))≤
      Real.exp c*(N:ℝ)^(-K) := by
  have hW' : (0:ℝ)<W := by exact_mod_cast hW
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have hh := poissonCollarBlocks_log_le a W N
  have hExp : -c*((poissonCollarBlocks a W N-1:ℕ):ℝ)/(W:ℝ)≤-(D+K)*Real.log (N:ℝ) := by
    apply (div_le_iff₀ hW').mpr
    rw [← ha]
    nlinarith [mul_nonneg hc (sub_nonneg.mpr hh)]
  calc
    _≤Real.exp c*(N:ℝ)^D*Real.exp (-(D+K)*Real.log (N:ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by positivity)
    _=Real.exp c*(N:ℝ)^(-K) := by
      rw [show -(D+K)*Real.log (N:ℝ)=Real.log (N:ℝ)*(-(D+K)) by ring,
        ← Real.rpow_def_of_pos hN',mul_assoc,← Real.rpow_add hN']
      congr 2
      ring

end NHBandPoisson
