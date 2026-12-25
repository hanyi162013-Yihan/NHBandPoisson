module

public import NHBandPoisson.CrossoverSpatialPhysicalStrictPinWeight

/-! The full and defective absolute masses use the same radial-angular
measure and the exact microscopic Schur normalization. -/

@[expose] public noncomputable section

open Function MeasureTheory Matrix Set
open scoped ENNReal BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "P[" k "]" => FlagLowerEntry (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "U[" k "]" => ComplexUnitary F[k]
local notation "H[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "N[" k "," l "]" => Matrix (J[l] × F[k]) (Fin ((k+1)*l)) ℂ
local notation "C[" k "," l "]" => (J[l] → H[k]) × (J[l] → U[k])

set_option maxHeartbeats 6600000 in
theorem continuous_crossoverSpatialPhysicalStrictPinWeight_fixed {k l : ℕ} (W : ℕ)
    (x : X[k,l]) (U : N[k,l]) (z : F[k] → ℂ) (a : J[l] → ℂ) (ε : ℝ) :
    Continuous (fun p : (P[k] → ℂ) × ((J[l] → M[k]) × (J[l] → U[k])) ↦
      crossoverSpatialPhysicalStrictPinWeight W x U z a ε p.1 p.2.1 p.2.2) := by
  let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
  let Δ := (ginibreTangentFourierDeterminant l 0 : ℂ)^Fintype.card (F[k] × F[k])
  let A (t : P[k] → ℂ) := schurFlagUpperOfSpectral z t
  let B (t : P[k] → ℂ) (i : J[l]) := A t-((ε:ℂ)*a i) • (1:M[k])
  let z' (i : J[l]) (j : F[k]) := z j-(ε:ℂ)*a i
  have hA : Continuous A := continuous_schurFlagUpperOfSpectral.comp (continuous_const.prodMk continuous_id)
  have hB : Continuous B := continuous_pi fun i ↦ hA.sub continuous_const
  let D := (P[k] → ℂ) × ((J[l] → M[k]) × (J[l] → U[k]))
  let read (p : D) : (J[l] → M[k]) × ((J[l] → M[k]) × (J[l] → U[k])) := (B p.1,p.2)
  have hRead : Continuous read := (hB.comp continuous_fst).prodMk continuous_snd
  let d (p : (J[l] → M[k]) × ((J[l] → M[k]) × (J[l] → U[k]))) :=
    ginibreRingSpatialSpecialRadialFactor z p.1 a ε V U p.2.1 p.2.2
  have hd : Continuous d := continuous_ginibreRingSpatialSpecialRadialFactor z a ε V U
  let C (T : J[l] → M[k]) := ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V T
  have hC : Continuous C := continuous_ginibreSpatialMeanCost_fixedFrame V
  let g (p : D) := (Real.exp (-(W:ℝ)*(C ∘ B) p.1):ℂ)
  have hg : Continuous g := Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (((hC.comp hB).comp continuous_fst).const_mul _))
  let o (p : D) := ∏ i, ginibreRingOrdinaryRedistributedFactor (z' i) p.2.1 p.2.2 i ^ (W-(k+1))
  have ho : Continuous o := continuous_finsetProd _ fun i _ ↦
    ((continuous_ginibreRingOrdinaryRedistributedFactor (z' i) i).comp continuous_snd).pow _
  change Continuous (fun p : D ↦ o p*g p*((d ∘ read) p/Δ))
  exact (ho.mul hg).mul ((hd.comp hRead).div_const Δ)

theorem measurable_crossoverSpatialPhysicalStrictPinWeight_coordinates {k l : ℕ} (W : ℕ)
    (x : X[k,l]) (U : N[k,l]) (z : F[k] → ℂ) (a : J[l] → ℂ) (ε : ℝ) :
    Measurable (fun p : (P[k] → ℂ) × C[k,l] ↦ crossoverSpatialPhysicalStrictPinWeight W x U z a ε
      p.1 (crossoverSpatialRadialRead k l p.2.1) p.2.2) := by
  let read (p : (P[k] → ℂ) × C[k,l]) : (P[k] → ℂ) × ((J[l] → M[k]) × (J[l] → U[k])) :=
    (p.1,(crossoverSpatialRadialRead k l p.2.1,p.2.2))
  have hRead : Continuous read := continuous_fst.prodMk
    (((continuous_crossoverSpatialRadialRead k l).comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))
  exact ((continuous_crossoverSpatialPhysicalStrictPinWeight_fixed W x U z a ε).comp hRead).measurable

def crossoverSpatialPhysicalStrictPinMassOn (k l W : ℕ)
    (x : X[k,l]) (U : N[k,l]) (z : F[k] → ℂ) (a : J[l] → ℂ) (ε : ℝ) (S : Set C[k,l]) : ℝ≥0∞ :=
  (ENNReal.ofReal (((l+1:ℝ)*W)/Real.pi))^Fintype.card P[k] *
    ∫⁻ t, ∫⁻ p in S, ENNReal.ofReal ‖crossoverSpatialPhysicalStrictPinWeight W x U z a ε
      t (crossoverSpatialRadialRead k l p.1) p.2‖ ∂crossoverSpatialFullRadialAngularMeasure k l W

theorem crossoverSpatialPhysicalStrictPinMassOn_eq_microscopic (k l W : ℕ) (hW : 0 < W)
    (x : X[k,l]) (U : N[k,l]) (ξ : F[k] → ℂ) (a : J[l] → ℂ) (S : Set C[k,l]) :
    let ε := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let z (j : F[k]) := (ε:ℂ)*ξ j
    crossoverSpatialPhysicalStrictPinMassOn k l W x U z a ε S =
      (ENNReal.ofReal (Real.pi⁻¹))^Fintype.card P[k] *
        ∫⁻ u, ∫⁻ p in S, ENNReal.ofReal ‖crossoverSpatialPhysicalPinWeight W x U ξ
          (schurFlagUpperOfSpectral ξ u) a (crossoverSpatialRadialRead k l p.1) p.2‖
            ∂crossoverSpatialFullRadialAngularMeasure k l W := by
  intro ε z
  let μ := crossoverSpatialFullRadialAngularMeasure k l W
  let f (t : P[k] → ℂ) := ∫⁻ p in S, ENNReal.ofReal ‖crossoverSpatialPhysicalStrictPinWeight W x U z a ε
    t (crossoverSpatialRadialRead k l p.1) p.2‖ ∂μ
  have : SFinite μ := crossoverSpatialFullRadialAngularMeasure_sFinite k l W
  have hf : Measurable f :=
    (measurable_crossoverSpatialPhysicalStrictPinWeight_coordinates W x U z a ε).norm.ennreal_ofReal.lintegral_prod_right'
  have hN : 0 < (l+1:ℝ)*W := mul_pos (by positivity) (Nat.cast_pos.mpr hW)
  have h := lintegral_complexCoordinateScale_restrict_eq _ hN f hf univ MeasurableSet.univ
  simp only [preimage_univ, Measure.restrict_univ] at h
  unfold crossoverSpatialPhysicalStrictPinMassOn
  change (ENNReal.ofReal (((l+1:ℝ)*W)/Real.pi))^Fintype.card P[k] * (∫⁻ t, f t) = _
  rw [← h]
  congr 1
  apply lintegral_congr
  intro u
  apply lintegral_congr
  intro p
  change ENNReal.ofReal ‖crossoverSpatialPhysicalStrictPinWeight W x U z a ε ((ε:ℂ) • u)
    (crossoverSpatialRadialRead k l p.1) p.2‖ =
      ENNReal.ofReal ‖crossoverSpatialPhysicalPinWeight W x U ξ (schurFlagUpperOfSpectral ξ u)
        a (crossoverSpatialRadialRead k l p.1) p.2‖
  exact congrArg (fun v : ℂ ↦ ENNReal.ofReal ‖v‖)
    (crossoverSpatialPhysicalStrictPinWeight_eq_microscopic W x U ξ a u _ _)

def crossoverSpatialPhysicalJointMassOn (k l W : ℕ) (z : J[l] → F[k] → ℂ)
    (d : (J[l] → M[k]) → (J[l] → U[k]) → ℂ) (S : Set C[k,l]) : ℝ≥0∞ :=
  ∫⁻ v in S, ENNReal.ofReal
    (‖∏ i, ginibreRingOrdinaryRedistributedFactor (z i) (crossoverSpatialRadialRead k l v.1) v.2 i ^ (W-(k+1))‖ *
      ‖d (crossoverSpatialRadialRead k l v.1) v.2‖) ∂crossoverSpatialFullRadialAngularMeasure k l W

set_option maxHeartbeats 6100000 in
theorem crossoverSpatialPhysicalStrictPinMassOn_eq_jointMassOn (k l W : ℕ)
    (x : X[k,l]) (U : N[k,l]) (z : F[k] → ℂ) (a : J[l] → ℂ) (ε : ℝ) (S : Set C[k,l]) :
    let Q := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    let Δ := (ginibreTangentFourierDeterminant l 0 : ℂ)^Fintype.card (F[k] × F[k])
    let z' (i : J[l]) (j : F[k]) := z j-(ε:ℂ)*a i
    let B (t : P[k] → ℂ) (i : J[l]) := schurFlagUpperOfSpectral z t-((ε:ℂ)*a i) • (1:M[k])
    let d (t : P[k] → ℂ) R Y := ginibreRingSpatialSpecialRadialFactor z (B t) a ε Q U R Y/Δ
    let p (t : P[k] → ℂ) := ENNReal.ofReal (Real.exp (-((W:ℝ)*ginibreSpatialMeanCost
      ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q (B t))))
    crossoverSpatialPhysicalStrictPinMassOn k l W x U z a ε S =
      (ENNReal.ofReal (((l+1:ℝ)*W)/Real.pi))^Fintype.card P[k] *
        ∫⁻ t, p t*crossoverSpatialPhysicalJointMassOn k l W z' (d t) S := by
  intro Q Δ z' B d p
  unfold crossoverSpatialPhysicalStrictPinMassOn crossoverSpatialPhysicalJointMassOn
  congr 1
  apply lintegral_congr
  intro t
  let μ := (crossoverSpatialFullRadialAngularMeasure k l W).restrict S
  let f (v : C[k,l]) := ENNReal.ofReal
    ‖crossoverSpatialPhysicalStrictPinWeight W x U z a ε t (crossoverSpatialRadialRead k l v.1) v.2‖
  let g (v : C[k,l]) := ENNReal.ofReal
    (‖∏ i, ginibreRingOrdinaryRedistributedFactor (z' i) (crossoverSpatialRadialRead k l v.1) v.2 i ^ (W-(k+1))‖ *
      ‖d t (crossoverSpatialRadialRead k l v.1) v.2‖)
  have hEq (v : C[k,l]) : f v = p t*g v :=
    ofReal_norm_crossoverSpatialPhysicalStrictPinWeight W x U z a ε t _ _
  change (∫⁻ v, f v ∂μ) = p t*(∫⁻ v, g v ∂μ)
  rw [lintegral_congr (μ:=μ) hEq, lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top : p t ≠ ⊤)]

set_option maxHeartbeats 4000000 in
private theorem measurable_crossoverSpatialPhysicalJointMassOn_integrand (k l W : ℕ)
    (z : J[l] → F[k] → ℂ) (d : (J[l] → M[k]) → (J[l] → U[k]) → ℂ)
    (hd : Measurable (uncurry d)) :
    Measurable (fun v : C[k,l] ↦ ENNReal.ofReal
      (‖∏ i, ginibreRingOrdinaryRedistributedFactor (z i) (crossoverSpatialRadialRead k l v.1) v.2 i ^ (W-(k+1))‖ *
        ‖d (crossoverSpatialRadialRead k l v.1) v.2‖)) := by
  have hRead : Continuous (fun v : C[k,l] ↦ (crossoverSpatialRadialRead k l v.1,v.2)) :=
    ((continuous_crossoverSpatialRadialRead k l).comp continuous_fst).prodMk continuous_snd
  have hOrd (i : J[l]) : Continuous (fun v : C[k,l] ↦
      ginibreRingOrdinaryRedistributedFactor (z i) (crossoverSpatialRadialRead k l v.1) v.2 i) :=
    (continuous_ginibreRingOrdinaryRedistributedFactor (z i) i).comp hRead
  exact ((continuous_finsetProd _ fun i _ ↦ (hOrd i).pow _).norm.measurable.mul
    (hd.comp hRead.measurable).norm).ennreal_ofReal

theorem crossoverSpatialPhysicalJointMassOn_univ (k l W : ℕ)
    (z : J[l] → F[k] → ℂ) (d : (J[l] → M[k]) → (J[l] → U[k]) → ℂ) (hd : Measurable (uncurry d)) :
    crossoverSpatialPhysicalJointMassOn k l W z d univ = crossoverSpatialPhysicalJointFullMass k l W z d := by
  unfold crossoverSpatialPhysicalJointMassOn
  rw [Measure.restrict_univ, lintegral_crossoverSpatialFullRadialAngularMeasure _ _ _ _
    (measurable_crossoverSpatialPhysicalJointMassOn_integrand k l W z d hd)]
  rfl

theorem crossoverSpatialPhysicalJointMassOn_defect (k l W : ℕ)
    (z : J[l] → F[k] → ℂ) (d : (J[l] → M[k]) → (J[l] → U[k]) → ℂ)
    (hd : Measurable (uncurry d)) (r q : ℝ) :
    crossoverSpatialPhysicalJointMassOn k l W z d (crossoverSpatialRegularRadialAngularDomain k l r q)ᶜ =
      crossoverSpatialPhysicalJointDefectMass k l W z d r q := by
  classical
  let S := (crossoverSpatialRegularRadialAngularDomain k l r q)ᶜ
  let f (v : C[k,l]) := ENNReal.ofReal
    (‖∏ i, ginibreRingOrdinaryRedistributedFactor (z i) (crossoverSpatialRadialRead k l v.1) v.2 i ^ (W-(k+1))‖ *
      ‖d (crossoverSpatialRadialRead k l v.1) v.2‖)
  have hS : MeasurableSet S := (measurableSet_crossoverSpatialRegularRadialAngularDomain k l r q).compl
  have hf : Measurable f := measurable_crossoverSpatialPhysicalJointMassOn_integrand k l W z d hd
  change (∫⁻ v in S, f v ∂crossoverSpatialFullRadialAngularMeasure k l W) = _
  rw [← lintegral_indicator hS, lintegral_crossoverSpatialFullRadialAngularMeasure _ _ _ _ (hf.indicator hS)]
  have hInd (v : C[k,l]) : S.indicator f v =
      if (crossoverWishartRadiusDefectSites r (crossoverSpatialRadialRead k l v.1)).Nonempty ∨
        (crossoverCompactAngularDefectSet q (ginibreRingAngularIncrement v.2)).Nonempty then f v else 0 := by
    have hIff := mem_compl_crossoverSpatialRegularRadialAngularDomain_iff k l r q v
    by_cases hv : v ∈ S
    · rw [indicator_of_mem hv]
      simp [hIff.mp hv]
    · rw [indicator_of_notMem hv]
      simp [show ¬ _ from fun h ↦ hv (hIff.mpr h)]
  simp_rw [hInd]
  rfl

private theorem measurable_crossoverSpatialPhysicalStrictSpecialSlice {k l : ℕ}
    (z : F[k] → ℂ) (a : J[l] → ℂ) (ε : ℝ)
    (Q : Matrix (J[l] × F[k]) F[k] ℂ) (U : N[k,l]) (B : J[l] → M[k]) (Δ : ℂ) :
    Measurable (fun p : (J[l] → M[k]) × (J[l] → U[k]) ↦
      ginibreRingSpatialSpecialRadialFactor z B a ε Q U p.1 p.2/Δ) := by
  let read (p : (J[l] → M[k]) × (J[l] → U[k])) := (B,p)
  have hRead : Continuous read := continuous_const.prodMk continuous_id
  let F₀ (p : (J[l] → M[k]) × ((J[l] → M[k]) × (J[l] → U[k]))) :=
    ginibreRingSpatialSpecialRadialFactor z p.1 a ε Q U p.2.1 p.2.2
  have hF₀ : Continuous F₀ := continuous_ginibreRingSpatialSpecialRadialFactor z a ε Q U
  change Measurable (fun p ↦ (F₀ ∘ read) p/Δ)
  exact ((hF₀.comp hRead).div_const Δ).measurable

set_option maxHeartbeats 7000000 in
theorem crossoverSpatialPhysicalStrictPinMassOn_univ (k l W : ℕ)
    (x : X[k,l]) (U : N[k,l]) (z : F[k] → ℂ) (a : J[l] → ℂ) (ε : ℝ) :
    crossoverSpatialPhysicalStrictPinMassOn k l W x U z a ε univ =
      crossoverSpatialPhysicalFullStrictMass k l W x U z a ε := by
  let Q := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
  let Δ := (ginibreTangentFourierDeterminant l 0 : ℂ)^Fintype.card (F[k] × F[k])
  let z' (i : J[l]) (j : F[k]) := z j-(ε:ℂ)*a i
  let B (t : P[k] → ℂ) (i : J[l]) := schurFlagUpperOfSpectral z t-((ε:ℂ)*a i) • (1:M[k])
  let d (t : P[k] → ℂ) R Y := ginibreRingSpatialSpecialRadialFactor z (B t) a ε Q U R Y/Δ
  let g (t : P[k] → ℂ) := ENNReal.ofReal (Real.exp (-((W:ℝ)*ginibreSpatialMeanCost
    ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q (B t))))
  let J₀ := (ENNReal.ofReal (((l+1:ℝ)*W)/Real.pi))^Fintype.card P[k]
  have h (t : P[k] → ℂ) : crossoverSpatialPhysicalJointMassOn k l W z' (d t) univ =
      crossoverSpatialPhysicalJointFullMass k l W z' (d t) :=
    crossoverSpatialPhysicalJointMassOn_univ k l W z' (d t)
      (measurable_crossoverSpatialPhysicalStrictSpecialSlice z a ε Q U (B t) Δ)
  rw [crossoverSpatialPhysicalStrictPinMassOn_eq_jointMassOn]
  change J₀*(∫⁻ t, g t*crossoverSpatialPhysicalJointMassOn k l W z' (d t) univ) =
    J₀*(∫⁻ t, g t*crossoverSpatialPhysicalJointFullMass k l W z' (d t))
  simp_rw [h]

set_option maxHeartbeats 7000000 in
theorem crossoverSpatialPhysicalStrictPinMassOn_defect (k l W : ℕ)
    (x : X[k,l]) (U : N[k,l]) (z : F[k] → ℂ) (a : J[l] → ℂ) (ε r q : ℝ) :
    crossoverSpatialPhysicalStrictPinMassOn k l W x U z a ε (crossoverSpatialRegularRadialAngularDomain k l r q)ᶜ =
      crossoverSpatialPhysicalDefectStrictMass k l W x U z a ε r q 0 := by
  let Q := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
  let Δ := (ginibreTangentFourierDeterminant l 0 : ℂ)^Fintype.card (F[k] × F[k])
  let z' (i : J[l]) (j : F[k]) := z j-(ε:ℂ)*a i
  let B (t : P[k] → ℂ) (i : J[l]) := schurFlagUpperOfSpectral z t-((ε:ℂ)*a i) • (1:M[k])
  let d (t : P[k] → ℂ) R Y := ginibreRingSpatialSpecialRadialFactor z (B t) a ε Q U R Y/Δ
  let g (t : P[k] → ℂ) := ENNReal.ofReal (Real.exp (-((W:ℝ)*ginibreSpatialMeanCost
    ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q (B t))))
  let J₀ := (ENNReal.ofReal (((l+1:ℝ)*W)/Real.pi))^Fintype.card P[k]
  let S := (crossoverSpatialRegularRadialAngularDomain k l r q)ᶜ
  have h (t : P[k] → ℂ) : crossoverSpatialPhysicalJointMassOn k l W z' (d t) S =
      crossoverSpatialPhysicalJointDefectMass k l W z' (d t) r q :=
    crossoverSpatialPhysicalJointMassOn_defect k l W z' (d t)
      (measurable_crossoverSpatialPhysicalStrictSpecialSlice z a ε Q U (B t) Δ) r q
  have hAll : {t : P[k] → ℂ | 0 ≤ (W:ℝ)*ginibreRingPhysicalSchurCost x (schurFlagUpperOfSpectral z t)} = univ :=
    Set.eq_univ_of_forall fun t ↦ mul_nonneg (Nat.cast_nonneg _) (ginibreRingPhysicalSchurCost_nonneg _ _)
  rw [crossoverSpatialPhysicalStrictPinMassOn_eq_jointMassOn]
  change J₀*(∫⁻ t, g t*crossoverSpatialPhysicalJointMassOn k l W z' (d t) S) =
    J₀*(∫⁻ t in {t : P[k] → ℂ | 0 ≤ (W:ℝ)*ginibreRingPhysicalSchurCost x (schurFlagUpperOfSpectral z t)},
      g t*crossoverSpatialPhysicalJointDefectMass k l W z' (d t) r q)
  rw [hAll,Measure.restrict_univ]
  simp_rw [h]

end NHBandPoisson
