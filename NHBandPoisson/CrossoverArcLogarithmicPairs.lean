module

public import NHBandPoisson.CrossoverArcDensityJensen
public import NHBandPoisson.CrossoverLogarithmicSpectrumCount

/-! The logarithmically weighted root-pair sum is controlled by the
same circle moment as the short-arc factorial count. The root in the
first coordinate can carry any finite nonnegative measurable weight. -/

@[expose] public noncomputable section

open MeasureTheory Metric Polynomial Set Real
open scoped ENNReal ComplexConjugate Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {W L : ℕ}
local notation "M" => BandMatrix W L

def crossoverArcLogarithmicPairWeight (R : ℝ) (v : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (2*logarithmicDiskWeight R v)

@[simp] theorem crossoverArcLogarithmicPairWeight_zero (R : ℝ) :
    crossoverArcLogarithmicPairWeight R 0=0 := by
  simp [crossoverArcLogarithmicPairWeight,logarithmicDiskWeight]

theorem crossoverArcLogarithmicPairWeight_rescale {m : ℝ} (hm : 0<m) (s : ℝ) (z : ℂ) :
    crossoverArcLogarithmicPairWeight s (z/(m:ℂ))=crossoverArcLogarithmicPairWeight (s*m) z := by
  have hNorm : ‖z/(m:ℂ)‖=‖z‖/m := by rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hm.le]
  have hVal : s*(‖z‖/m)⁻¹=s*m*‖z‖⁻¹ := by
    rw [inv_div,div_eq_mul_inv m,mul_assoc]
  simp only [crossoverArcLogarithmicPairWeight,logarithmicDiskWeight,hNorm,div_le_iff₀ hm,hVal]

def crossoverRingArcLogarithmicCompanion (A : Finset (Fin L)) (a : Fin L→ℂ)
    (ε : ℂ) (R : ℝ) (x : M × ℂ) : ℝ≥0∞ :=
  ∑' v : crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial A x.1 a ε),
    crossoverArcLogarithmicPairWeight R ((v:ℂ)-x.2)

theorem measurable_crossoverRingArcLogarithmicCompanion (A : Finset (Fin L))
    (a : Fin L→ℂ) (ε : ℂ) (R : ℝ) :
    Measurable (crossoverRingArcLogarithmicCompanion (W:=W) A a ε R) := by
  let F : ℂ × (M × ℂ) →L[ℂ] ℂ × M := (ContinuousLinearMap.fst ℂ ℂ (M × ℂ)).prod
    ((ContinuousLinearMap.fst ℂ M ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (M × ℂ)))
  have hAnalytic (x : ℂ × (M × ℂ)) : AnalyticAt ℂ
      (fun z : ℂ × (M × ℂ) ↦ (crossoverRingArcPencilPolynomial A z.2.1 a ε).eval z.1) x :=
    (analyticAt_eval_crossoverRingArcPencil_joint A a ε (F x)).comp (F.analyticAt x)
  let hBorel : BorelSpace (M × ℂ) := inferInstance
  exact @measurable_crossoverArcSimpleRootSum (M × ℂ) _ _ _ _ _ _ hBorel
    (fun x ↦ crossoverRingArcPencilPolynomial A x.1 a ε) hAnalytic _ ((measurable_const.mul ((measurable_logarithmicDiskWeight R).comp
      (measurable_fst.sub measurable_snd.snd))).ennreal_ofReal)

theorem crossoverRingArcLogarithmicCompanion_ne_top (A : Finset (Fin L))
    (a : Fin L→ℂ) (ε : ℂ) (R : ℝ) (x : M × ℂ) :
    crossoverRingArcLogarithmicCompanion A a ε R x≠⊤ := by
  let : Finite (crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial A x.1 a ε)) :=
    (finite_crossoverArcSimpleRoots _).to_subtype
  let : Fintype (crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial A x.1 a ε)) := Fintype.ofFinite _
  rw [crossoverRingArcLogarithmicCompanion,tsum_fintype]
  exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top

private theorem exp_crossoverRingArcLogarithmicCompanion_le_circleAverage
    (A : Finset (Fin L)) (a : Fin L→ℂ) (ε : ℂ) {R : ℝ} (hR : 0<R)
    (b : ℂ) (x : M × ℂ)
    (hx : x.2∈crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial A x.1 a ε)) :
    Real.exp (crossoverRingArcLogarithmicCompanion A a ε R x).toReal≤
      circleAverage (fun z ↦ ‖Complex.exp (-z*conj b)*
        (crossoverArcPinnedCompanionPolynomial (crossoverRingArcPencilPolynomial A x.1 a ε) x.2).eval z‖^2)
        0 R := by
  classical
  let p := crossoverRingArcPencilPolynomial A x.1 a ε
  let q := crossoverArcPinnedCompanionPolynomial p x.2
  have hq₀ : q.eval 0=1 := eval_zero_crossoverArcPinnedCompanionPolynomial p x.2 hx.2
  have hq : q≠0 := by intro h; simp [h] at hq₀
  let V := crossoverArcSimpleRoots p
  let : Finite V := (finite_crossoverArcSimpleRoots p).to_subtype
  let : Fintype V := Fintype.ofFinite V
  let g (v : V) : ℂ := (v:ℂ)-x.2
  have hg : Function.Injective g := fun _ _ h ↦ Subtype.ext (sub_left_injective h)
  let S : Finset V := Finset.univ.filter (fun v ↦ g v≠0 ∧ ‖g v‖≤R)
  let T := q.roots.toFinset.filter (fun w ↦ ‖w‖≤R)
  have hToReal : (crossoverRingArcLogarithmicCompanion A a ε R x).toReal=
      2*∑ v∈S,Real.log (R*‖g v‖⁻¹) := by
    change (∑' v : V,crossoverArcLogarithmicPairWeight R (g v)).toReal=_
    rw [tsum_fintype]
    simp only [crossoverArcLogarithmicPairWeight]
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun v _ ↦ mul_nonneg (by norm_num) (logarithmicDiskWeight_nonneg R (g v))),
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun v _ ↦
        mul_nonneg (by norm_num) (logarithmicDiskWeight_nonneg R (g v))),
      ← Finset.mul_sum,Finset.sum_filter]
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    by_cases h₀ : g v=0
    · simp [h₀,logarithmicDiskWeight]
    · simp [h₀,logarithmicDiskWeight]
  have hST : S.image g⊆T := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    have hV := (Finset.mem_filter.mp hv).2
    have hE := mul_eval_crossoverArcPinnedCompanionPolynomial p x.2 (g v) hx.1 hx.2
    have hZero : p.eval (x.2+g v)=0 := by
      change p.eval (x.2+((v:ℂ)-x.2))=0
      rw [add_comm x.2,sub_add_cancel]
      exact v.property.1
    have hRoot := (mul_eq_zero.mp ((mul_eq_zero.mp (hE.trans hZero)).resolve_left hV.1)).resolve_left hx.2
    exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Polynomial.mem_roots hq |>.mpr hRoot),hV.2⟩
  have hLog_nonneg (w : ℂ) (hw : w∈T) : 0≤Real.log (R*‖w‖⁻¹) := by
    simpa only [logarithmicDiskWeight,ite_eq_left (Finset.mem_filter.mp hw).2] using
      logarithmicDiskWeight_nonneg R w
  have hSum : (∑ v∈S,Real.log (R*‖g v‖⁻¹))≤
      ∑ w∈T,(q.rootMultiplicity w:ℝ)*Real.log (R*‖w‖⁻¹) := by
    rw [← Finset.sum_image (f:=fun w : ℂ ↦ Real.log (R*‖w‖⁻¹)) hg.injOn]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hST (fun w hw _ ↦ hLog_nonneg w hw)).trans ?_
    apply Finset.sum_le_sum
    intro w hw
    have hM : 1≤q.rootMultiplicity w := Nat.one_le_iff_ne_zero.mpr (by
      rw [← Polynomial.count_roots,Multiset.count_ne_zero]
      exact Multiset.mem_toFinset.mp (Finset.mem_filter.mp hw).1)
    exact le_mul_of_one_le_left (hLog_nonneg w hw) (by exact_mod_cast hM)
  rw [hToReal]
  refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hSum (by norm_num))).trans ?_
  simpa [T,q,crossoverTiltedPolynomial,hq₀,mul_comm,neg_mul,mul_neg] using
    crossover_exp_logarithmic_rootCount_le q (-conj b) (hq₀ ▸ one_ne_zero) hR

/-- The root measure tested against a density in the spectral coordinate. -/
def crossoverRingArcWeightedRootMeasure (A : Finset (Fin L)) (a : Fin L→ℂ)
    (ε : ℂ) (ψ : ℂ→ℝ≥0∞) : Measure (M × ℂ) :=
  (crossoverRingArcWindowRootMeasure A a ε univ).withDensity (ψ ∘ Prod.snd)

theorem lintegral_crossoverRingArcWeightedRootMeasure (A : Finset (Fin L)) (a : Fin L→ℂ)
    (ε : ℂ) (ψ : ℂ→ℝ≥0∞) (hψ : Measurable ψ) (G : M × ℂ→ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ x,G x ∂crossoverRingArcWeightedRootMeasure A a ε ψ)=
      ∫⁻ X,∑' z : crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial A X a ε),
        ψ (z:ℂ)*G (X,z) ∂matrixLaw W L := by
  rw [crossoverRingArcWeightedRootMeasure,lintegral_withDensity_eq_lintegral_mul _
    (hψ.comp measurable_snd) hG,lintegral_crossoverRingArcWindowRootMeasure _ _ _ MeasurableSet.univ _
    ((hψ.comp measurable_snd).mul hG)]
  simp

theorem lintegral_crossoverRingArcLogarithmicCompanion_le_circle
    (A : Finset (Fin L)) (a : Fin L→ℂ) (ε : ℂ) (b : ℂ→ℂ) (hb : Measurable b)
    (ψ : ℂ→ℝ≥0∞) (hψ : Measurable ψ) {R P C : ℝ} (hR : 0<R) (hP : 0<P) (hC : 0<C)
    (hMass : crossoverRingArcWeightedRootMeasure (W:=W) A a ε ψ univ=ENNReal.ofReal P)
    (hCircle : ∀ w∈sphere (0:ℂ) R,
      (∫⁻ X : M,∑' z : crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial A X a ε),
        crossoverRingArcGaugedCompanionMark A a ε w b ψ (X,z) ∂matrixLaw W L)≤ENNReal.ofReal C) :
    (∫⁻ X : M,∑' z : crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial A X a ε),
      ψ z*crossoverRingArcLogarithmicCompanion A a ε R (X,z) ∂matrixLaw W L)≤
      ENNReal.ofReal (P*Real.log (C/P)) := by
  let Ω := M × ℂ
  let ν := crossoverRingArcWeightedRootMeasure (W:=W) A a ε ψ
  let G := crossoverRingArcLogarithmicCompanion (W:=W) A a ε R
  have hG := measurable_crossoverRingArcLogarithmicCompanion (W:=W) A a ε R
  let F (x : Ω × ℂ) := ‖Complex.exp (-x.2*conj (b x.1.2))*
    (crossoverArcPinnedCompanionPolynomial (crossoverRingArcPencilPolynomial A x.1.1 a ε)
      x.1.2).eval x.2‖^2
  have hF : Measurable F := measurable_crossoverRingArcGaugedCompanion_sq A a ε b hb
  have hCont (x : Ω) : Continuous (fun w ↦ F (x,w)) := by
    have hE : Continuous (fun w : ℂ ↦ Complex.exp (-w*conj (b x.2))) :=
      Complex.continuous_exp.comp (continuous_id.neg.mul continuous_const)
    have hQ : Continuous (fun w : ℂ ↦ (crossoverArcPinnedCompanionPolynomial
        (crossoverRingArcPencilPolynomial A x.1 a ε) x.2).eval w) := Polynomial.continuous _
    exact (hE.mul hQ).norm.pow 2
  have hPt : ∀ᵐ x ∂ν,Real.exp (G x).toReal≤circleAverage (fun z ↦ F (x,z)) 0 R := by
    have hS := ae_crossoverRingArcWindowRootMeasure_simpleRoot (W:=W) A a ε univ
    filter_upwards [hS.filter_mono (Measure.ae_mono' (withDensity_absolutelyContinuous _ _))] with x hx
    exact exp_crossoverRingArcLogarithmicCompanion_le_circleAverage A a ε hR (b x.2) x hx
  have hCi (w : ℂ) (hw : w∈sphere (0:ℂ) R) :
      (∫⁻ x,ENNReal.ofReal (F (x,w)) ∂ν)≤ENNReal.ofReal C := by
    have hFw : Measurable (fun x : Ω ↦ ENNReal.ofReal (F (x,w))) :=
      (hF.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
    rw [lintegral_crossoverRingArcWeightedRootMeasure A a ε ψ hψ _ hFw]
    exact hCircle w hw
  have h := lintegral_le_log_circleMoment_finiteMeasure ν hP hMass hC hR (fun x ↦ (G x).toReal)
    hG.ennreal_toReal (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg) F hF hCont (fun _ _ ↦ sq_nonneg _) hPt hCi
  have hRound (x : Ω) : ENNReal.ofReal (G x).toReal=G x :=
    ENNReal.ofReal_toReal (crossoverRingArcLogarithmicCompanion_ne_top A a ε R x)
  simp only [hRound] at h
  rwa [lintegral_crossoverRingArcWeightedRootMeasure A a ε ψ hψ G hG] at h

end NHBandPoisson
