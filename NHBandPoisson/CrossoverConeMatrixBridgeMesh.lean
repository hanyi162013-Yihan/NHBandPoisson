module

public import NHBandPoisson.CrossoverConeBridgePrefixMarkov
public import NHBandPoisson.CrossoverConeBridgeInteriorSupport
public import NHBandPoisson.UnitPathInteriorEvalLaw

/-! The full pinned cone process has the analytic heat bridge finite-dimensional
laws. The ordered interior mesh laws characterize it as a continuous path measure. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.Elementwise ProbabilityTheory Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "Q[" k "]" => C(unitInterval,M[k])
local notation "V[" k "]" => Fin k → ℝ

private theorem crossoverPositiveConeLift_coe {k : ℕ} (P : P[k]) :
    crossoverPositiveConeLift P.val = P :=
  Subtype.ext (crossoverPositiveConeLift_val P.property)

set_option maxHeartbeats 2300000 in
theorem map_crossoverPinnedWeylConeBridgeLaw_observedPrefix_later_heatBridgeKernel
    {Z : Type*} [MeasurableSpace Z] {T : ℝ} (hT : 0<T) (k : ℕ) (u w : unitInterval)
    (hu₀ : 0<u) (huw : u<w) (hw₁ : w<1) (F : Q[k+1] → Z) (hF : Measurable F)
    (L : Z → P[k+1]) (hL : Measurable L)
    (hLast : ∀ p, L (F p) = crossoverPositiveConeLift (p 1)) :
    let e := crossoverConeAffinePrefix (k+1) u
    let ρ := (crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1])
    let R := T*((w:ℝ)-(u:ℝ))
    let U := T*(1-(w:ℝ))
    let I := crossoverConeDiagonalState (0:V[k+1])
    ρ.map (fun p ↦ (F (e p),crossoverPositiveConeLift (p w))) =
      ((ρ.map e).map F) ⊗ₘ (crossoverConeHeatBridgeKernel k R U I).comap L hL := by
  intro e ρ R U I
  let K := crossoverConeHeatBridgeKernel k R U I
  let B := K.comap L hL
  let a := crossoverPositiveConeLift (k := k+1)
  let E (p : Q[k+1]) := (F (e p),a (p w))
  have hK : IsMarkovKernel K :=
    isMarkovKernel_crossoverConeHeatBridgeKernel (mul_pos hT (sub_pos.mpr huw))
      (mul_pos hT (sub_pos.mpr hw₁)) k I
  have ha : Measurable a := measurable_crossoverPositiveConeLift (k+1)
  have he : Measurable e := (continuous_crossoverConeAffinePrefix (k+1) u).measurable
  have hE : Measurable E := (hF.comp he).prodMk (ha.comp (continuous_eval_const w).measurable)
  have hρe : IsProbabilityMeasure (ρ.map e) :=
    (Measure.isProbabilityMeasure_map_iff he.aemeasurable).mpr inferInstance
  have hρF : IsProbabilityMeasure ((ρ.map e).map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr hρe
  change ρ.map E = ((ρ.map e).map F) ⊗ₘ B
  apply Measure.ext_of_lintegral
  intro f hf
  let g (q : Q[k+1] × M[k+1]) := f (F q.1,a q.2)
  let b (z : Z) := ∫⁻ A, f (z,A) ∂B z
  have hg : Measurable g := hf.comp (hF.prodMap ha)
  have hb : Measurable b := hf.lintegral_kernel_prod_right'
  rw [lintegral_map hf hE,Measure.lintegral_compProd hf]
  change (∫⁻ p, g (e p,p w) ∂ρ) = ∫⁻ z, b z ∂(ρ.map e).map F
  rw [lintegral_crossoverPinnedWeylConeBridgeLaw_prefix_later_heatBridgeKernel hT k u w hu₀ huw hw₁ g hg,
    lintegral_map hb hF]
  apply lintegral_congr
  intro p
  unfold b B
  rw [Kernel.comap_apply,hLast]
  apply lintegral_congr
  intro A
  unfold g a
  rw [crossoverPositiveConeLift_coe]

private theorem measurable_crossoverConeBridgeSnoc {n k : ℕ} :
    Measurable (fun xy : (Fin n → P[k]) × P[k] ↦ Fin.snoc (α := fun _ : Fin (n+1) ↦ P[k]) xy.1 xy.2) := by
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Fin.snoc_last]
    exact measurable_snd
  · simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

private theorem map_crossoverPinnedWeylConeBridgeLaw_at_time_positive
    {T : ℝ} (hT : 0<T) (k : ℕ) (u : unitInterval) (hu₀ : 0<u) (hu₁ : u<1) :
    let S := T*((u:ℝ)-0)
    let R := T*(1-(u:ℝ))
    let I := crossoverConeDiagonalState (0:V[k+1])
    (crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1]).map
      (fun p ↦ crossoverPositiveConeLift (p u)) = crossoverConeHeatBridgeKernel k S R I I := by
  intro S R I
  let ρ := (crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1])
  let g (p : Q[k+1]) := p u
  let a := crossoverPositiveConeLift (k := k+1)
  have hg : Measurable g := (continuous_eval_const u).measurable
  have ha : Measurable a := measurable_crossoverPositiveConeLift (k+1)
  have h := map_crossoverPinnedWeylConeBridgeLaw_at_time_heatBridgeKernel hT k u hu₀ hu₁
  change ρ.map g = (crossoverConeHeatBridgeKernel k S R I I).map Subtype.val at h
  change ρ.map (a ∘ g) = _
  rw [← Measure.map_map ha hg,h,Measure.map_map ha measurable_subtype_coe]
  have hId : a ∘ (Subtype.val : P[k+1] → M[k+1]) = id := funext crossoverPositiveConeLift_coe
  rw [hId,Measure.map_id]

private theorem map_crossoverPinnedWeylConeBridgeLaw_matrix_mesh_single
    {T : ℝ} (hT : 0<T) (k : ℕ) (t : Fin 1 → unitInterval) (h₀ : 0<t 0) (h₁ : t 0<1) :
    let S := T*((t 0:ℝ)-0)
    let R := T*(1-(t 0:ℝ))
    let I := crossoverConeDiagonalState (0:V[k+1])
    (crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1]).map
      (fun p i ↦ crossoverPositiveConeLift (p (t i))) =
      (crossoverConeHeatBridgeKernel k S R I I).map (fun A (_ : Fin 1) ↦ A) := by
  intro S R I
  let e (p : Q[k+1]) := crossoverPositiveConeLift (p (t 0))
  let g (A : P[k+1]) (_ : Fin 1) := A
  have he : Measurable e := (measurable_crossoverPositiveConeLift (k+1)).comp (continuous_eval_const (t 0)).measurable
  have hg : Measurable g := measurable_pi_iff.mpr (fun _ ↦ measurable_id)
  have hR : (fun (p : Q[k+1]) i ↦ crossoverPositiveConeLift (p (t i))) = g ∘ e := by
    funext p i
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    rfl
  rw [hR,← Measure.map_map hg he]
  exact congrArg (Measure.map g) (map_crossoverPinnedWeylConeBridgeLaw_at_time_positive hT k (t 0) h₀ h₁)

set_option maxHeartbeats 2800000 in
theorem map_crossoverPinnedWeylConeBridgeLaw_matrix_mesh_succ
    {T : ℝ} (hT : 0<T) (k n : ℕ) (t : Fin (n+2) → unitInterval) (ht : StrictMono t)
    (h₀ : 0<t 0) (h₁ : t (Fin.last (n+1))<1) :
    let u := t (Fin.last n).castSucc
    let w := t (Fin.last (n+1))
    let R := T*((w:ℝ)-(u:ℝ))
    let U := T*(1-(w:ℝ))
    let I := crossoverConeDiagonalState (0:V[k+1])
    let ρ := (crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1])
    ρ.map (fun p i ↦ crossoverPositiveConeLift (p (t i))) =
      ((ρ.map (fun p (i : Fin (n+1)) ↦ crossoverPositiveConeLift (p (t i.castSucc)))) ⊗ₘ
        (crossoverConeHeatBridgeKernel k R U I).comap
          (fun xs : Fin (n+1) → P[k+1] ↦ xs (Fin.last n)) (measurable_pi_apply (Fin.last n))).map
        (fun q ↦ Fin.snoc (α := fun _ : Fin (n+2) ↦ P[k+1]) q.1 q.2) := by
  intro u w R U I ρ
  have hu₀ : 0<u := h₀.trans_le (ht.monotone (Fin.zero_le _))
  have hu' : 0<(u:ℝ) := hu₀
  have huw : u<w := ht (Fin.castSucc_lt_last _)
  let e := crossoverConeAffinePrefix (k+1) u
  let a := crossoverPositiveConeLift (k := k+1)
  let s (i : Fin (n+1)) := t i.castSucc
  have hs (i : Fin (n+1)) : s i≤u := ht.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))
  let r (i : Fin (n+1)) : unitInterval :=
    ⟨(s i:ℝ)/(u:ℝ),div_nonneg (s i).property.1 hu'.le, (div_le_one hu').mpr (hs i)⟩
  let F (p : Q[k+1]) (i : Fin (n+1)) := a (p (r i))
  let L (xs : Fin (n+1) → P[k+1]) := xs (Fin.last n)
  let f (p : Q[k+1]) (i : Fin (n+1)) := a (p (s i))
  let H (xy : (Fin (n+1) → P[k+1]) × P[k+1]) : Fin (n+2) → P[k+1] :=
    Fin.snoc (α := fun _ : Fin (n+2) ↦ P[k+1]) xy.1 xy.2
  let B := (crossoverConeHeatBridgeKernel k R U I).comap L (measurable_pi_apply (Fin.last n))
  let G (p : Q[k+1]) := (F (e p),a (p w))
  let m (p : Q[k+1]) (i : Fin (n+2)) := a (p (t i))
  have ha : Measurable a := measurable_crossoverPositiveConeLift (k+1)
  have he : Measurable e := (continuous_crossoverConeAffinePrefix (k+1) u).measurable
  have hF : Measurable F := measurable_pi_iff.mpr fun i ↦ ha.comp (continuous_eval_const (r i)).measurable
  have hG : Measurable G := (hF.comp he).prodMk (ha.comp (continuous_eval_const w).measurable)
  have hH : Measurable H := measurable_crossoverConeBridgeSnoc
  have hLast : r (Fin.last n) = 1 := by
    apply Subtype.ext
    change (u:ℝ)/(u:ℝ) = 1
    exact div_self hu'.ne'
  have hEnd (p : Q[k+1]) : L (F p) = a (p 1) := by
    unfold L F
    rw [hLast]
  have hFE : F ∘ e = f := by
    funext p i
    have htime : crossoverAffineTime 0 u (unitInterval.nonneg u) (r i) = s i := by
      apply Subtype.ext
      change ((u:ℝ)-0)*((s i:ℝ)/(u:ℝ))+0 = (s i:ℝ)
      rw [sub_zero,add_zero,mul_comm,div_mul_cancel₀ _ hu'.ne']
    change a (p (crossoverAffineTime 0 u _ (r i))) = a (p (s i))
    rw [htime]
  have hG' : G = fun p ↦ (f p,a (p w)) := by
    funext p
    exact Prod.ext (congrFun hFE p) rfl
  have hM : m = H ∘ G := by
    rw [hG']
    funext p i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [m,H,w,Function.comp_apply,Fin.snoc_last]
    · simp only [m,H,f,s,Function.comp_apply,Fin.snoc_castSucc]
  have hJoint := map_crossoverPinnedWeylConeBridgeLaw_observedPrefix_later_heatBridgeKernel
    hT k u w hu₀ huw h₁ F hF L (measurable_pi_apply (Fin.last n)) hEnd
  change ρ.map G = ((ρ.map e).map F) ⊗ₘ B at hJoint
  rw [Measure.map_map hF he,hFE] at hJoint
  change ρ.map m = (ρ.map f ⊗ₘ B).map H
  rw [hM,← Measure.map_map hH hG,hJoint]

def crossoverConeHeatBridgeMatrixMeshLaw {T : ℝ} (hT : 0<T) (k : ℕ) :
    (n : ℕ) → (t : Fin (n+1) → unitInterval) →
      (∀ i, 0<t i) → (∀ i, t i<1) → StrictMono t → Measure (Fin (n+1) → P[k+1])
  | 0, t, _, _, _ =>
      let I := crossoverConeDiagonalState (0:V[k+1])
      (crossoverConeHeatBridgeKernel k (T*((t 0:ℝ)-0)) (T*(1-(t 0:ℝ))) I I).map
        (fun A (_ : Fin 1) ↦ A)
  | n+1, t, h₀, h₁, ht =>
      let s (i : Fin (n+1)) := t i.castSucc
      let u := s (Fin.last n)
      let w := t (Fin.last (n+1))
      let I := crossoverConeDiagonalState (0:V[k+1])
      let R := T*((w:ℝ)-(u:ℝ))
      let U := T*(1-(w:ℝ))
      let A := crossoverConeHeatBridgeMatrixMeshLaw hT k n s (fun i ↦ h₀ i.castSucc)
        (fun i ↦ h₁ i.castSucc) (ht.comp Fin.strictMono_castSucc)
      (A ⊗ₘ (crossoverConeHeatBridgeKernel k R U I).comap
        (fun xs : Fin (n+1) → P[k+1] ↦ xs (Fin.last n)) (measurable_pi_apply (Fin.last n))).map
        (fun q ↦ Fin.snoc (α := fun _ : Fin (n+2) ↦ P[k+1]) q.1 q.2)

theorem map_crossoverPinnedWeylConeBridgeLaw_matrix_mesh
    {T : ℝ} (hT : 0<T) (k n : ℕ) (t : Fin (n+1) → unitInterval)
    (h₀ : ∀ i, 0<t i) (h₁ : ∀ i, t i<1) (ht: StrictMono t) :
    (crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1]).map
      (fun p i ↦ crossoverPositiveConeLift (p (t i))) =
      crossoverConeHeatBridgeMatrixMeshLaw hT k n t h₀ h₁ ht := by
  induction n with
  | zero => exact map_crossoverPinnedWeylConeBridgeLaw_matrix_mesh_single hT k t (h₀ 0) (h₁ 0)
  | succ n ih =>
    rw [map_crossoverPinnedWeylConeBridgeLaw_matrix_mesh_succ hT k n t ht (h₀ 0) (h₁ (Fin.last (n+1))),
      ih (fun i ↦ t i.castSucc) (fun i ↦ h₀ i.castSucc) (fun i ↦ h₁ i.castSucc) (ht.comp Fin.strictMono_castSucc)]
    rfl

theorem map_crossoverPinnedWeylConeBridgeLaw_ambient_matrix_mesh
    {T : ℝ} (hT : 0<T) (k n : ℕ) (t : Fin (n+1) → unitInterval)
    (h₀ : ∀ i, 0<t i) (h₁ : ∀ i, t i<1) (ht : StrictMono t) :
    (crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1]).map (fun p i ↦ p (t i)) =
      (crossoverConeHeatBridgeMatrixMeshLaw hT k n t h₀ h₁ ht).map (fun xs i ↦ (xs i).val) := by
  let ρ := (crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1])
  let a (p : Q[k+1]) (i : Fin (n+1)) := crossoverPositiveConeLift (p (t i))
  let val (x : Fin (n+1) → P[k+1]) (i : Fin (n+1)) := (x i).val
  have ha : Measurable a := measurable_pi_iff.mpr (fun i ↦
    (measurable_crossoverPositiveConeLift (k+1)).comp (continuous_eval_const (t i)).measurable)
  have hval : Measurable val := measurable_pi_iff.mpr (fun i ↦ measurable_subtype_coe.comp (measurable_pi_apply i))
  have hEq : (fun (p : Q[k+1]) (i : Fin (n+1)) ↦ p (t i)) =ᵐ[ρ] val ∘ a := by
    filter_upwards [ae_crossoverPinnedWeylConeBridgeLaw_countableInterior_strictLogSpectrum hT k t h₀ h₁]
      with p hp
    funext i
    exact (crossoverPositiveConeLift_val (hp i).1).symm
  rw [Measure.map_congr hEq,← Measure.map_map hval ha,
    map_crossoverPinnedWeylConeBridgeLaw_matrix_mesh hT k n t h₀ h₁ ht]

theorem eq_crossoverPinnedWeylConeBridgeLaw_of_matrix_mesh
    {T : ℝ} (hT : 0<T) (k : ℕ) (ρ : ProbabilityMeasure Q[k+1])
    (hρ : ∀ (n : ℕ) (t : Fin (n+1) → unitInterval) (h₀ : ∀ i, 0<t i) (h₁ : ∀ i, t i<1)
      (ht : StrictMono t), (ρ : Measure Q[k+1]).map (fun p i ↦ p (t i)) =
        (crossoverConeHeatBridgeMatrixMeshLaw hT k n t h₀ h₁ ht).map (fun xs i ↦ (xs i).val)) :
    ρ = crossoverPinnedWeylConeBridgeLaw hT k := by
  refine probabilityMeasure_eq_of_ordered_interior_path_eval
    (E := Fin (k+1) → Fin (k+1) → ℂ) ?_
  intro n t ht h₀ h₁
  have ht₀ (i : Fin (n+1)) : 0<t i := h₀.trans_le (ht.monotone (Fin.zero_le i))
  have ht₁ (i : Fin (n+1)) : t i<1 := (ht.monotone (Fin.le_last i)).trans_lt h₁
  apply ProbabilityMeasure.toMeasure_injective
  change (ρ : Measure Q[k+1]).map (fun p i ↦ p (t i)) =
    (crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1]).map (fun p i ↦ p (t i))
  rw [hρ n t ht₀ ht₁ ht,map_crossoverPinnedWeylConeBridgeLaw_ambient_matrix_mesh hT k n t ht₀ ht₁ ht]

theorem existsUnique_crossoverConeHeatBridgePathLaw_matrix_mesh {T : ℝ} (hT : 0<T) (k : ℕ) :
    ∃! ρ : ProbabilityMeasure Q[k+1],
      ∀ (n : ℕ) (t : Fin (n+1) → unitInterval) (h₀ : ∀ i, 0<t i) (h₁ : ∀ i, t i<1)
        (ht : StrictMono t), (ρ : Measure Q[k+1]).map (fun p i ↦ p (t i)) =
          (crossoverConeHeatBridgeMatrixMeshLaw hT k n t h₀ h₁ ht).map (fun xs i ↦ (xs i).val) :=
  ⟨crossoverPinnedWeylConeBridgeLaw hT k,
    map_crossoverPinnedWeylConeBridgeLaw_ambient_matrix_mesh hT k,
    fun ρ hρ ↦ eq_crossoverPinnedWeylConeBridgeLaw_of_matrix_mesh hT k ρ hρ⟩

end NHBandPoisson
