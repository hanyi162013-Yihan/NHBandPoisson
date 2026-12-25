module

public import NHBandPoisson.CrossoverArcMeshTraceWordL2

/-! Summing the exact degree weights keeps the finite mesh transfer
trace bounded in L² uniformly over meshes and windings. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

def crossoverArcBridgeMeshTransfer (r s : ℂ) (d : ℝ) (n : ℕ) (m : ℤ) (f : P×P) : M :=
  let q (t : ℝ) := Complex.exp (crossoverArcBridgePhaseOnLine m f t)
  let p (t : ℝ) := crossoverArcIntervalMark d t*Complex.exp (-crossoverArcBridgePhaseOnLine m f t)
  crossoverArcEulerTransfer r s ((1/(n+1):ℝ):ℂ)
    (p ∘ crossoverArcMeshTime n) (q ∘ crossoverArcMeshTime n) (n+1)

private theorem crossoverArc_trace_list_sum (xs : List M) :
    (xs.sum).trace=(xs.map Matrix.trace).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Matrix.trace_add,ih]

theorem crossoverArcBridgeMeshTransfer_trace_eq_word_sum (r s : ℂ) (d : ℝ)
    (n : ℕ) (m : ℤ) (f : P×P) :
    (crossoverArcBridgeMeshTransfer r s d n m f).trace =
      ((crossoverArcEulerIndexWords (n+1)).map
        (crossoverArcEulerBridgeTraceWord r s ((1/(n+1):ℝ):ℂ) d n m f)).sum := by
  let q (t : ℝ) := Complex.exp (crossoverArcBridgePhaseOnLine m f t)
  let p (t : ℝ) := crossoverArcIntervalMark d t*Complex.exp (-crossoverArcBridgePhaseOnLine m f t)
  change (crossoverArcEulerTransfer r s ((1/(n+1):ℝ):ℂ)
    (p ∘ crossoverArcMeshTime n) (q ∘ crossoverArcMeshTime n) (n+1)).trace=_
  rw [crossoverArcEulerTransfer_eq_word_sum,crossoverArc_trace_list_sum,List.map_map]
  rfl

private theorem crossoverArc_lpNorm_list_sum {X I : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} (hp : 1≤p)
    (w : List I) (F : I→X→ℂ) (B : I→ℝ)
    (h : ∀ i∈w,MemLp (F i) p μ ∧ lpNorm (F i) p μ≤B i) :
    MemLp (w.map F).sum p μ ∧ lpNorm (w.map F).sum p μ≤(w.map B).sum := by
  induction w with
  | nil => simp
  | cons j w ih =>
    obtain ⟨hJ,hJB⟩ := h j (by simp)
    obtain ⟨hW,hWB⟩ := ih (fun i hi ↦ h i (by simp [hi]))
    simp only [List.map_cons,List.sum_cons]
    exact ⟨hJ.add hW,(lpNorm_add_le hJ hp).trans (add_le_add hJB hWB)⟩

private theorem crossoverArc_list_sum_fun_apply {X I : Type*} (w : List I) (F : I→X→ℂ) (x : X) :
    (w.map F).sum x=(w.map (fun i ↦ F i x)).sum := by
  induction w with
  | nil => rfl
  | cons j w ih => simp only [List.map_cons,List.sum_cons,Pi.add_apply,ih]

theorem memLp_and_lpNorm_crossoverArcBridgeMeshTransfer_trace_nat_le {T : ℝ} (hT : 0≤T)
    (r s : ℂ) (d : ℝ) (n : ℕ) (m : ℤ) (k : ℕ) (hk : 1≤k) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverBrownianBridgePathLaw T)
    let F (f : P×P) := (crossoverArcBridgeMeshTransfer r s d n m f).trace
    MemLp F (k:ℝ≥0∞) μ ∧ lpNorm F (k:ℝ≥0∞) μ≤2*Real.exp (T/8*k)*Real.exp (1+‖r*s‖) := by
  intro μ F
  let W := crossoverArcEulerIndexWords (n+1)
  let δ : ℂ := ((1/(n+1):ℝ):ℂ)
  let A (w : List ℕ) (f : P×P) := crossoverArcEulerBridgeTraceWord r s δ d n m f w
  let x := ‖δ‖*(1+‖r*s‖)
  let C := 2*Real.exp (T/8*k)
  have hk' : (1:ℝ≥0∞)≤k := by exact_mod_cast hk
  have hWord (w : List ℕ) (hw : w∈W) :
      MemLp (A w) (k:ℝ≥0∞) μ ∧ lpNorm (A w) (k:ℝ≥0∞) μ≤C*x^w.length :=
    memLp_and_lpNorm_crossoverArcEulerBridgeTraceWord_nat_le hT r s δ d n m w hw k hk
  have h := crossoverArc_lpNorm_list_sum hk' W A (fun w ↦ C*x^w.length) hWord
  have hEq : F=(W.map A).sum := by
    funext f
    rw [crossoverArc_list_sum_fun_apply W A f]
    exact crossoverArcBridgeMeshTransfer_trace_eq_word_sum r s d n m f
  rw [hEq]
  refine ⟨h.1,h.2.trans ?_⟩
  rw [crossoverArc_sum_map_mul_left]
  change C*((crossoverArcEulerIndexWords (n+1)).map (fun w ↦ x^w.length)).sum≤_
  rw [sum_crossoverArcEulerIndexWords_weight]
  have hScale : ((n+1:ℕ):ℝ)*x=1+‖r*s‖ := by
    dsimp only [δ,x]
    rw [Nat.cast_succ,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    field_simp
  apply mul_le_mul_of_nonneg_left _ (by dsimp only [C]; positivity)
  rw [← hScale,Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by dsimp only [x]; positivity)
  simpa only [add_comm (1:ℝ)] using Real.add_one_le_exp x

theorem memLp_and_lpNorm_crossoverArcBridgeMeshTransfer_trace_le {T : ℝ} (hT : 0≤T)
    (r s : ℂ) (d : ℝ) (n : ℕ) (m : ℤ) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverBrownianBridgePathLaw T)
    let F (f : P×P) := (crossoverArcBridgeMeshTransfer r s d n m f).trace
    MemLp F 2 μ ∧ lpNorm F 2 μ≤2*Real.exp (T/4)*Real.exp (1+‖r*s‖) := by
  have h := memLp_and_lpNorm_crossoverArcBridgeMeshTransfer_trace_nat_le hT r s d n m 2 (by norm_num)
  simpa only [Nat.cast_ofNat,show T/8*(2:ℝ)=T/4 by ring] using h

end NHBandPoisson
