module

public import NHBandPoisson.KernelTransferReference
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Instances.Real.Lemmas

/-! The frozen two-sign transfer in the growing-width density expansion
has an explicit Perron projection. Its powers forget nonnegative
boundary messages uniformly on closed bulk ranges. -/

@[expose] public noncomputable section

open Matrix Set
open scoped Matrix

namespace NHBandPoisson

def growingDensityTransferDiagonal (q : ℝ) : ℝ := (2+q/(1-q))/3

def growingDensityTransferOffDiagonalRoot (q : ℝ) : ℝ :=
  Real.sqrt ((1+2*(q/(1-q)))/3)

def growingDensityTransferPerronEigenvalue (q : ℝ) : ℝ :=
  (1-q)/3*(growingDensityTransferDiagonal q + growingDensityTransferOffDiagonalRoot q)

def growingDensityTransferPerronProjection (q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let r := growingDensityTransferOffDiagonalRoot q
  (1/2:ℝ) • !![1, r⁻¹; r,1]

def growingDensityTransferEigenvalueRatio (q : ℝ) : ℝ :=
  (growingDensityTransferDiagonal q - growingDensityTransferOffDiagonalRoot q) /
    (growingDensityTransferDiagonal q + growingDensityTransferOffDiagonalRoot q)

private theorem growingDensityTransferRadical_bounds {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    0 < growingDensityTransferOffDiagonalRoot q ∧
      growingDensityTransferOffDiagonalRoot q ≤ growingDensityTransferDiagonal q := by
  let t := q/(1-q)
  have ht : 0 ≤ t := div_nonneg hq₀ (sub_pos.mpr hq₁).le
  change 0 < Real.sqrt ((1+2*t)/3) ∧ Real.sqrt ((1+2*t)/3) ≤ (2+t)/3
  refine ⟨Real.sqrt_pos.2 (by positivity), le_of_sq_le_sq ?_ (by positivity)⟩
  rw [Real.sq_sqrt (by positivity)]
  nlinarith [sq_nonneg (t-1)]

theorem growingDensityTransferPerronEigenvalue_pos {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    0 < growingDensityTransferPerronEigenvalue q := by
  have h := growingDensityTransferRadical_bounds hq₀ hq₁
  unfold growingDensityTransferPerronEigenvalue
  exact mul_pos (div_pos (sub_pos.mpr hq₁) (by norm_num)) (by linarith [h.1,h.2])

theorem growingDensityTransferEigenvalueRatio_mem_Ico {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    growingDensityTransferEigenvalueRatio q ∈ Ico (0:ℝ) 1 := by
  have h := growingDensityTransferRadical_bounds hq₀ hq₁
  have hSum : 0 < growingDensityTransferDiagonal q + growingDensityTransferOffDiagonalRoot q := by
    linarith [h.1,h.2]
  unfold growingDensityTransferEigenvalueRatio
  exact ⟨div_nonneg (sub_nonneg.mpr h.2) hSum.le, (div_lt_one hSum).mpr (by linarith [h.1])⟩

theorem growingDensityTransferPerronProjection_pos {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (i j : Fin 2) : 0 < growingDensityTransferPerronProjection q i j := by
  have h := (growingDensityTransferRadical_bounds hq₀ hq₁).1
  fin_cases i <;> fin_cases j <;>
    simp [growingDensityTransferPerronProjection] <;> positivity

private theorem growingDensityTransferPerronProjection_sq {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    growingDensityTransferPerronProjection q * growingDensityTransferPerronProjection q =
      growingDensityTransferPerronProjection q := by
  let r := growingDensityTransferOffDiagonalRoot q
  have hr : r ≠ 0 := (growingDensityTransferRadical_bounds hq₀ hq₁).1.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [growingDensityTransferPerronProjection, Matrix.mul_apply, Fin.sum_univ_two,
      ← show r = growingDensityTransferOffDiagonalRoot q from rfl] <;> field_simp [hr] <;> ring

theorem growingDensityTransferPerron_decomposition {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    (growingDensityTransferPerronEigenvalue q)⁻¹ • kernelReferenceTransfer q =
      growingDensityTransferPerronProjection q + growingDensityTransferEigenvalueRatio q •
        ((1:Matrix (Fin 2) (Fin 2) ℝ)-growingDensityTransferPerronProjection q) := by
  let a := growingDensityTransferDiagonal q
  let r := growingDensityTransferOffDiagonalRoot q
  let b := (1-q)/3
  have h := growingDensityTransferRadical_bounds hq₀ hq₁
  have hr : r ≠ 0 := h.1.ne'
  have hab : a+r ≠ 0 := (by linarith only [h.1,h.2] : 0 <
    growingDensityTransferDiagonal q + growingDensityTransferOffDiagonalRoot q).ne'
  have hb : b ≠ 0 := (div_pos (sub_pos.mpr hq₁) (by norm_num) : 0 < (1-q)/3).ne'
  have hSq : r^2=(1+2*(q/(1-q)))/3 := Real.sq_sqrt (by positivity [div_nonneg hq₀ (sub_pos.mpr hq₁).le])
  have hT : kernelReferenceTransfer q = b • !![a,1;r^2,a] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [kernelReferenceTransfer, a, b, hSq,
      growingDensityTransferDiagonal, mul_comm]
  rw [hT]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [growingDensityTransferPerronEigenvalue, growingDensityTransferPerronProjection,
      growingDensityTransferEigenvalueRatio,
      ← show a = growingDensityTransferDiagonal q from rfl,
      ← show b = (1-q)/3 from rfl,
      ← show r = growingDensityTransferOffDiagonalRoot q from rfl] <;>
    field_simp [hr,hb,hab] <;> ring

theorem growingDensityTransferPerron_power {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (n : ℕ) :
    ((growingDensityTransferPerronEigenvalue q)⁻¹ • kernelReferenceTransfer q)^n =
      growingDensityTransferPerronProjection q + (growingDensityTransferEigenvalueRatio q)^n •
        ((1:Matrix (Fin 2) (Fin 2) ℝ)-growingDensityTransferPerronProjection q) := by
  let P := growingDensityTransferPerronProjection q
  let S := 1-P
  let ρ := growingDensityTransferEigenvalueRatio q
  have hP : P*P=P := growingDensityTransferPerronProjection_sq hq₀ hq₁
  have hPS : P*S=0 := by dsimp only [S]; rw [mul_sub,mul_one,hP,sub_self]
  have hSP : S*P=0 := by dsimp only [S]; rw [sub_mul,one_mul,hP,sub_self]
  have hS : S*S=S := by
    change (1-P)*S=S
    rw [sub_mul,one_mul,hPS,sub_zero]
  rw [growingDensityTransferPerron_decomposition hq₀ hq₁]
  change (P+ρ • S)^n=P+ρ^n • S
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [pow_succ,ih]
    simp only [add_mul,mul_add,Matrix.mul_smul,Matrix.smul_mul, hP,hPS,hSP,hS,
      smul_zero,add_zero,zero_add,smul_smul,pow_succ]
    rw [mul_comm ρ (ρ^n)]

theorem abs_growingDensityTransferPerron_power_sub {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (n : ℕ) (i j : Fin 2) :
    |(((growingDensityTransferPerronEigenvalue q)⁻¹ • kernelReferenceTransfer q)^n) i j -
      growingDensityTransferPerronProjection q i j| =
      (growingDensityTransferEigenvalueRatio q)^n * growingDensityTransferPerronProjection q i j := by
  have hρ := (growingDensityTransferEigenvalueRatio_mem_Ico hq₀ hq₁).1
  have hP := growingDensityTransferPerronProjection_pos hq₀ hq₁ i j
  rw [growingDensityTransferPerron_power hq₀ hq₁]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,add_sub_cancel_left,abs_mul,
    abs_of_nonneg (pow_nonneg hρ n)]
  congr 1
  have hr := (growingDensityTransferRadical_bounds hq₀ hq₁).1
  fin_cases i <;> fin_cases j <;>
    simp [growingDensityTransferPerronProjection, abs_of_nonneg (by positivity :
      0 ≤ growingDensityTransferOffDiagonalRoot q), abs_of_nonneg (inv_nonneg.mpr hr.le)] <;> norm_num

theorem exists_growingDensityTransfer_uniform_ratio {Q : ℝ} (hQ₀ : 0 ≤ Q) (hQ₁ : Q < 1) :
    ∃ ρ ∈ Ico (0:ℝ) 1, ∀ q ∈ Icc 0 Q, growingDensityTransferEigenvalueRatio q ≤ ρ := by
  have hC : ContinuousOn (fun q : ℝ ↦ q/(1-q)) (Icc 0 Q) := by
    apply continuous_id.continuousOn.div ((continuous_const.sub continuous_id).continuousOn)
    exact fun q hq ↦ (sub_pos.mpr (hq.2.trans_lt hQ₁)).ne'
  have hA : ContinuousOn growingDensityTransferDiagonal (Icc 0 Q) := by
    unfold growingDensityTransferDiagonal
    exact (continuousOn_const.add hC).div_const 3
  have hR : ContinuousOn growingDensityTransferOffDiagonalRoot (Icc 0 Q) := by
    unfold growingDensityTransferOffDiagonalRoot
    exact ((continuousOn_const.add (hC.const_mul 2)).div_const 3).sqrt
  have hRatio : ContinuousOn growingDensityTransferEigenvalueRatio (Icc 0 Q) := by
    unfold growingDensityTransferEigenvalueRatio
    apply (hA.sub hR).div (hA.add hR)
    intro q hq
    have h := growingDensityTransferRadical_bounds hq.1 (hq.2.trans_lt hQ₁)
    exact (by linarith [h.1,h.2] : 0 < growingDensityTransferDiagonal q + growingDensityTransferOffDiagonalRoot q).ne'
  obtain ⟨q,hq,hMax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,le_rfl,hQ₀⟩ hRatio
  exact ⟨_,growingDensityTransferEigenvalueRatio_mem_Ico hq.1 (hq.2.trans_lt hQ₁),fun p hp ↦ hMax hp⟩

/-- The same relative error works against any pair of nonnegative boundary messages. -/
theorem exists_growingDensityTransfer_uniform_boundary_forgetting {Q : ℝ} (hQ₀ : 0 ≤ Q) (hQ₁ : Q < 1) :
    ∃ ρ ∈ Ico (0:ℝ) 1, ∀ q ∈ Icc 0 Q, ∀ n : ℕ, ∀ L R : Fin 2 → ℝ,
      (∀ i, 0 ≤ L i) → (∀ j, 0 ≤ R j) →
      |(∑ i, ∑ j, L i * (((growingDensityTransferPerronEigenvalue q)⁻¹ • kernelReferenceTransfer q)^n) i j * R j) -
        (∑ i, ∑ j, L i * growingDensityTransferPerronProjection q i j * R j)| ≤
        ρ^n * (∑ i, ∑ j, L i * growingDensityTransferPerronProjection q i j * R j) := by
  obtain ⟨ρ,hρ,hBound⟩ := exists_growingDensityTransfer_uniform_ratio hQ₀ hQ₁
  refine ⟨ρ,hρ,?_⟩
  intro q hq n L R hL hR
  let A := ((growingDensityTransferPerronEigenvalue q)⁻¹ • kernelReferenceTransfer q)^n
  let P := growingDensityTransferPerronProjection q
  change |(∑ i, ∑ j, L i*A i j*R j) - (∑ i, ∑ j, L i*P i j*R j)| ≤
    ρ^n*(∑ i, ∑ j, L i*P i j*R j)
  simp_rw [← Finset.sum_sub_distrib, ← sub_mul, ← mul_sub]
  calc
    _ ≤ ∑ i, ∑ j, |L i*(A i j-P i j)*R j| := by
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, ρ^n*(L i*P i j*R j) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul,abs_mul,abs_of_nonneg (hL i),abs_of_nonneg (hR j)]
      change L i * |(((growingDensityTransferPerronEigenvalue q)⁻¹ • kernelReferenceTransfer q)^n) i j -
        growingDensityTransferPerronProjection q i j| * R j ≤ ρ^n*(L i*P i j*R j)
      rw [abs_growingDensityTransferPerron_power_sub hq.1 (hq.2.trans_lt hQ₁)]
      have hRatio := pow_le_pow_left₀ (growingDensityTransferEigenvalueRatio_mem_Ico hq.1 (hq.2.trans_lt hQ₁)).1
        (hBound q hq) n
      have hPos := (growingDensityTransferPerronProjection_pos hq.1 (hq.2.trans_lt hQ₁) i j).le
      calc
        _ ≤ L i*(ρ^n*P i j)*R j :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRatio hPos) (hL i)) (hR j)
        _ = _ := by ring
    _ = _ := by simp only [Finset.mul_sum]

end NHBandPoisson
