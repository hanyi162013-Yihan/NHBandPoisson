module

public import NHBandPoisson.CrossoverVolterraCompressedReserve
public import NHBandPoisson.CrossoverSchurPinWeightedTail

/-! Integration of the compressed Volterra remainder against the
conditional Schur Gaussian. Only the extensive frame envelope remains
on the right-hand side. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "I[" L "," F "]" => Fin L×F
local notation "M[" I "]" => Matrix I I ℂ

theorem exists_lintegral_ginibreVolterraCompressedPinTail_le
    (f s v : ℕ) {C S B a θ b₀ c₀ : ℝ}
    (hC : 0≤C) (hS : 0≤S) (hB : 0≤B) (ha : 1≤a) (hθ : 0<θ) (hRes : θ*c₀≤1/2) :
    ∃ b : ℕ, 0<b ∧ ∃ K : ℝ, 0≤K ∧ ∀ {L : ℕ}, b≤L →
      ∀ {X : Type*} [MeasurableSpace X] {F G P : Type*}
        [Fintype F] [DecidableEq F]
        [Fintype G] [DecidableEq G] [Nonempty G] [Fintype P] [DecidableEq P],
      Fintype.card F=v → Fintype.card G=f →
      ∀ (μ : Measure X) (p w : X → ℝ) (J : X → Type*)
        [∀ x, Fintype (J x)] [∀ x, DecidableEq (J x)],
      ∀ (H : X → Fin L → M[F]) (label : ∀ x, Fin L → J x) (start : ∀ x, J x → ℕ)
        (D : X → ℂ → M[I[L,F]]),
      let R x := ginibreCutVolterraMatrix (H x)
      let V₀ x := ginibreResetVolterraMatrix (H x) (label x) (start x)
      let off (E : M[I[L,F]]) := Matrix.fromBlocks (0 : M[I[L,F]]) E (-Eᴴ) 0
      let E x u := (L:ℝ)*ginibreComplexFrobeniusSq (D x u)
      let j (x : X) := Fintype.card (J x)
      ∀ (T : X → M[I[L,F]⊕I[L,F]]) (U : X → ComplexUnitary (I[L,F]⊕I[L,F]))
        (e : G⊕P≃I[L,F]⊕I[L,F]),
      (∀ᵐ x ∂μ, 0<p x) → (∀ x, 0≤w x) → (∀ x, B≤a^(j x)) →
      (∀ᵐ x ∂μ, (∀ i, start x (label x i) ≤ i.val) ∧
        (∀ i k, ‖V₀ x i k‖≤B) ∧ (∀ i k, ‖(R x-V₀ x) i k‖≤a^(j x)) ∧
        IsUnit (T x).det ∧ ‖(T x)⁻¹‖≤C ∧
        (∀ u i, ((Finset.univ : Finset I[L,F]).filter (fun k ↦ D x u i k≠0)).card≤s) ∧
        (∀ (u : ℂ) (V : M[I[L,F]]), (∀ i k, ‖V i k‖≤B) →
          ‖((T x)⁻¹*off (D x u*V)).trace‖≤S*Real.sqrt (E x u)) ∧
        (∀ u, E x u≤b₀+c₀*(p x*‖u‖^2))) →
      let G₀ x u := ((U x).valᴴ*(T x+off (D x u*R x))*(U x).val).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
      ∀ R₀ : ℝ, (∫⁻ x, (∫⁻ u in {u : ℂ | R₀ < p x*‖u‖^2},
        ENNReal.ofReal ((p x/Real.pi)*Real.exp (-p x*‖u‖^2)*(w x*‖(G₀ x u).det‖))) ∂μ) ≤
        ENNReal.ofReal (4*Real.exp (θ*b₀-R₀/4)) *
          (∫⁻ x, ENNReal.ofReal (Real.exp (K*(1+(j x:ℝ)^2))*(w x*‖(T x).det‖)) ∂μ) := by
  obtain ⟨b,hb,K,hK,hCmp⟩ := exists_norm_det_ginibreVolterraCompression_le_reserve f s v hC hS hB ha hθ
  refine ⟨b,hb,K,hK,?_⟩
  intro L hbL X _ F G P _ _ _ _ _ _ _ hF hG μ p w J _ _ H label start D R V₀ off E j T U e hp hw hBa hh A R₀
  let C₀ (x : X) := Real.exp (K*(1+(j x:ℝ)^2))
  let L₀ (x : X) := C₀ x*(w x*‖(T x).det‖)
  have hL (x : X) : 0≤L₀ x :=
    mul_nonneg (Real.exp_nonneg _) (mul_nonneg (hw x) (norm_nonneg _))
  have hEnv : ∀ᵐ x ∂μ, ∀ u, w x*‖(A x u).det‖≤L₀ x*Real.exp (θ*E x u) := by
    filter_upwards [hh] with x hx
    obtain ⟨hStart,hWithin,hOutside,hUnit,hInv,hRow,hTrace,_⟩ := hx
    intro u
    have hd := hCmp hbL hF hG (H x) (label x) (start x) (D x u)
      hStart (hRow u) (hBa x) hWithin hOutside (T x) (U x) e hUnit hInv (hTrace u) 1
    have hd' : ‖(A x u).det‖≤‖(T x).det‖*Real.exp (K*(1+(j x:ℝ)^2)+θ*E x u) := by
      simpa only [A,R,E,off,one_smul,norm_one,one_mul,
        Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg L) (ginibreComplexFrobeniusSq_nonneg (D x u)))] using hd
    apply (mul_le_mul_of_nonneg_left hd' (hw x)).trans_eq
    rw [Real.exp_add]
    dsimp only [L₀,C₀]
    ring
  have hE := hh.mono fun _ hx ↦ hx.2.2.2.2.2.2.2
  exact lintegral_crossoverSchurPinTail_of_residual_energy μ p L₀
    (fun x u ↦ w x*‖(A x u).det‖) E R₀ hθ.le hRes hp hL hEnv hE

end NHBandPoisson
