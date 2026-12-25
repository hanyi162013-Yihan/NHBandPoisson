# Definition 1.9 and the moving-bulk limit

The critical density is first obtained as a joint integral in coordinates adapted to the matrix model. [`definition19_correspondence`](../NHBandPoisson/Definition19Correspondence.lean#L95) proves that this integral equals the bridge expectation in the expanded manuscript. The equality holds in $\mathbb C$ for every $\tau>0$, every order $k=j+1$ and every $x\in\mathbb C^k$. It includes $k=1$ and repeated coordinates.

```lean
import ExpandedPaper

open NHBandPoisson

#check definition19_integral
#check definition19_correspondence
#check expanded_definition1_9
#check expanded_theorem1_8a_bridge
```

## The formula

Let $T=3\tau/2$, $d=k^2$, $b=k(k-1)/2$ and $c_k=\prod_{r=0}^{k-1}r!/(2\pi)^{k(k+1)/2}$. The spectral heat density $p_T$ uses Haar probability. The [prefactor proof](../NHBandPoisson/Definition19Constants.lean#L47) gives

$$
\xi_k(T)=c_k(2\pi T)^{d/2} p_T(I)\exp\left(-\frac{\tau k(k^2-1)}{16}\right).
$$

[`definition19Correlation`](../NHBandPoisson/Definition19Correspondence.lean#L48) specializes [`crossoverBridgeIntegral`](../NHBandPoisson/CrossoverPathFunctional.lean#L76) to the independent path laws and an actual solution of the path equation. Writing $t$ for the strict upper entries gives

$$
C_{\tau,k}(x)=\frac{\xi_k(T)}{\pi^b}
  \int_{\mathbb C^b}\mathbb E\left[(-1)^{km} B\,e^S\right]\,d^{2b}t .
$$

The [coordinate count](../NHBandPoisson/Definition19Constants.lean#L17) verifies $b$. The Lean type `FlagLowerEntry` labels the strict entries. The [map `schurFlagUpperOfSpectral`](../NHBandPoisson/SchurFlagSpectralCoordinateSplit.lean#L90) places them above the diagonal. The factor $0!=1$ accounts for the product starting at zero in Lean.

## The two heat bridges

[`definition19Law`](../NHBandPoisson/Definition19Correspondence.lean#L30) takes the product of an independent Haar unitary, the compact bridge and the pinned Cholesky coordinates. It is a probability measure. The free transitions determine the bridge laws through their distributions at all finite ordered lists of interior times.

| Paper object | What the proofs check |
| --- | --- |
| $Y$ | The [Cholesky pushforward](../NHBandPoisson/Definition19SourceBridge.lean#L46) gives the cone law with both endpoints at $I$. Its [finite-dimensional laws characterize it](../NHBandPoisson/Definition19SourceBridge.lean#L63). |
| Cone metric | The [orthonormal frame](../NHBandPoisson/Definition19SourceBridge.lean#L101) and [connection calculation](../NHBandPoisson/Definition19SourceBridge.lean#L210) yield the [free generator](../NHBandPoisson/Definition19SourceBridge.lean#L233) $T\Delta/2$ for bounded $C^3$ ambient tests. |
| $U_0$ | [Weighted Haar increments](../NHBandPoisson/Definition19Heat.lean#L91) give the pinned observations. The return density at $I$ is positive and the [probability law is unique](../NHBandPoisson/Definition19Heat.lean#L118). |
| Frobenius metric | Left translation of $iH$ gives [isometric tangent coordinates](../NHBandPoisson/Definition19Metric.lean#L32) that [span the tangent space](../NHBandPoisson/Definition19Metric.lean#L43). The [exponential curves](../NHBandPoisson/Definition19Metric.lean#L74) have [normal acceleration](../NHBandPoisson/Definition19Metric.lean#L87). |
| Unitary generator | The [heat step differs from the Gaussian exponential step by $o(t)$](../NHBandPoisson/Definition19HeatChart.lean#L163) against continuous tests. The [Gaussian calculation](../NHBandPoisson/Definition19HeatGaussian.lean#L66) gives half the trace of the Hessian. [`definition19Unitary_generator`](../NHBandPoisson/Definition19HeatGenerator.lean#L41) gives $T\Delta/2$ at each starting point for continuous tests with $C^3$ pullback in the exponential coordinates. The [Weyl character computation](../NHBandPoisson/Definition19Heat.lean#L67) checks the same time scale spectrally. |
| $U=U_{\mathrm{Haar}} U_0$ and $m$ | The [normalized determinant](../NHBandPoisson/Definition19AngularPath.lean#L78) cancels the anchor. A [continuous logarithmic lift](../NHBandPoisson/Definition19Angular.lean#L23) ends at $2\pi i m$ and gives the sign $(-1)^{km}$ almost surely. |

The generators here are those of the free processes used to form the bridges. The endpoint conditioning is imposed by the pinned laws.

## Fields, path equation and integration

With the notation below, the determinant and source exponent in the expectation are

$
B=\det\left(\int_0^1 \operatorname{diag}(P(s),Q(s))\Phi_{\rm ev}(s)\,ds\right),
\qquad S=\int_0^1\left[\operatorname{Tr}(U^*DUD^*)-\operatorname{Tr}(A^*FAF^{-1})\right]ds.
$

1. [Normalize the positive path](../NHBandPoisson/Definition19Source.lean#L37) with $K=\int_0^1Y(s)\,ds$ and $F=K^{-1/2}YK^{-1/2}$. The [integral of $F$](../NHBandPoisson/Definition19Source.lean#L46) is $I$. The [tensor definitions](../NHBandPoisson/CrossoverPathFunctional.lean#L38) use $P=F\otimes U^*$ and $Q=F^{-1}\otimes U$.
2. Put $D=\mathrm{diag}(x)$, $A=D+t$ and $M_1=I\otimes D-A\otimes I$. The [initial value problem](../NHBandPoisson/CrossoverPathFunctional.lean#L47) has initial matrix $I_{2d}$ and off-diagonal blocks $\sqrt T M_1 Q$ and $\sqrt T M_1^* P$. Lean proves [existence](../NHBandPoisson/Definition19Integrand.lean#L42). Conjugating by $\mathrm{diag}(I,-I)$ accounts for the opposite sign in the earlier response equation and [preserves the determinant](../NHBandPoisson/Definition19Determinant.lean#L50).
3. The [source identity](../NHBandPoisson/Definition19Source.lean#L91) matches the exponential of the trace difference. Together with $B$ and the winding sign, this gives [equality of the integrands](../NHBandPoisson/Definition19Integrand.lean#L64) on the set of based unitary loops.
4. The [Fubini proof](../NHBandPoisson/Definition19Fubini.lean#L24) puts the strict entries first, moves the normalized Lebesgue factor outside and preserves integrability. [`definition19_integral`](../NHBandPoisson/Definition19Correspondence.lean#L59) proves integrability and equality for any family of solutions of the specified ODE. The subsequent [realness proof](../NHBandPoisson/Definition19Correspondence.lean#L99) justifies taking the real part.

## Theorem 1.8(a)

Let $W,L\to\infty$, $L/W\to\tau>0$, $a_N\to a_0$ and $|a_0|<1$. Write $\sigma=\tau/(1-|a_0|^2)$ and $Z_k=\pi^k\prod_{r=0}^{k-1} r!$. [`expanded_theorem1_8a_bridge`](../circular-law/ExpandedDefinition19.lean#L45) gives both locally uniform limits

$$
\rho^{(k)}_{\rm scaled}(x)\longrightarrow
  |V(x)|^2 C_{\sigma,k}(x)/Z_k,\qquad
\rho^{(k)}_{\rm divided}(x)\longrightarrow C_{\sigma,k}(x)/Z_k .
$$

Here $\rho^{(k)}_{\rm scaled}(x)=N^{-k}\rho_N^{(k)}(a_N+x_1/\sqrt N,\ldots,a_N+x_k/\sqrt N)$. The divided density is the continuous extension of $\rho^{(k)}_{\rm scaled}(x)/|V(x)|^2$ across coincidences. The theorem also gives convergence in total variation on each bounded Borel window. The [audit](../CheckDefinition19.lean) checks the proof dependencies linking the original convergence theorem to this formulation. Its [saved output](../verification/CheckDefinition19.txt) includes the elaborated statements.
