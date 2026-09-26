import Mathlib
import Architect
import OperatorRidgelet.ToMathlib.DiagonalHilbertBasis
import OperatorRidgelet.ToMathlib.TraceClassEigenbasis

/-!
# Spectral powers of a diagonalizable positive operator on a real Hilbert space

Mathlib's continuous functional calculus is available for operators on *complex* Hilbert
spaces only.  For a positive operator `T` on a real Hilbert space `H` that is diagonal in a
Hilbert basis `e`, `T (e i) = μ i • e i` with `0 ≤ μ i ≤ M`, the spectral power `T^a` (`a ≥ 0`)
can nevertheless be written down by hand: it is the bounded operator
`x ↦ ∑ᵢ (μ i)^a ⟪e i, x⟫ e i`, i.e. the multiplication by the bounded sequence `(μ i)^a` in
the coordinates `e.repr : H ≃ₗᵢ ℓ²(ι)`.

* `HilbertBasis.diagonalOp e c`: the multiplication operator by a bounded sequence `c` in the
  coordinates of `e` (`0` if `c` is unbounded), with `‖diagonalOp e c‖ ≤ sup |c|`;
* `HilbertBasis.spectralPower e μ a = diagonalOp e (μ ^ a)`, the spectral power `T^a`:
  `T^a (e i) = (μ i)^a • e i`, `T^1 = T`, `T^a T^b = T^(a+b)`, `(T^{1/2})² = T`, `T^a` is
  positive, `‖T^a‖ ≤ M^a`, and `ran T^a ⊆ (ker T)ᗮ` for `a > 0`;
* basis independence: `T^a v = λ^a v` for every eigenvector `T v = λ v`, in the basis or not
  (`spectralPower_apply_eigenvector`, since eigenvectors of the self-adjoint `T` for distinct
  eigenvalues are orthogonal), hence the spectral powers defined through two eigenbases of `T`
  coincide (`spectralPower_eq_of_eigen`);
* the resolvent bounds of Tikhonov regularization: if `(T + λ) y = λ T^a g` with `λ > 0`,
  `a > 0` and `μ i ≤ 1`, then `‖y‖ ≤ λ^{min(a,1)} ‖g‖` and `⟪T y, y⟫ ≤ (λ^{min(a+1/2,1)} ‖g‖)²`
  (the scalar bound `λ t^a/(t + λ) ≤ λ^{min(a,1)}` on `t ∈ [0,1]`, the weighted AM–GM
  inequality for `a ≤ 1` and `t^a ≤ t` for `a ≥ 1`);
* the polar decomposition fact needed for the source condition of order `1/2`: if
  `T = B* B`, then `ran B* ⊆ ran T^{1/2}` with `‖g₀‖ ≤ ‖g‖` for the preimage `g₀` of `B* g`.

Everything is proved coefficientwise, through `HilbertBasis.repr_apply_apply`, the
diagonal-operator lemmas of `OperatorRidgelet.ToMathlib.DiagonalHilbertBasis` and the `ℓ²` norm
monotonicity `lp.norm_mono`.
-/

open scoped RealInnerProductSpace ENNReal

namespace HilbertBasis

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (e : HilbertBasis ι ℝ H)

/-! ### Two operators diagonal in the same basis with the same eigenvalues agree -/

omit [CompleteSpace H] in
/-- Two bounded operators that are diagonal in a Hilbert basis with the same eigenvalues are
equal. -/
theorem ext_of_eigen {T T' : H →L[ℝ] H} {p : ι → ℝ} (hT : ∀ i, T (e i) = p i • e i)
    (hT' : ∀ i, T' (e i) = p i • e i) : T = T' := by
  ext x
  apply e.repr.injective
  ext i
  rw [e.repr_apply_apply, e.repr_apply_apply, e.inner_map_of_eigen hT, e.inner_map_of_eigen hT']

/-! ### Multiplication operators in the coordinates of a Hilbert basis -/

section Diagonal

omit [CompleteSpace H] in
/-- The pointwise product of an `ℓ²` sequence with a bounded sequence is in `ℓ²`. -/
theorem memℓp_two_mul_of_abs_le {c : ι → ℝ} {C : ℝ} (hc : ∀ i, |c i| ≤ C)
    (f : lp (fun _ : ι => ℝ) 2) : Memℓp (fun i => c i * f i) 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  refine memℓp_gen' (C := C ^ 2 * ‖f‖ ^ 2) fun s => ?_
  have hf := (memℓp_gen_iff' (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp f) s
  have hnorm := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) f
  rw [h2] at hf hnorm ⊢
  simp only [Real.rpow_two, Real.norm_eq_abs, abs_mul] at hf hnorm ⊢
  rw [hnorm]
  calc ∑ i ∈ s, (|c i| * |f i|) ^ 2 ≤ ∑ i ∈ s, C ^ 2 * |f i| ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hc i) 2) (sq_nonneg _)
    _ = C ^ 2 * ∑ i ∈ s, |f i| ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ C ^ 2 * ∑' i, |f i| ^ 2 := mul_le_mul_of_nonneg_left hf (sq_nonneg _)

omit [CompleteSpace H] in
/-- The multiplication by a bounded sequence `c` in the coordinates of `e`, as a linear map. -/
noncomputable def diagonalLinear {c : ι → ℝ} {C : ℝ} (hc : ∀ i, |c i| ≤ C) : H →ₗ[ℝ] H where
  toFun x := e.repr.symm ⟨fun i => c i * e.repr x i, memℓp_two_mul_of_abs_le hc _⟩
  map_add' x y := by
    rw [← map_add]
    congr 1
    ext i
    simp [mul_add]
  map_smul' r x := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    ext i
    simp [mul_left_comm]

omit [CompleteSpace H] in
theorem repr_diagonalLinear_apply {c : ι → ℝ} {C : ℝ} (hc : ∀ i, |c i| ≤ C) (x : H) (i : ι) :
    e.repr (diagonalLinear e hc x) i = c i * e.repr x i := by
  simp [diagonalLinear]

omit [CompleteSpace H] in
/-- `‖diagonalLinear x‖ ≤ C ‖x‖` when `|c i| ≤ C`. -/
theorem norm_diagonalLinear_apply_le {c : ι → ℝ} {C C' : ℝ} (hc : ∀ i, |c i| ≤ C)
    (hc' : ∀ i, |c i| ≤ C') (hC' : 0 ≤ C') (x : H) : ‖diagonalLinear e hc x‖ ≤ C' * ‖x‖ := by
  have h : ‖e.repr (diagonalLinear e hc x)‖ ≤ ‖C' • e.repr x‖ := by
    refine lp.norm_mono two_ne_zero fun i => ?_
    rw [repr_diagonalLinear_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul]
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg hC']
    exact mul_le_mul_of_nonneg_right (hc' i) (abs_nonneg _)
  rwa [LinearIsometryEquiv.norm_map, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs,
    abs_of_nonneg hC'] at h

open scoped Classical in
omit [CompleteSpace H] in
/-- **The multiplication operator** by a sequence `c` in the coordinates of the Hilbert basis
`e`: `x ↦ ∑ᵢ c i ⟪e i, x⟫ e i`, a bounded operator of norm at most `sup |c|` when `c` is bounded,
and `0` otherwise. -/
@[blueprint "def:diagonal-operator"
  (statement := /-- Let $e=(e_i)_{i\in I}$ be a Hilbert basis of the real Hilbert space $H$ and
    $c\colon I\to\R$ a bounded sequence. The \emph{multiplication operator} by $c$ in the
    coordinates of $e$ is the bounded operator $D_c x:=\sum_ic_i\langle e_i,x\rangle e_i$, of
    norm $\|D_c\|\le\sup_i|c_i|$; it is the unique bounded operator with $D_ce_i=c_ie_i$.
    (In Lean, $D_c:=0$ when $c$ is unbounded.) -/)]
noncomputable def diagonalOp (c : ι → ℝ) : H →L[ℝ] H :=
  if h : BddAbove (Set.range fun i => |c i|) then
    (diagonalLinear e fun j => le_ciSup h j).mkContinuous (⨆ i, |c i|)
      (norm_diagonalLinear_apply_le e _ (fun j => le_ciSup h j)
        (Real.iSup_nonneg fun _ => abs_nonneg _))
  else 0

variable {c : ι → ℝ} {C : ℝ}

omit [CompleteSpace H] in
theorem bddAbove_range_abs_of_le (hc : ∀ i, |c i| ≤ C) : BddAbove (Set.range fun i => |c i|) :=
  ⟨C, by rintro _ ⟨i, rfl⟩; exact hc i⟩

omit [CompleteSpace H] in
/-- The coordinates of `diagonalOp e c x`: `⟪e i, D_c x⟫ = c i ⟪e i, x⟫`. -/
theorem repr_diagonalOp_apply (hc : ∀ i, |c i| ≤ C) (x : H) (i : ι) :
    e.repr (diagonalOp e c x) i = c i * e.repr x i := by
  rw [diagonalOp, dif_pos (bddAbove_range_abs_of_le hc), LinearMap.mkContinuous_apply,
    repr_diagonalLinear_apply]

omit [CompleteSpace H] in
theorem inner_diagonalOp_apply (hc : ∀ i, |c i| ≤ C) (x : H) (i : ι) :
    ⟪e i, diagonalOp e c x⟫ = c i * ⟪e i, x⟫ := by
  rw [← e.repr_apply_apply, ← e.repr_apply_apply, repr_diagonalOp_apply e hc]

omit [CompleteSpace H] in
/-- `D_c e i = c i • e i`. -/
theorem diagonalOp_apply_basis (hc : ∀ i, |c i| ≤ C) (i : ι) :
    diagonalOp e c (e i) = c i • e i := by
  classical
  apply e.repr.injective
  ext j
  rw [repr_diagonalOp_apply e hc, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    e.repr_apply_apply]
  by_cases hij : j = i
  · subst hij; rfl
  · rw [orthonormal_iff_ite.mp e.orthonormal, if_neg hij, mul_zero, mul_zero]

omit [CompleteSpace H] in
/-- `‖D_c x‖ ≤ C ‖x‖` when `|c i| ≤ C`. -/
theorem norm_diagonalOp_apply_le (hc : ∀ i, |c i| ≤ C) (hC : 0 ≤ C) (x : H) :
    ‖diagonalOp e c x‖ ≤ C * ‖x‖ := by
  rw [diagonalOp, dif_pos (bddAbove_range_abs_of_le hc), LinearMap.mkContinuous_apply]
  exact norm_diagonalLinear_apply_le e _ hc hC x

omit [CompleteSpace H] in
/-- `‖D_c‖ ≤ C` when `|c i| ≤ C`. -/
theorem norm_diagonalOp_le (hc : ∀ i, |c i| ≤ C) (hC : 0 ≤ C) : ‖diagonalOp e c‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC (norm_diagonalOp_apply_le e hc hC)

end Diagonal

/-! ### Spectral powers -/

section SpectralPower

/-- **The spectral power `T^a`** of the operator `T` diagonal in the Hilbert basis `e` with
eigenvalues `μ`: the multiplication operator by `(μ i)^a` in the coordinates of `e`,
`T^a x = ∑ᵢ (μ i)^a ⟪e i, x⟫ e i`.  (Only `e` and `μ` enter the definition; `T` itself is
`spectralPower e μ 1`, `spectralPower_one`.) -/
@[blueprint "def:spectral-power"
  (statement := /-- Let $T$ be a bounded operator on the real Hilbert space $H$ that is diagonal
    in a Hilbert basis $e=(e_i)_{i\in I}$, $Te_i=\mu_ie_i$ with $0\le\mu_i\le M$. For $a\ge0$
    the \emph{spectral power} $T^a$ is the multiplication operator by $(\mu_i^a)_i$ in the
    coordinates of $e$: $T^ax:=\sum_i\mu_i^a\langle e_i,x\rangle e_i$ (Definition
    \ref{def:diagonal-operator}), with the convention $0^a=0$ for $a>0$. It is the operator
    $f(T)$ of the continuous functional calculus for $f(t)=t^a$ on $[0,M]$. -/)]
noncomputable def spectralPower (μ : ι → ℝ) (a : ℝ) : H →L[ℝ] H :=
  diagonalOp e fun i => μ i ^ a

variable {T : H →L[ℝ] H} {μ : ι → ℝ} {M : ℝ}
  (hT : ∀ i, T (e i) = μ i • e i) (hμ : ∀ i, 0 ≤ μ i) (hM : ∀ i, μ i ≤ M)
include hμ hM

omit [CompleteSpace H] in
theorem abs_rpow_le_of_le {a : ℝ} (ha : 0 ≤ a) (i : ι) : |μ i ^ a| ≤ M ^ a := by
  rw [abs_of_nonneg (Real.rpow_nonneg (hμ i) a)]
  exact Real.rpow_le_rpow (hμ i) (hM i) ha

omit [CompleteSpace H] in
/-- `T^a e i = (μ i)^a • e i`. -/
@[blueprint "lem:spectral-power-basis"
  (statement := /-- $T^ae_i=\mu_i^ae_i$ for every $i$; in particular $T^1=T$,
    $T^aT^b=T^{a+b}$ for $a,b>0$ and $(T^{1/2})^2=T$. -/)]
theorem spectralPower_apply_basis {a : ℝ} (ha : 0 ≤ a) (i : ι) :
    spectralPower e μ a (e i) = μ i ^ a • e i :=
  diagonalOp_apply_basis e (abs_rpow_le_of_le hμ hM ha) i

omit [CompleteSpace H] in
/-- The coordinates of `T^a x`: `⟪e i, T^a x⟫ = (μ i)^a ⟪e i, x⟫`. -/
theorem inner_spectralPower_apply {a : ℝ} (ha : 0 ≤ a) (x : H) (i : ι) :
    ⟪e i, spectralPower e μ a x⟫ = μ i ^ a * ⟪e i, x⟫ :=
  inner_diagonalOp_apply e (abs_rpow_le_of_le hμ hM ha) x i

omit [CompleteSpace H] in
/-- `‖T^a‖ ≤ M^a`. -/
theorem norm_spectralPower_le {a : ℝ} (ha : 0 ≤ a) (hM0 : 0 ≤ M) :
    ‖spectralPower e μ a‖ ≤ M ^ a :=
  norm_diagonalOp_le e (abs_rpow_le_of_le hμ hM ha) (Real.rpow_nonneg hM0 a)

include hT in
omit [CompleteSpace H] in
/-- `T^1 = T`. -/
theorem spectralPower_one : spectralPower e μ 1 = T :=
  ext_of_eigen e (fun i => by rw [spectralPower_apply_basis e hμ hM zero_le_one, Real.rpow_one]) hT

omit [CompleteSpace H] in
/-- `T^a T^b = T^(a+b)` for `a, b > 0`. -/
theorem spectralPower_comp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    spectralPower e μ a ∘L spectralPower e μ b = spectralPower e μ (a + b) :=
  ext_of_eigen e (p := fun i => μ i ^ (a + b))
    (fun i => by
      rw [ContinuousLinearMap.comp_apply, spectralPower_apply_basis e hμ hM hb.le, map_smul,
        spectralPower_apply_basis e hμ hM ha.le, smul_smul,
        Real.rpow_add' (hμ i) (by linarith), mul_comm])
    (fun i => spectralPower_apply_basis e hμ hM (by linarith) i)

include hT in
omit [CompleteSpace H] in
/-- `(T^{1/2})² = T`: the spectral power of order `1/2` is a positive square root of `T`. -/
theorem spectralPower_half_comp_self :
    spectralPower e μ (1 / 2) ∘L spectralPower e μ (1 / 2) = T := by
  rw [spectralPower_comp e hμ hM one_half_pos one_half_pos, add_halves]
  exact spectralPower_one e hT hμ hM

/-- `T^a` is self-adjoint. -/
theorem spectralPower_isSelfAdjoint {a : ℝ} (ha : 0 ≤ a) :
    IsSelfAdjoint (spectralPower e μ a) :=
  e.isSelfAdjoint_of_eigen (spectralPower_apply_basis e hμ hM ha)

/-- `T^a` is a positive operator. -/
@[blueprint "lem:spectral-power-positive"
  (statement := /-- $T^a$ is self-adjoint and positive semidefinite, $\|T^a\|\le M^a$, and
    $\langle T^ax,x\rangle=\sum_i\mu_i^a\langle e_i,x\rangle^2$. -/)]
theorem spectralPower_isPositive {a : ℝ} (ha : 0 ≤ a) : (spectralPower e μ a).IsPositive :=
  ⟨(spectralPower_isSelfAdjoint e hμ hM ha).isSymmetric, fun x => by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real]
    exact e.inner_map_self_nonneg_of_eigen (spectralPower_apply_basis e hμ hM ha)
      (fun i => Real.rpow_nonneg (hμ i) a) x⟩

include hT in
omit [CompleteSpace H] in
/-- **Moore–Penrose fact:** `ran T^a ⊆ (ker T)ᗮ` for `a > 0`.  (Coefficientwise: if `T v = 0`
then `μ i ⟪e i, v⟫ = 0` for every `i`, so either `⟪e i, v⟫ = 0` or `μ i = 0`, and then
`(μ i)^a = 0`.) -/
@[blueprint "lem:spectral-power-range"
  (statement := /-- For $a>0$, $\ran T^a\subseteq(\ker T)^\perp=\overline{\ran T}$: if $Tv=0$
    then $\mu_i\langle e_i,v\rangle=0$ for every $i$, so each term of
    $\langle v,T^ag\rangle=\sum_i\mu_i^a\langle v,e_i\rangle\langle e_i,g\rangle$ vanishes
    ($0^a=0$). -/)]
theorem spectralPower_mem_orthogonal_ker {a : ℝ} (ha : 0 < a) (g : H) :
    spectralPower e μ a g ∈ (LinearMap.ker (T : H →ₗ[ℝ] H))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro v hv
  have hv' : T v = 0 := hv
  rw [← e.tsum_inner_mul_inner v (spectralPower e μ a g)]
  refine (tsum_congr fun i => ?_).trans tsum_zero
  rw [inner_spectralPower_apply e hμ hM ha.le]
  have h0 : μ i * ⟪e i, v⟫ = 0 := by rw [← e.inner_map_of_eigen hT, hv', inner_zero_right]
  rcases mul_eq_zero.mp h0 with h | h
  · rw [h, Real.zero_rpow ha.ne', zero_mul, mul_zero]
  · rw [real_inner_comm (e i) v, h, zero_mul]

end SpectralPower

/-! ### Basis independence: `T^a` on an arbitrary eigenvector of `T` -/

section BasisIndependence

variable {T : H →L[ℝ] H} {μ : ι → ℝ} {M : ℝ}
  (hT : ∀ i, T (e i) = μ i • e i) (hμ : ∀ i, 0 ≤ μ i) (hM : ∀ i, μ i ≤ M)

/-- Eigenvectors of a self-adjoint operator for distinct eigenvalues are orthogonal. -/
theorem inner_eq_zero_of_eigen_ne (hTsa : IsSelfAdjoint T) {v w : H} {lam lam' : ℝ}
    (hv : T v = lam • v) (hw : T w = lam' • w) (hne : lam ≠ lam') : ⟪v, w⟫ = 0 := by
  have hsym : ⟪T v, w⟫ = ⟪v, T w⟫ := hTsa.isSymmetric v w
  rw [hv, hw, real_inner_smul_left, real_inner_smul_right] at hsym
  have h : (lam - lam') * ⟪v, w⟫ = 0 := by linear_combination hsym
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)

include hT hμ hM in
/-- **`T^a` on an eigenvector of `T`.** If `T v = λ v`, then `T^a v = λ^a v`, whether or not
`v` belongs to the basis `e` used to define `T^a`: in the coordinates of `e`,
`⟪e i, T^a v⟫ = μ_i^a ⟪e i, v⟫`, and `⟪e i, v⟫ = 0` unless `μ_i = λ` (eigenvectors of the
self-adjoint `T` for distinct eigenvalues are orthogonal). -/
@[blueprint "lem:spectral-power-eigenvector"
  (statement := /-- Let $T$ be diagonal in the Hilbert basis $e$ with eigenvalues
    $0\le\mu_i\le M$, and $a\ge0$. If $Tv=\lambda v$, then $T^av=\lambda^av$. (Coordinatewise:
    $\langle e_i,T^av\rangle=\mu_i^a\langle e_i,v\rangle$ and $\langle e_i,v\rangle=0$ unless
    $\mu_i=\lambda$, since eigenvectors of the self-adjoint $T$ for distinct eigenvalues are
    orthogonal.) -/)]
theorem spectralPower_apply_eigenvector {a : ℝ} (ha : 0 ≤ a) {v : H} {lam : ℝ}
    (hv : T v = lam • v) : spectralPower e μ a v = lam ^ a • v := by
  apply e.repr.injective
  ext i
  rw [e.repr_apply_apply, e.repr_apply_apply, inner_spectralPower_apply e hμ hM ha,
    real_inner_smul_right]
  by_cases h : μ i = lam
  · rw [h]
  · rw [inner_eq_zero_of_eigen_ne (e.isSelfAdjoint_of_eigen hT) (hT i) hv h, mul_zero, mul_zero]

include hT hμ hM in
/-- **Basis independence of the spectral power.** If `T` is diagonal in two Hilbert bases `e`
and `e'` (with eigenvalues `μ`, resp. `μ'`), then the spectral powers defined through `e` and
through `e'` coincide: both map `e' j` to `(μ' j)^a • e' j`
(`spectralPower_apply_eigenvector`), and an operator is determined by its values on a Hilbert
basis. -/
@[blueprint "lem:spectral-power-basis-independent"
  (statement := /-- Let $T$ be diagonal in two Hilbert bases $e=(e_i)_{i\in I}$ and
    $e'=(e'_j)_{j\in J}$ of $H$, $Te_i=\mu_ie_i$ with $0\le\mu_i\le M$ and $Te'_j=\mu'_je'_j$.
    Then for every $a\ge0$ the spectral powers of Definition~\ref{def:spectral-power} defined
    through $e$ and through $e'$ coincide: by Lemma~\ref{lem:spectral-power-eigenvector} both
    map $e'_j$ to $\mu_j'{}^ae'_j$, and a bounded operator is determined by its values on a
    Hilbert basis. -/)]
theorem spectralPower_eq_of_eigen {ι' : Type*} (e' : HilbertBasis ι' ℝ H) {μ' : ι' → ℝ}
    (hT' : ∀ j, T (e' j) = μ' j • e' j) {a : ℝ} (ha : 0 ≤ a) :
    spectralPower e μ a = spectralPower e' μ' a := by
  /-- The eigenvalues along `e'` are `μ'_j = ⟪T e'_j, e'_j⟫ ∈ [0, ‖T‖]`. -/
  have hμ'eq : ∀ j, μ' j = ⟪T (e' j), e' j⟫ := fun j => by
    rw [hT', real_inner_smul_left, real_inner_self_eq_norm_sq, e'.orthonormal.1 j]
    ring
  have hμ' : ∀ j, 0 ≤ μ' j := fun j => by
    rw [hμ'eq]
    exact e.inner_map_self_nonneg_of_eigen hT hμ _
  have hM' : ∀ j, μ' j ≤ ‖T‖ := fun j => by
    rw [hμ'eq]
    calc ⟪T (e' j), e' j⟫ ≤ ‖T (e' j)‖ * ‖e' j‖ := real_inner_le_norm _ _
      _ ≤ ‖T‖ * ‖e' j‖ * ‖e' j‖ :=
          mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _)
      _ = ‖T‖ := by rw [e'.orthonormal.1 j]; ring
  exact ext_of_eigen e' (fun j => spectralPower_apply_eigenvector e hT hμ hM ha (hT' j))
    (fun j => spectralPower_apply_basis e' hμ' hM' ha j)

end BasisIndependence

/-! ### The resolvent bounds of Tikhonov regularization -/

section Resolvent

/-- The scalar bound `λ t^a/(t + λ) ≤ λ^{min(a,1)}` for `t ∈ [0,1]`, `λ > 0`, `a > 0`: for
`a ≤ 1` the weighted AM–GM inequality `λ^{1−a} t^a ≤ (1−a)λ + a t ≤ λ + t`, for `a ≥ 1` the bound
`t^a ≤ t` on `[0,1]`. -/
@[blueprint "lem:resolvent-scalar-bound"
  (statement := /-- For $\lambda>0$, $a>0$ and $t\in[0,1]$,
    $\frac{\lambda t^a}{t+\lambda}\le\lambda^{\min(a,1)}$. For $0<a\le1$ the weighted
    arithmetic--geometric mean inequality $\lambda^{1-a}t^a\le(1-a)\lambda+at\le\lambda+t$
    gives $\frac{\lambda t^a}{t+\lambda}=\lambda^a\frac{\lambda^{1-a}t^a}{t+\lambda}\le\lambda^a$;
    for $a>1$, $t^a\le t$ on $[0,1]$ gives
    $\frac{\lambda t^a}{t+\lambda}\le\frac{\lambda t}{t+\lambda}\le\lambda$. -/)]
theorem resolvent_scalar_le {lam a t : ℝ} (hlam : 0 < lam) (ha : 0 < a) (ht : 0 ≤ t)
    (ht1 : t ≤ 1) : lam * t ^ a / (t + lam) ≤ lam ^ min a 1 := by
  have hpos : 0 < t + lam := by linarith
  rw [div_le_iff₀ hpos]
  rcases le_or_gt a 1 with h | h
  · rw [min_eq_left h]
    have hamgm := Real.geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ 1 - a) ha.le hlam.le
      ht (by ring)
    have hsplit : lam * t ^ a = lam ^ a * (lam ^ (1 - a) * t ^ a) := by
      rw [← mul_assoc, ← Real.rpow_add hlam]
      simp
    calc lam * t ^ a = lam ^ a * (lam ^ (1 - a) * t ^ a) := hsplit
      _ ≤ lam ^ a * ((1 - a) * lam + a * t) :=
          mul_le_mul_of_nonneg_left hamgm (Real.rpow_nonneg hlam.le _)
      _ ≤ lam ^ a * (t + lam) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hlam.le _)
          nlinarith [mul_nonneg (sub_nonneg.2 h) ht, mul_nonneg ha.le hlam.le]
  · rw [min_eq_right h.le, Real.rpow_one]
    have hta : t ^ a ≤ t := by
      have := Real.rpow_le_rpow_of_exponent_ge' ht ht1 zero_le_one h.le
      rwa [Real.rpow_one] at this
    calc lam * t ^ a ≤ lam * t := mul_le_mul_of_nonneg_left hta hlam.le
      _ ≤ lam * (t + lam) := by nlinarith

variable {T : H →L[ℝ] H} {μ : ι → ℝ}
  (hT : ∀ i, T (e i) = μ i • e i) (hμ : ∀ i, 0 ≤ μ i) (hμ1 : ∀ i, μ i ≤ 1)
  {lam a : ℝ} (hlam : 0 < lam) (ha : 0 < a) {y g : H}
  (hy : T y + lam • y = lam • spectralPower e μ a g)
include hT hμ hμ1 hlam ha hy

omit [CompleteSpace H] in
/-- The coefficients of the solution `y` of `(T + λ) y = λ T^a g`:
`⟪e i, y⟫ = λ (μ i)^a/(μ i + λ) ⟪e i, g⟫`. -/
theorem inner_eq_of_resolvent_eq (i : ι) :
    ⟪e i, y⟫ = lam * μ i ^ a / (μ i + lam) * ⟪e i, g⟫ := by
  have h := congrArg (fun v => ⟪e i, v⟫) hy
  simp only [inner_add_right, real_inner_smul_right, e.inner_map_of_eigen hT,
    inner_spectralPower_apply e hμ hμ1 ha.le] at h
  have hpos : μ i + lam ≠ 0 := by linarith [hμ i]
  rw [div_mul_eq_mul_div, eq_div_iff hpos]
  linear_combination h

omit [CompleteSpace H] in
/-- **Tikhonov resolvent bound.** If `(T + λ) y = λ T^a g` with `λ > 0`, `a > 0` and
`0 ≤ μ i ≤ 1`, then `‖y‖ ≤ λ^{min(a,1)} ‖g‖`. -/
@[blueprint "lem:resolvent-bound"
  (statement := /-- Let $T$ be diagonal in $e$ with eigenvalues $0\le\mu_i\le1$, $\lambda>0$,
    $a>0$ and $(T+\lambda)y=\lambda T^ag$, i.e.\ $y=\lambda(T+\lambda)^{-1}T^ag$. Then
    $\|y\|\le\lambda^{\min(a,1)}\|g\|$ and
    $\langle Ty,y\rangle\le\bigl(\lambda^{\min(a+1/2,1)}\|g\|\bigr)^2$.
    (Coefficientwise $\langle e_i,y\rangle=\frac{\lambda\mu_i^a}{\mu_i+\lambda}\langle e_i,g\rangle$
    and $\mu_i\langle e_i,y\rangle^2=\bigl(\frac{\lambda\mu_i^{a+1/2}}{\mu_i+\lambda}\bigr)^2
    \langle e_i,g\rangle^2$; apply Lemma~\ref{lem:resolvent-scalar-bound} and Parseval.) -/)]
theorem norm_le_of_resolvent_eq : ‖y‖ ≤ lam ^ min a 1 * ‖g‖ := by
  have hpow : 0 ≤ lam ^ min a 1 := Real.rpow_nonneg hlam.le _
  have h : ‖e.repr y‖ ≤ ‖(lam ^ min a 1) • e.repr g‖ := by
    refine lp.norm_mono two_ne_zero fun i => ?_
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, e.repr_apply_apply, e.repr_apply_apply,
      inner_eq_of_resolvent_eq e hT hμ hμ1 hlam ha hy, norm_mul, norm_mul]
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg hpow,
      abs_of_nonneg (div_nonneg (mul_nonneg hlam.le (Real.rpow_nonneg (hμ i) a))
        (by linarith [hμ i]))]
    exact mul_le_mul_of_nonneg_right (resolvent_scalar_le hlam ha (hμ i) (hμ1 i)) (abs_nonneg _)
  rwa [LinearIsometryEquiv.norm_map, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs,
    abs_of_nonneg hpow] at h

omit [CompleteSpace H] in
/-- **Tikhonov resolvent bound for the residual.** If `(T + λ) y = λ T^a g` as above, then
`⟪T y, y⟫ ≤ (λ^{min(a+1/2,1)} ‖g‖)²`. -/
theorem inner_map_le_of_resolvent_eq :
    ⟪T y, y⟫ ≤ (lam ^ min (a + 1 / 2) 1 * ‖g‖) ^ 2 := by
  set m := lam ^ min (a + 1 / 2) 1 with hm
  have h1 := ContinuousLinearMap.hasSum_inner_map_self_of_eigen e μ hT y
  have h2 : HasSum (fun i => m ^ 2 * ⟪e i, g⟫ ^ 2) (m ^ 2 * ‖g‖ ^ 2) := by
    have h := (e.hasSum_inner_mul_inner g g).mul_left (m ^ 2)
    rw [real_inner_self_eq_norm_sq] at h
    refine h.congr_fun fun i => ?_
    rw [real_inner_comm (e i) g]
    ring
  rw [mul_pow]
  refine hasSum_le (fun i => ?_) h1 h2
  rw [inner_eq_of_resolvent_eq e hT hμ hμ1 hlam ha hy, mul_pow, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have key : μ i * (lam * μ i ^ a / (μ i + lam)) ^ 2 =
      (lam * μ i ^ (a + 1 / 2) / (μ i + lam)) ^ 2 := by
    have hsq : μ i ^ (a + 1 / 2) = μ i ^ a * μ i ^ (1 / 2 : ℝ) :=
      Real.rpow_add' (hμ i) (by linarith)
    have hhalf : (μ i ^ (1 / 2 : ℝ)) ^ 2 = μ i := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (hμ i)]
    rw [hsq, div_pow, div_pow, mul_pow, mul_pow, mul_pow, hhalf]
    ring
  rw [key, hm]
  exact pow_le_pow_left₀
    (div_nonneg (mul_nonneg hlam.le (Real.rpow_nonneg (hμ i) _)) (by linarith [hμ i]))
    (resolvent_scalar_le hlam (by linarith) (hμ i) (hμ1 i)) 2

end Resolvent

/-! ### The polar decomposition fact `ran B* ⊆ ran (B* B)^{1/2}` -/

section Polar

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable {B : H →L[ℝ] F} {μ : ι → ℝ} {M : ℝ}
  (hB : ∀ i, ContinuousLinearMap.adjoint B (B (e i)) = μ i • e i) (hμ : ∀ i, 0 ≤ μ i)
  (hM : ∀ i, μ i ≤ M)
include hB

open scoped Classical in
/-- `⟪B e_i, B e_j⟫ = μ i δ_ij` when `B* B e_i = μ i e_i`. -/
theorem inner_map_map_eq_ite (i j : ι) : ⟪B (e i), B (e j)⟫ = if i = j then μ i else 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_left, hB, real_inner_smul_left,
    orthonormal_iff_ite.mp e.orthonormal]
  split_ifs <;> simp

/-- `‖B e_i‖² = μ i`. -/
theorem norm_map_sq_eq (i : ι) : ‖B (e i)‖ ^ 2 = μ i := by
  rw [← real_inner_self_eq_norm_sq, inner_map_map_eq_ite e hB, if_pos rfl]

include hμ in
open scoped Classical in
/-- The normalized images `(μ i)^{-1/2} B e_i`, `μ i ≠ 0`, form an orthonormal family. -/
theorem orthonormal_normalized_map :
    Orthonormal ℝ fun i : {i : ι // μ i ≠ 0} => (μ i.1 ^ (1 / 2 : ℝ))⁻¹ • B (e i.1) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [real_inner_smul_left, real_inner_smul_right, inner_map_map_eq_ite e hB]
  by_cases h : i = j
  · subst h
    have hpos : 0 < μ i.1 := lt_of_le_of_ne (hμ i.1) (Ne.symm i.2)
    have hsq : μ i.1 ^ (1 / 2 : ℝ) * μ i.1 ^ (1 / 2 : ℝ) = μ i.1 := by
      rw [← Real.rpow_add hpos]; norm_num
    have hne : μ i.1 ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
    simp only [if_true]
    field_simp
    linarith [hsq]
  · have h' : i.1 ≠ j.1 := fun h' => h (Subtype.ext h')
    simp [h, h']

include hμ hM in
open scoped Classical in
/-- **Polar decomposition fact.** If `T = B* B` is diagonal in `e` with eigenvalues `μ`, then
every `B* g` lies in the range of `T^{1/2}`, with a preimage `g₀` of norm at most `‖g‖`
(`g₀ = ∑_{μ i ≠ 0} (μ i)^{-1/2} ⟪B e_i, g⟫ e_i`, bounded by Bessel's inequality for the
orthonormal family `(μ i)^{-1/2} B e_i`). -/
@[blueprint "lem:spectral-power-half-range"
  (statement := /-- Let $T=B^*B$ be diagonal in $e$ with eigenvalues $\mu_i\in[0,M]$. Then
    $\ran B^*\subseteq\ran T^{1/2}$: for $g$ in the target space of $B$,
    $g_0:=\sum_{\mu_i\ne0}\mu_i^{-1/2}\langle Be_i,g\rangle e_i$ satisfies
    $T^{1/2}g_0=B^*g$ and $\|g_0\|\le\|g\|$ (Bessel's inequality for the orthonormal family
    $(\mu_i^{-1/2}Be_i)_{\mu_i\ne0}$; $Be_i=0$ when $\mu_i=\|Be_i\|^2=0$). -/)]
theorem exists_spectralPower_half_eq_adjoint (g : F) :
    ∃ g₀ : H, ‖g₀‖ ≤ ‖g‖ ∧ spectralPower e μ (1 / 2) g₀ = ContinuousLinearMap.adjoint B g := by
  set c : ι → ℝ := fun i => if μ i = 0 then 0 else (μ i ^ (1 / 2 : ℝ))⁻¹ * ⟪B (e i), g⟫ with hc
  set v : {i : ι // μ i ≠ 0} → F := fun i => (μ i.1 ^ (1 / 2 : ℝ))⁻¹ • B (e i.1) with hv
  have hv' : Orthonormal ℝ v := orthonormal_normalized_map e hB hμ
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  /-- Bessel: `∑_{i ∈ s} c_i² ≤ ‖g‖²` for every finite `s`. -/
  have hsum : ∀ s : Finset ι, ∑ i ∈ s, c i ^ 2 ≤ ‖g‖ ^ 2 := by
    intro s
    have hb := hv'.sum_inner_products_le (s := s.subtype fun i => μ i ≠ 0) g
    simp only [Real.norm_eq_abs, sq_abs] at hb
    refine le_trans (le_of_eq ?_) hb
    calc ∑ i ∈ s, c i ^ 2
        = ∑ i ∈ s.filter (fun i => μ i ≠ 0), ((μ i ^ (1 / 2 : ℝ))⁻¹ * ⟪B (e i), g⟫) ^ 2 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : μ i = 0
          · simp [hc, h]
          · simp [hc, h]
      _ = ∑ j ∈ s.subtype (fun i => μ i ≠ 0), ((μ j.1 ^ (1 / 2 : ℝ))⁻¹ * ⟪B (e j.1), g⟫) ^ 2 :=
          (Finset.sum_subtype_eq_sum_filter
            (fun i => ((μ i ^ (1 / 2 : ℝ))⁻¹ * ⟪B (e i), g⟫) ^ 2)).symm
      _ = ∑ j ∈ s.subtype (fun i => μ i ≠ 0), ⟪v j, g⟫ ^ 2 :=
          Finset.sum_congr rfl fun j _ => by simp only [hv, real_inner_smul_left]
  have hmem : Memℓp c 2 := by
    refine memℓp_gen' (C := ‖g‖ ^ 2) fun s => ?_
    simpa [h2, Real.rpow_two, sq_abs] using hsum s
  set g₀ : H := e.repr.symm ⟨c, hmem⟩ with hg₀
  have hrepr : ∀ i, ⟪e i, g₀⟫ = c i := fun i => by
    rw [← e.repr_apply_apply, hg₀, LinearIsometryEquiv.apply_symm_apply]
  refine ⟨g₀, ?_, ?_⟩
  · rw [hg₀, LinearIsometryEquiv.norm_map]
    refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg g) fun s => ?_
    simpa [h2, Real.rpow_two, sq_abs] using hsum s
  · apply e.repr.injective
    ext i
    rw [e.repr_apply_apply, e.repr_apply_apply, inner_spectralPower_apply e hμ hM (by norm_num),
      hrepr, ContinuousLinearMap.adjoint_inner_right]
    by_cases h : μ i = 0
    · have hB0 : B (e i) = 0 := by
        rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_map_sq_eq e hB, h]
      simp [hc, h, hB0]
    · have hpos : 0 < μ i := lt_of_le_of_ne (hμ i) (Ne.symm h)
      have hne : μ i ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
      simp only [hc, h, if_false]
      field_simp

end Polar

end HilbertBasis
