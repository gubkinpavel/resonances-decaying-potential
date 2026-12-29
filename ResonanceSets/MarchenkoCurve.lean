module

public import ResonanceSets.MarchenkoODE

/-!
# The curve of multipliers and estimates of the potential

For `ψ = O(|k'|^{-5})` on the line `Im k' = Y` the functions `(1+u²) (2ik')^j ψ(u) e^{2ik'x}`,
`j ≤ 3`, form a differentiable curve of bounded functions. If `s = S e^{-2Yx}` is small, where `S` is
the constant in the bound for `ψ`, then `|V(x)| ≤ 16π s`; the constant does not depend on `Y`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set
open scoped BoundedContinuousFunction

namespace ResonanceSets

theorem norm_exp_sub_one_le' (w : ℂ) : ‖cexp w - 1‖ ≤ ‖w‖ * Real.exp |w.re| := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun t : ℝ => cexp (t * w))
    (f' := fun t => cexp (t * w) * w) (C := ‖w‖ * Real.exp |w.re|) (fun t _ => by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * w) (1 * w) t :=
        ofRealCLM.hasDerivAt.mul_const w
      simpa using h1.cexp.hasDerivWithinAt) fun t ht => by
      rw [norm_mul, mul_comm, Complex.norm_exp, re_ofReal_mul]
      gcongr
      calc t * w.re ≤ |t * w.re| := le_abs_self _
        _ = t * |w.re| := by rw [abs_mul, abs_of_nonneg ht.1]
        _ ≤ 1 * |w.re| := by gcongr; exact ht.2.le
        _ = _ := one_mul _
  simpa using h

theorem norm_exp_sub_sub_le (w : ℂ) : ‖cexp w - 1 - w‖ ≤ ‖w‖ ^ 2 * Real.exp |w.re| := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun t : ℝ => cexp (t * w) - t * w)
    (f' := fun t => cexp (t * w) * w - w) (C := ‖w‖ ^ 2 * Real.exp |w.re|) (fun t _ => by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * w) (1 * w) t :=
        ofRealCLM.hasDerivAt.mul_const w
      simpa using (h1.cexp.fun_sub h1).hasDerivWithinAt) fun t ht => by
      have h2 := norm_exp_sub_one_le' (t * w)
      rw [show cexp (t * w) * w - w = (cexp (t * w) - 1) * w by ring, norm_mul]
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1, re_ofReal_mul, abs_mul,
        abs_of_nonneg ht.1] at h2
      calc _ ≤ t * ‖w‖ * Real.exp (t * |w.re|) * ‖w‖ := by gcongr
        _ ≤ 1 * ‖w‖ * Real.exp (1 * |w.re|) * ‖w‖ := by gcongr <;> exact ht.2.le
        _ = _ := by rw [one_mul, one_mul]; ring
  have e : cexp w - 1 - w = (cexp ((1 : ℝ) * w) - (1 : ℝ) * w) - (cexp ((0 : ℝ) * w) - (0 : ℝ) * w) := by
    simp; ring
  rw [e]; exact h

/-- `ψ` is continuous and `|ψ(u)| ≤ S (1+|k'|)^{-5}` on the line `Im k' = Y`. -/
structure PsiB (Y S : ℝ) (ψ : ℝ → ℂ) : Prop where
  cont : Continuous ψ
  bound : ∀ u, ‖ψ u‖ ≤ S * ((1 + ‖ln Y u‖) ^ 5)⁻¹

variable {Y S : ℝ} {ψ : ℝ → ℂ}

theorem PsiB.nonneg (h : PsiB Y S ψ) : 0 ≤ S :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h.bound 0)) (by positivity)

/-- The function `(1+u²) (2ik')^j ψ(u) e^{2ik'x}`. -/
def pc (Y : ℝ) (ψ : ℝ → ℂ) (j : ℕ) (x u : ℝ) : ℂ :=
  ((1 + u ^ 2 : ℝ) : ℂ) * (2 * I * ln Y u) ^ j * ψ u * cexp (2 * I * ln Y u * x)

theorem norm_exp_ln (Y u x : ℝ) : ‖cexp (2 * I * ln Y u * x)‖ = Real.exp (-2 * Y * x) := by
  rw [Complex.norm_exp]; simp [ln]

theorem norm_two_I_ln (Y u : ℝ) : ‖2 * I * ln Y u‖ = 2 * ‖ln Y u‖ := by simp

theorem norm_pc_le (h : PsiB Y S ψ) {j : ℕ} {i : ℕ} (hj : j + i ≤ 3) (x u : ℝ) :
    ‖pc Y ψ j x u‖ * (2 * ‖ln Y u‖) ^ i ≤ 2 ^ (j + i) * (S * Real.exp (-2 * Y * x)) := by
  set n := ‖ln Y u‖
  have hn : 0 ≤ n := norm_nonneg _
  have hS := h.nonneg
  have h1 : 1 + u ^ 2 ≤ (1 + n) ^ 2 := by
    have := abs_le_norm_ln Y u
    nlinarith [sq_abs u, abs_nonneg u]
  rw [pc, norm_mul, norm_mul, norm_mul, norm_exp_ln, norm_pow, norm_two_I_ln, norm_real,
    Real.norm_of_nonneg (by positivity)]
  calc (1 + u ^ 2) * (2 * n) ^ j * ‖ψ u‖ * Real.exp (-2 * Y * x) * (2 * n) ^ i
      ≤ (1 + n) ^ 2 * (2 * n) ^ j * (S * ((1 + n) ^ 5)⁻¹) * Real.exp (-2 * Y * x) * (2 * n) ^ i := by
        gcongr; exact h.bound u
    _ = 2 ^ (j + i) * (S * Real.exp (-2 * Y * x)) * (((1 + n) ^ 3)⁻¹ * n ^ (j + i)) := by
        rw [pow_add, pow_add, mul_pow, mul_pow]; field_simp
    _ ≤ 2 ^ (j + i) * (S * Real.exp (-2 * Y * x)) * 1 := by
        gcongr
        rw [inv_mul_le_iff₀ (by positivity), mul_one]
        calc n ^ (j + i) ≤ (1 + n) ^ (j + i) := by gcongr; linarith
          _ ≤ (1 + n) ^ 3 := by gcongr; linarith
    _ = _ := mul_one _

theorem continuous_pc (h : PsiB Y S ψ) (j : ℕ) (x : ℝ) : Continuous (pc Y ψ j x) := by
  have h1 := h.cont
  have h2 := continuous_ln Y
  unfold pc; fun_prop

/-- `pc` as an element of the space of bounded continuous functions. -/
def Pc (h : PsiB Y S ψ) (j : ℕ) (hj : j ≤ 3) (x : ℝ) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (pc Y ψ j x) (continuous_pc h j x)
    (2 ^ j * (S * Real.exp (-2 * Y * x))) fun u => by simpa using norm_pc_le h (i := 0) hj x u

theorem Pc_apply (h : PsiB Y S ψ) (j : ℕ) (hj : j ≤ 3) (x u : ℝ) : Pc h j hj x u = pc Y ψ j x u :=
  rfl

theorem norm_Pc_le (h : PsiB Y S ψ) (j : ℕ) (hj : j ≤ 3) (x : ℝ) :
    ‖Pc h j hj x‖ ≤ 2 ^ j * (S * Real.exp (-2 * Y * x)) := by
  have := h.nonneg
  exact (BoundedContinuousFunction.norm_le (by positivity)).2 fun u => by
    rw [Pc_apply]; simpa using norm_pc_le h (i := 0) hj x u

theorem hasDerivAt_Pc (h : PsiB Y S ψ) (j : ℕ) (hj : j ≤ 1) (x : ℝ) :
    HasDerivAt (Pc h j (by omega)) (Pc h (j + 1) (by omega) x) x := by
  have hS := h.nonneg
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  set M := 2 ^ (j + 2) * (S * Real.exp (-2 * Y * x)) * Real.exp (2 * |Y|)
  have hb : ∀ t : ℝ, |t| ≤ 1 →
      ‖Pc h j (by omega) (x + t) - Pc h j (by omega) x - t • Pc h (j + 1) (by omega) x‖ ≤
        M * |t| ^ 2 := by
    intro t ht
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun u => ?_
    set v := 2 * I * ln Y u * t
    have e : (Pc h j (by omega) (x + t) - Pc h j (by omega) x -
        t • Pc h (j + 1) (by omega) x) u = pc Y ψ j x u * (cexp v - 1 - v) := by
      have e1 : cexp (2 * I * ln Y u * ((x + t : ℝ) : ℂ)) = cexp (2 * I * ln Y u * x) * cexp v := by
        rw [← Complex.exp_add]; congr 1; simp only [v]; push_cast; ring
      simp only [sub_apply, smul_apply, Pc_apply, pc, e1, real_smul, v, pow_succ]
      ring
    have h1 := norm_exp_sub_sub_le v
    have h2 : ‖v‖ = 2 * ‖ln Y u‖ * |t| := by
      simp only [v]; rw [norm_mul, norm_two_I_ln, norm_real, Real.norm_eq_abs]
    have h3 : |v.re| ≤ 2 * |Y| := by
      have : v.re = -2 * Y * t := by simp [v, ln]
      rw [this, abs_mul, abs_mul]
      calc |(-2 : ℝ)| * |Y| * |t| ≤ |(-2 : ℝ)| * |Y| * 1 := by gcongr
        _ = _ := by norm_num
    rw [e, norm_mul]
    calc _ ≤ ‖pc Y ψ j x u‖ * ((2 * ‖ln Y u‖ * |t|) ^ 2 * Real.exp (2 * |Y|)) := by
          rw [← h2]
          exact mul_le_mul_of_nonneg_left (h1.trans (by gcongr)) (norm_nonneg _)
      _ = ‖pc Y ψ j x u‖ * (2 * ‖ln Y u‖) ^ 2 * |t| ^ 2 * Real.exp (2 * |Y|) := by ring
      _ ≤ 2 ^ (j + 2) * (S * Real.exp (-2 * Y * x)) * |t| ^ 2 * Real.exp (2 * |Y|) := by
          gcongr ?_ * _ * _; exact norm_pc_le h (by omega : j + 2 ≤ 3) x u
      _ = _ := by simp only [M]; ring
  have h2 : (fun t : ℝ => Pc h j (by omega) (x + t) - Pc h j (by omega) x -
      t • Pc h (j + 1) (by omega) x) =O[𝓝 0] fun t : ℝ => t ^ 2 := by
    refine Asymptotics.IsBigO.of_bound M ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with t ht
    rw [norm_pow, Real.norm_eq_abs]
    exact hb t (by simpa using ht)
  exact h2.trans_isLittleO (by
    simpa using (Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (m := 1) (n := 2) one_lt_two))

variable [hY : Fact (0 < Y)]

/-- The curve of multipliers defined by `ψ`. -/
def mkCurve (h : PsiB Y S ψ)
    (hu : ∀ x, IsUnit (1 - (Tm (Pc h 0 (by omega) x) : (KY Y →ᵇ ℂ) →L[ℂ] (KY Y →ᵇ ℂ)))) :
    Curve Y where
  φ0 := Pc h 0 (by omega)
  φ1 := Pc h 1 (by omega)
  φ2 := Pc h 2 (by omega)
  d0 := hasDerivAt_Pc h 0 (by omega)
  d1 := hasDerivAt_Pc h 1 (by omega)
  m1 x u := by simp only [Pc_apply, pc]; ring
  m2 x u := by simp only [Pc_apply, pc]; ring
  unit := hu

section estimates

variable (h : PsiB Y S ψ)
  (hu : ∀ x, IsUnit (1 - (Tm (Pc h 0 (by omega) x) : (KY Y →ᵇ ℂ) →L[ℂ] (KY Y →ᵇ ℂ))))

theorem norm_Tm_Pc_le (hY1 : 1 ≤ Y) (φ : ℝ →ᵇ ℂ) (g : KY Y →ᵇ ℂ) :
    ‖Tm φ g‖ ≤ 2 * ‖φ‖ * ‖g‖ := by
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  gcongr
  refine (norm_Tm_le φ).trans ?_
  gcongr
  calc (2 * Y)⁻¹ * Real.pi ≤ (2 * 1)⁻¹ * 4 := by gcongr; exact Real.pi_le_four
    _ = 2 := by norm_num

theorem norm_pairL_le (κ : ℝ → ℂ) (hκ : Continuous κ) (M : ℝ) (hM : ∀ u, ‖κ u‖ ≤ M) (φ : ℝ →ᵇ ℂ)
    (g : KY Y →ᵇ ℂ) : ‖pairL κ hκ M hM φ g‖ ≤ M * Real.pi * ‖φ‖ * ‖g‖ := norm_pairInt_le hM φ g

theorem norm_φ0_le (x : ℝ) : ‖(mkCurve h hu).φ0 x‖ ≤ S * Real.exp (-2 * Y * x) :=
  (norm_Pc_le h 0 (by omega) x).trans_eq (by ring)

theorem norm_φ1_le (x : ℝ) : ‖(mkCurve h hu).φ1 x‖ ≤ 2 * (S * Real.exp (-2 * Y * x)) :=
  (norm_Pc_le h 1 (by omega) x).trans_eq (by ring)

/-- Bounds for the solution when `s = S e^{-2Yx}` is small. -/
theorem norm_a_le (hY1 : 1 ≤ Y) {x : ℝ} (hs : S * Real.exp (-2 * Y * x) ≤ 1 / 4) :
    ‖(mkCurve h hu).a x‖ ≤ 2 ∧ ‖(mkCurve h hu).a1 x‖ ≤ 16 * (S * Real.exp (-2 * Y * x)) := by
  set C := mkCurve h hu
  set s := S * Real.exp (-2 * Y * x)
  have hs0 : 0 ≤ s := mul_nonneg h.nonneg (Real.exp_pos _).le
  have h0 : ‖C.φ0 x‖ ≤ s := norm_φ0_le h hu x
  have h1 : ‖C.φ1 x‖ ≤ 2 * s := norm_φ1_le h hu x
  have n1 : ‖(1 : KY Y →ᵇ ℂ)‖ ≤ 1 :=
    (BoundedContinuousFunction.norm_le zero_le_one).2 fun z => by rw [one_XY]; simp
  have ha : ‖C.a x‖ ≤ 2 := by
    have e := congrArg norm (C.a_eq x)
    have e1 : ‖C.a x‖ ≤ 1 + 2 * s * ‖C.a x‖ := by
      calc ‖C.a x‖ = _ := e
        _ ≤ ‖(1 : KY Y →ᵇ ℂ)‖ + ‖Tm (C.φ0 x) (C.a x)‖ := norm_add_le _ _
        _ ≤ 1 + 2 * ‖C.φ0 x‖ * ‖C.a x‖ := add_le_add n1 (norm_Tm_Pc_le hY1 _ _)
        _ ≤ _ := by gcongr
    nlinarith [norm_nonneg (C.a x)]
  refine ⟨ha, ?_⟩
  have e := congrArg norm (C.a1_eq x)
  have e1 : ‖C.a1 x‖ ≤ 2 * (2 * s) * 2 + 2 * s * ‖C.a1 x‖ := by
    calc ‖C.a1 x‖ = _ := e
      _ ≤ ‖Tm (C.φ1 x) (C.a x)‖ + ‖Tm (C.φ0 x) (C.a1 x)‖ := norm_add_le _ _
      _ ≤ 2 * ‖C.φ1 x‖ * ‖C.a x‖ + 2 * ‖C.φ0 x‖ * ‖C.a1 x‖ :=
        add_le_add (norm_Tm_Pc_le hY1 _ _) (norm_Tm_Pc_le hY1 _ _)
      _ ≤ _ := by gcongr
  nlinarith [norm_nonneg (C.a1 x)]

theorem norm_Vc_le (hY1 : 1 ≤ Y) {x : ℝ} (hs : S * Real.exp (-2 * Y * x) ≤ 1 / 4) :
    ‖(mkCurve h hu).Vc x‖ ≤ 16 * Real.pi * (S * Real.exp (-2 * Y * x)) := by
  obtain ⟨ha, ha1⟩ := norm_a_le h hu hY1 hs
  set C := mkCurve h hu
  set s := S * Real.exp (-2 * Y * x)
  have hs0 : 0 ≤ s := mul_nonneg h.nonneg (Real.exp_pos _).le
  have h0 : ‖C.φ0 x‖ ≤ s := norm_φ0_le h hu x
  have h1 : ‖C.φ1 x‖ ≤ 2 * s := norm_φ1_le h hu x
  have hpi := Real.pi_pos
  have j1 : ‖Jf Y (C.φ1 x) (C.a x)‖ ≤ 1 * Real.pi * (2 * s) * 2 :=
    (norm_pairL_le _ _ _ _ _ _).trans (by gcongr)
  have j2 : ‖Jf Y (C.φ0 x) (C.a1 x)‖ ≤ 1 * Real.pi * s * (16 * s) :=
    (norm_pairL_le _ _ _ _ _ _).trans (by gcongr)
  rw [Curve.Vc, norm_mul, norm_mul, norm_I, norm_ofNat]
  calc _ ≤ 2 * 1 * (1 * Real.pi * (2 * s) * 2 + 1 * Real.pi * s * (16 * s)) := by
        gcongr; exact (norm_add_le _ _).trans (add_le_add j1 j2)
    _ ≤ 2 * 1 * (1 * Real.pi * (2 * s) * 2 + 1 * Real.pi * s * (16 * (1 / 4))) := by gcongr
    _ = _ := by ring

theorem norm_A_sub_le (hY1 : 1 ≤ Y) {x : ℝ} (hs : S * Real.exp (-2 * Y * x) ≤ 1 / 4) (k : ℂ)
    (hk : -Y < k.im) : ‖(mkCurve h hu).A x k hk - 1‖ ≤
      (Y + k.im)⁻¹ * Real.pi * (S * Real.exp (-2 * Y * x)) * 2 := by
  obtain ⟨ha, -⟩ := norm_a_le h hu hY1 hs
  have h0 : ‖(mkCurve h hu).φ0 x‖ ≤ S * Real.exp (-2 * Y * x) := 
    norm_φ0_le h hu x
  rw [Curve.A, add_sub_cancel_left]
  have := Real.pi_pos
  have h2 : 0 < Y + k.im := by linarith
  have h3 : 0 ≤ S * Real.exp (-2 * Y * x) := mul_nonneg h.nonneg (Real.exp_pos _).le
  exact (norm_pairL_le _ _ _ _ _ _).trans (by gcongr)

end estimates

end ResonanceSets
