module

public import ResonanceSets.Support
public import ResonanceSets.Factor

/-!
# Reflection numerator of a smooth compactly supported potential

Lemma 7.3: `b(k) = O((1+|k|)^{-4} e^{A |Im k|})` for `V ∈ C_c^∞(ℝ)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace ResonanceSets

variable {q : ℝ → ℂ} {V : ℝ → ℝ} {L : ℝ}

/-- `J[ψ] = ∫ e^{2ikt} ψ(t) a₊(t,k) dt`. -/
def osc (q : ℝ → ℂ) (L : ℝ) (k : ℂ) (ψ : ℝ → ℂ) : ℂ :=
  ∫ t in (-L)..L, cexp (2 * I * k * t) * ψ t * jostA q k t

/-- `e^{2ikt} a₊'(t,k)`. -/
def oscA (q : ℝ → ℂ) (k : ℂ) (t : ℝ) : ℂ :=
  cexp (2 * I * k * t) * (-(2 * I * k) * (jostA q k t - 1) - jostJ q k t)

theorem isPrim_exp2 (k : ℂ) : IsPrim (fun t : ℝ => cexp (2 * I * k * t))
    fun t : ℝ => 2 * I * k * cexp (2 * I * k * t) :=
  IsPrim.of_hasDerivAt (fun t => by
    have h1 : HasDerivAt (fun v : ℝ => 2 * I * k * (v : ℂ)) (2 * I * k * 1) t :=
      ofRealCLM.hasDerivAt.const_mul (2 * I * k)
    simpa [mul_comm] using h1.cexp) (by fun_prop)

theorem isPrim_oscA (hq : EM q) (k : ℂ) :
    IsPrim (oscA q k) fun t => cexp (2 * I * k * t) * q t * jostA q k t := by
  have h1 : IsPrim (fun _ : ℝ => (1 : ℂ)) fun _ => 0 :=
    IsPrim.of_hasDerivAt (fun t => hasDerivAt_const t _) continuous_const
  have h2 := (((isPrim_jostA hq k).sub h1).const_mul (-(2 * I * k))).sub (isPrim_jostJ hq k)
  refine ((isPrim_exp2 k).mul h2).congr (Eventually.of_forall fun t => ?_)
  simp only; ring

/-- Beyond the support `a₊ = 1`. -/
theorem jost_right (hq : EM q) (hL : ∀ t, L ≤ t → q t = 0) (k : ℂ) {x : ℝ} (hx : L ≤ x) :
    jostA q k x = 1 ∧ jostJ q k x = 0 := by
  have h0 : ∀ y ∈ Ioi x, q y = 0 := fun y hy => hL y (hx.trans (le_of_lt hy))
  constructor
  · rw [jostA_eq hq, volt, setIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0) fun y hy => by
      simp [h0 y hy]]
    simp
  · rw [jostJ, tail, setIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0) fun y hy => by
      simp [h0 y hy]]
    simp

/-- The numerator as an oscillatory integral. -/
theorem bJ_eq_osc (hq : EM q) (hL : ∀ t, L ≤ |t| → q t = 0) (k : ℂ) :
    bJ q k = -osc q L (-k) q := by
  obtain ⟨r1, r2⟩ := jost_right hq (fun t ht => hL t (ht.trans (le_abs_self t))) (-k) (le_refl L)
  obtain ⟨l1, l2⟩ := jost_right (em_refl hq) (L := L) (fun t ht => hL (-t) (by
    rw [abs_neg]; exact ht.trans (le_abs_self t))) k (le_refl L)
  have e1 : bJ q k = oscA q (-k) (-L) := by
    rw [bJ, (sol_fM hq k).wr_const (sol_fP_neg hq k) 0 (-L)]
    simp only [wr, fM, fM', fP, fP', neg_neg, l1, l2, oscA]
    have : cexp (2 * I * -k * ((-L : ℝ) : ℂ)) = cexp (I * k * L) * cexp (I * -k * ((-L : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]; ring
  have e2 := (isPrim_oscA hq (-k)).eq (-L) L
  have e3 : oscA q (-k) L = 0 := by simp [oscA, r1, r2]
  rw [e3, zero_sub] at e2
  rw [e1, osc, ← e2, neg_neg]

/-- Test functions supported in `[-L, L]`. -/
structure Test (L : ℝ) (ψ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) ψ
  zero : ∀ t, L ≤ |t| → ψ t = 0

/-- The primitive vanishing at `-L`. -/
def prim (L : ℝ) (ψ : ℝ → ℂ) (s : ℝ) : ℂ := ∫ t in (-L)..s, ψ t

theorem hasDerivAt_prim {ψ : ℝ → ℂ} (h : Continuous ψ) (s : ℝ) :
    HasDerivAt (prim L ψ) (ψ s) s :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem Test.deriv {ψ : ℝ → ℂ} (h : Test L ψ) : Test L (deriv ψ) := by
  refine ⟨(contDiff_infty_iff_deriv.1 h.smooth).2, fun t ht => ?_⟩
  have hd := ((h.smooth.differentiable (by simp)) t).hasDerivAt
  -- one-sided derivative
  rcases le_abs.1 ht with h1 | h1
  · have h2 : HasDerivWithinAt ψ 0 (Ici t) t :=
      (hasDerivWithinAt_const t (Ici t) (0 : ℂ)).congr (fun y hy => h.zero y
        ((h1.trans hy).trans (le_abs_self y))) (h.zero t ht)
    exact (uniqueDiffWithinAt_Ici t).eq_deriv _ hd.hasDerivWithinAt h2
  · have h2 : HasDerivWithinAt ψ 0 (Iic t) t :=
      (hasDerivWithinAt_const t (Iic t) (0 : ℂ)).congr (fun y hy => h.zero y
        ((h1.trans (neg_le_neg hy)).trans (neg_le_abs y))) (h.zero t ht)
    exact (uniqueDiffWithinAt_Iic t).eq_deriv _ hd.hasDerivWithinAt h2

theorem Test.mul_prim {ψ : ℝ → ℂ} (hq : Test L q) (h : Test L ψ) :
    Test L fun t => q t * prim L ψ t := by
  refine ⟨hq.smooth.mul ?_, fun t ht => by simp [hq.zero t ht]⟩
  have hd := fun s => hasDerivAt_prim (L := L) h.smooth.continuous s
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun s => (hd s).differentiableAt, by rw [funext fun s => (hd s).deriv]; exact h.smooth⟩

/-- Integration by parts. -/
theorem osc_parts (hq : EM q) (hqT : Test L q) {ψ : ℝ → ℂ} (h : Test L ψ) (k : ℂ) :
    2 * I * k * osc q L k ψ = osc q L k (fun t => q t * prim L ψ t) - osc q L k (deriv ψ) := by
  have hψc := h.smooth.continuous
  have hd' := (h.deriv).smooth.continuous
  have hqc := hqT.smooth.continuous
  have hac := continuous_jostA hq k
  have hPc : Continuous (prim L ψ) :=
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_prim hψc s).continuousAt
  have p1 : IsPrim ψ (_root_.deriv ψ) := IsPrim.of_hasDerivAt
    (fun t => ((h.smooth.differentiable (by simp)) t).hasDerivAt) hd'
  have p2 : IsPrim (prim L ψ) ψ := IsPrim.of_hasDerivAt (hasDerivAt_prim hψc) hψc
  have f1 := (((isPrim_exp2 k).mul p1).mul (isPrim_jostA hq k)).eq (-L) L
  have f2 := (p2.mul (isPrim_oscA hq k)).eq (-L) L
  have z1 : ψ L = 0 := h.zero L (le_abs_self L)
  have z2 : ψ (-L) = 0 := h.zero (-L) (by rw [abs_neg]; exact le_abs_self L)
  have z3 : prim L ψ (-L) = 0 := intervalIntegral.integral_same
  obtain ⟨r1, r2⟩ := jost_right hq (fun t ht => hqT.zero t (ht.trans (le_abs_self t))) k (le_refl L)
  have z4 : oscA q k L = 0 := by simp [oscA, r1, r2]
  have cJ : Continuous (jostJ q k) := (isPrim_jostJ hq k).continuous
  have cA : Continuous (oscA q k) := (isPrim_oscA hq k).continuous
  simp only [z1, z2, z3, z4, mul_zero, zero_mul, sub_zero] at f1 f2
  have e : (∫ t in (-L)..L, ((2 * I * k * cexp (2 * I * k * t) * ψ t +
      cexp (2 * I * k * t) * _root_.deriv ψ t) * jostA q k t + cexp (2 * I * k * t) * ψ t *
        (-(2 * I * k) * (jostA q k t - 1) - jostJ q k t))) -
      (∫ t in (-L)..L, (ψ t * oscA q k t +
        prim L ψ t * (cexp (2 * I * k * t) * q t * jostA q k t))) =
      2 * I * k * osc q L k ψ + osc q L k (_root_.deriv ψ) -
        osc q L k (fun t => q t * prim L ψ t) := by
    simp only [osc]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub,
      ← intervalIntegral.integral_add, ← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [oscA]; ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← f1, ← f2] at e
  linear_combination -e

/-- Rapid decay on the real line. -/
theorem osc_decay (hq : EM q) (hqT : Test L q) (hL : 0 < L) (n : ℕ) : ∀ ψ, Test L ψ →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 1 ≤ |u| → ‖osc q L u ψ‖ ≤ C * (|u| ^ n)⁻¹ := by
  induction n with
  | zero =>
    intro ψ h
    set A := 1 + wtail q 0 (-L) * Real.exp (∫ y, ‖q y‖)
    have hA : 0 ≤ A := by have := wtail_nonneg q 0 (-L); positivity
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -L) (b := L)).exists_bound_of_continuousOn
      h.smooth.continuous.continuousOn
    refine ⟨|M| * A * |L - -L|, by positivity, fun u hu => ?_⟩
    rw [pow_zero, inv_one, mul_one]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [uIoc_of_le (by linarith)] at ht
    have hu' : 1 ≤ ‖(u : ℂ)‖ := by rwa [norm_real]
    have h1 := norm_jostA_sub_one_le_sig hq hu' t
    rw [sig_eq_zero (by simp), neg_zero, zero_mul, Real.exp_zero, one_mul] at h1
    have h2 : ‖jostA q u t‖ ≤ A := by
      have h3 : ‖jostA q u t‖ ≤ ‖jostA q u t - 1‖ + 1 := by
        simpa using norm_add_le (jostA q u t - 1) 1
      have h4 := wtail_anti hq 0 ht.1.le
      have h5 : ‖(u : ℂ)‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu'
      have h6 := wtail_nonneg q 0 t
      have h7 : ‖(u : ℂ)‖⁻¹ * (wtail q 0 t * Real.exp (∫ y, ‖q y‖)) ≤
          1 * (wtail q 0 (-L) * Real.exp (∫ y, ‖q y‖)) := by gcongr
      simp only [A]; linarith
    have h3 : ‖cexp (2 * I * u * t)‖ = 1 := by
      rw [Complex.norm_exp, Real.exp_eq_one_iff]; simp
    rw [norm_mul, norm_mul, h3, one_mul]
    gcongr
    exact (hM t ⟨ht.1.le, ht.2⟩).trans (le_abs_self M)
  | succ n ih =>
    intro ψ h
    obtain ⟨C₁, h1, hC₁⟩ := ih _ (hqT.mul_prim h)
    obtain ⟨C₂, h2, hC₂⟩ := ih _ (h.deriv)
    refine ⟨C₁ + C₂, by positivity, fun u hu => ?_⟩
    have hu0 : 0 < |u| := by linarith
    have e := congrArg norm (osc_parts hq hqT h (u : ℂ))
    rw [norm_mul] at e
    have h3 : ‖2 * I * (u : ℂ)‖ = 2 * |u| := by simp
    rw [h3] at e
    have h4 := (norm_sub_le _ _).trans (add_le_add (hC₁ u hu) (hC₂ u hu))
    rw [← e] at h4
    have h5 := norm_nonneg (osc q L u ψ)
    rw [pow_succ, mul_inv, ← mul_assoc, ← div_eq_mul_inv _ |u|, le_div_iff₀ hu0]
    nlinarith [mul_nonneg h5 hu0.le]

theorem bJ_real_decay (hq : EM q) (hqT : Test L q) (hL : 0 < L) (n : ℕ) :
    ∃ C : ℝ, ∀ u : ℝ, (1 + |u|) ^ n * ‖bJ q u‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := osc_decay hq hqT hL n q hqT
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun u : ℝ => bJ q u) (by have := (differentiable_bJ hq).continuous; fun_prop)
  refine ⟨max (2 ^ n * |M|) (2 ^ n * C), fun u => ?_⟩
  rcases le_total |u| 1 with hu | hu
  · refine le_trans ?_ (le_max_left _ _)
    gcongr
    · linarith
    · exact (hM u (abs_le.1 hu)).trans (le_abs_self M)
  · refine le_trans ?_ (le_max_right _ _)
    have h1 := h (-u) (by rwa [abs_neg])
    rw [bJ_eq_osc hq hqT.zero, norm_neg]
    rw [abs_neg, ofReal_neg] at h1
    calc _ ≤ (2 * |u|) ^ n * (C * (|u| ^ n)⁻¹) := by gcongr; linarith
      _ = _ := by rw [mul_pow]; field_simp

/-- **Lemma 7.3.** -/
theorem bJ_smooth_bound (hV : EM V) (hT : Test L (cpx V)) (hL : 0 < L) :
    ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ k : ℂ,
      ‖bJ (cpx V) k‖ ≤ C * Real.exp (A * |k.im|) * ((1 + ‖k‖) ^ 4)⁻¹ := by
  have hq := hV.ofReal
  obtain ⟨M, hM⟩ := bJ_real_decay hq hT hL 4
  obtain ⟨B, A, hB, hA, hBA⟩ := expType_of_compact hV ⟨L, Eventually.of_forall fun x hx => by
    simpa [cpx] using hT.zero x hx⟩
  have hpoly : ∀ k : ℂ, ‖(1 - I * k) ^ 4‖ ≤ (1 + ‖k‖) ^ 4 := fun k => by
    rw [norm_pow]; gcongr
    exact (norm_sub_le _ _).trans (by simp)
  have key : ∀ f : ℂ → ℂ, Differentiable ℂ f → (∀ k, ‖f k‖ ≤ B * Real.exp (A * ‖k‖)) →
      (∀ u : ℝ, (1 + |u|) ^ 4 * ‖f u‖ ≤ M) → ∀ k : ℂ, 0 ≤ k.im →
      ‖f k‖ ≤ 16 * max B M * Real.exp ((A + 4) * k.im) * ((1 + ‖k‖) ^ 4)⁻¹ := by
    intro f hf h1 h2 k hk
    have h3 := halfPlane_bound (f := fun k => (1 - I * k) ^ 4 * f k) (by fun_prop)
      (A := A + 4) (B := B) (M := M) (by linarith) hB (fun k => by
        have h4 : (1 + ‖k‖) ^ 4 ≤ Real.exp (4 * ‖k‖) := by
          have := Real.exp_natCast_mul 4 ‖k‖
          push_cast at this
          rw [this]; gcongr
          linarith [Real.add_one_le_exp ‖k‖]
        rw [norm_mul]
        calc _ ≤ Real.exp (4 * ‖k‖) * (B * Real.exp (A * ‖k‖)) := by
              gcongr
              · exact (hpoly k).trans h4
              · exact h1 k
          _ = _ := by rw [mul_left_comm, ← Real.exp_add]; ring_nf)
      (fun u => by
        rw [norm_mul]
        refine le_trans ?_ (h2 u)
        gcongr
        simpa using hpoly u) k hk
    have h5 := norm_one_sub_ge hk
    rw [norm_mul, norm_pow] at h3
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc _ = 16 * (((1 + ‖k‖) / 2) ^ 4 * ‖f k‖) := by ring
      _ ≤ 16 * (‖1 - I * k‖ ^ 4 * ‖f k‖) := by gcongr
      _ ≤ 16 * (max B M * Real.exp ((A + 4) * k.im)) := by gcongr
      _ = _ := by ring
  refine ⟨16 * max B M, A + 4, by positivity, by linarith, fun k => ?_⟩
  have db := differentiable_bJ hq
  rcases le_total 0 k.im with hk | hk
  · rw [abs_of_nonneg hk]; exact key _ db hBA hM k hk
  · have := key (fun k => bJ (cpx V) (-k)) (db.comp differentiable_neg)
      (fun k => by simpa using hBA (-k)) (fun u => by simpa using hM (-u)) (-k) (by simpa using hk)
    rw [abs_of_nonpos hk]
    simpa using this

end ResonanceSets
