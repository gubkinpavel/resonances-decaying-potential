module

public import ResonanceSets.CircleLog
public import ResonanceSets.CanonicalProduct
public import ResonanceSets.FiniteConverse
public import ResonanceSets.ParityNec

/-!
# Jost functions of finite order

Corollary 6.3: if `V ≠ 0` and the Jost function has finite order, then `∑ 1/|λ| = ∞`.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set Polynomial

namespace ResonanceSets

variable {w b : ℂ → ℂ} {K : Finset ℝ} {V : ℝ → ℝ}

/-- The zeros of a function outside the origin, repeated according to multiplicity. -/
abbrev ZeroIdx (n : ℂ → ℕ) : Type := Σ z : ℂ, Fin (n z)

theorem summable_zeroIdx {n : ℂ → ℕ} (h : Summable fun k : ℂ => (n k : ℝ) / ‖k‖) :
    Summable fun i : ZeroIdx n => ‖i.1‖⁻¹ := by
  rw [summable_sigma_of_nonneg fun _ => by positivity]
  refine ⟨fun z => (hasSum_fintype _).summable, ?_⟩
  simpa [div_eq_mul_inv] using h

theorem canProd_zeroIdx_order {n : ℂ → ℕ} (hs : Summable fun i : ZeroIdx n => ‖i.1‖⁻¹)
    (hl0 : ∀ i : ZeroIdx n, i.1 ≠ 0) (z : ℂ) :
    analyticOrderAt (canProd fun i : ZeroIdx n => i.1) z = n z := by
  rw [canProd_order hs hl0 z (Finset.univ.map ⟨fun j : Fin (n z) => (⟨z, j⟩ : ZeroIdx n),
    fun a b h => by simpa using h⟩)]
  · simp
  · rintro ⟨z', j⟩
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha⟩; exact (congrArg Sigma.fst ha).symm
    · rintro rfl; exact ⟨j, rfl⟩

/-- The zeros in the upper half-plane are bounded. -/
theorem ScatData.norm_zeroIdx_le (h : ScatData w b K) {n : ℂ → ℕ} (hn0 : n 0 = 0)
    (hn : ∀ z, z ≠ 0 → analyticOrderAt w z = n z) (i : ZeroIdx n) (hi : 0 < i.1.im) :
    ‖i.1‖ ≤ ∑ κ ∈ K, κ := by
  have hl0 : i.1 ≠ 0 := fun h0 => by
    obtain ⟨z, j⟩ := i
    have : z = 0 := h0
    subst this
    rw [hn0] at j; exact j.elim0
  have h0 : w (i.1) = 0 := by
    by_contra h0
    have h1 := hn i.1 hl0
    rw [(h.dw.analyticAt _).analyticOrderAt_eq_zero.2 h0] at h1
    have h2 : n i.1 = 0 := by exact_mod_cast h1.symm
    exact (h2 ▸ i.2).elim0
  obtain ⟨κ, hκ, e⟩ := h.zeros _ hi h0
  rw [e, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (h.pos κ hκ).le]
  exact Finset.single_le_sum (f := fun κ : ℝ => κ) (fun κ hκ => (h.pos κ hκ).le) hκ

theorem derivative_eq_zero_of_tendsto {p : Polynomial ℂ}
    (t4 : Tendsto (fun y : ℝ => (derivative p).eval ((y : ℂ) * I)) atTop (𝓝 0)) :
    derivative p = 0 := by
  have hdeg : (derivative p).degree ≤ 0 := by
    by_contra h4
    have h5 := (derivative p).tendsto_norm_atTop (not_le.1 h4) (z := fun y : ℝ => (y : ℂ) * I)
      (l := atTop) (by simpa using tendsto_abs_atTop_atTop)
    have h6 := t4.norm
    rw [norm_zero] at h6
    exact not_tendsto_nhds_of_tendsto_atTop h5 _ h6
  rw [Polynomial.degree_le_zero_iff] at hdeg
  rw [hdeg] at t4 ⊢
  simp only [Polynomial.eval_C] at t4
  rw [tendsto_nhds_unique tendsto_const_nhds t4, Polynomial.C_0]

theorem logDeriv_factor {w P g : ℂ → ℂ} {m : ℕ} (dP : Differentiable ℂ P)
    (dg : Differentiable ℂ g) (he : ∀ k, w k = k ^ m * P k * cexp (g k)) {k : ℂ} (hy0 : k ≠ 0)
    (hP0 : P k ≠ 0) : logDeriv w k = m / k + logDeriv P k + deriv g k := by
  set H : ℂ → ℂ := fun k => k ^ m * P k
  have dH : Differentiable ℂ H := by simp only [H]; fun_prop
  rw [funext he, logDeriv_fun_mul (f := H) (g := fun k => cexp (g k)) _
    (mul_ne_zero (pow_ne_zero _ hy0) hP0) (Complex.exp_ne_zero _) (dH _) (by fun_prop)]
  congr 1
  · simp only [H]
    rw [logDeriv_fun_mul (f := fun k : ℂ => k ^ m) (g := P) _ (pow_ne_zero _ hy0) hP0
      (by fun_prop) (dP _)]
    congr 1
    rw [logDeriv_fun_pow (f := fun k : ℂ => k) (by fun_prop), logDeriv_apply]
    simp [div_eq_mul_inv]
  · rw [logDeriv_apply, (dg _).hasDerivAt.cexp.deriv, mul_div_cancel_left₀ _
      (Complex.exp_ne_zero _)]

/-- `w = k^m ∏(1 - k/λ) e^p` with a constant `p`. -/
theorem ScatData.factor (h : ScatData w b K) {n : ℂ → ℕ} (hn0 : n 0 = 0)
    (hn : ∀ z, z ≠ 0 → analyticOrderAt w z = n z) (hsum : Summable fun k : ℂ => (n k : ℝ) / ‖k‖)
    {C : ℝ} {N : ℕ} (hC : 0 ≤ C) (hN : 1 ≤ N) (hw : ∀ k, ‖w k‖ ≤ Real.exp (C * (1 + ‖k‖) ^ N)) :
    ∃ (m : ℕ) (c : ℂ), ∀ k, w k = k ^ m * canProd (fun i : ZeroIdx n => i.1) k * c := by
  classical
  set l : ZeroIdx n → ℂ := fun i => i.1
  have hs : Summable fun i => ‖l i‖⁻¹ := summable_zeroIdx hsum
  have hl0 : ∀ i, l i ≠ 0 := by
    rintro ⟨z, j⟩ h0
    have : z = 0 := h0
    subst this
    rw [hn0] at j; exact j.elim0
  have dP := differentiable_canProd hs
  have hcard : ∀ z, analyticOrderAt (canProd l) z = n z := canProd_zeroIdx_order hs hl0
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (h.order_ne_top 0)
  set H : ℂ → ℂ := fun k => k ^ m * canProd l k
  have dH : Differentiable ℂ H := by simp only [H]; fun_prop
  have hordH : ∀ z, analyticOrderAt w z = analyticOrderAt H z := fun z => by
    have e1 : analyticOrderAt H z = analyticOrderAt (fun k : ℂ => k ^ m) z + n z := by
      rw [← hcard]
      exact analyticOrderAt_mul (by fun_prop) (dP.analyticAt z)
    rcases eq_or_ne z 0 with rfl | hz
    · rw [e1, hn0, ← hm, Nat.cast_zero, add_zero]
      refine (((by fun_prop : AnalyticAt ℂ (fun k : ℂ => k ^ m) 0)).analyticOrderAt_eq_natCast.2
        ⟨fun _ => 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun k => by simp⟩).symm
    · rw [e1, (by fun_prop : AnalyticAt ℂ (fun k : ℂ => k ^ m) z).analyticOrderAt_eq_zero.2
        (pow_ne_zero _ hz), zero_add, hn z hz]
  have hHt : ∀ z, analyticOrderAt H z ≠ ⊤ := fun z => by rw [← hordH]; exact h.order_ne_top z
  obtain ⟨G, dG, hG0, hG⟩ := exists_quotient h.dw dH hHt hordH
  obtain ⟨g, dg, hg⟩ := exists_entire_log dG hG0
  have he : ∀ k, w k = H k * cexp (g k) := fun k => by rw [hG, hg]
  set s := ∑' i, ‖l i‖⁻¹
  have hs0 : 0 ≤ s := tsum_nonneg fun _ => by positivity
  have hpow : ∀ k : ℂ, 1 + ‖k‖ ≤ (1 + ‖k‖) ^ N := fun k =>
    le_self_pow₀ (by linarith [norm_nonneg k]) (by omega)
  obtain ⟨p, -, hp⟩ := log_quotient_poly h.dw dH dg hHt he (C := C + (m + s)) (N := N)
    (by positivity) (fun k => (hw k).trans (by
      gcongr; have : 0 ≤ (m : ℝ) + s := by positivity
      linarith)) fun k => by
      have h1 : ‖k ^ m‖ ≤ Real.exp (m * (1 + ‖k‖)) := by
        rw [norm_pow, Real.exp_natCast_mul]
        gcongr
        linarith [Real.add_one_le_exp (1 + ‖k‖)]
      have h2 : ‖canProd l k‖ ≤ Real.exp ((1 + ‖k‖) * s) :=
        (norm_canProd_le hs k).trans (by gcongr; linarith)
      calc ‖H k‖ ≤ Real.exp (m * (1 + ‖k‖)) * Real.exp ((1 + ‖k‖) * s) := by
            simp only [H]; rw [norm_mul]; gcongr
        _ = Real.exp ((m + s) * (1 + ‖k‖)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ _ := by
            have := hpow k
            exact Real.exp_le_exp.2 (mul_le_mul (by linarith) this (by positivity) (by positivity))
  -- `g' → 0` along the imaginary axis
  obtain ⟨C₁, R, hC₁, hlog⟩ := h.logDeriv_bound
  have hY : ∀ i, 0 < (l i).im → ‖l i‖ ≤ ∑ κ ∈ K, κ := by
    exact fun i hi => h.norm_zeroIdx_le hn0 hn i hi
  have t1 := logDeriv_canProd_tendsto hs hl0 hY
  have hn' : ∀ y : ℝ, 0 ≤ y → ‖(y : ℂ) * I‖ = y := fun y hy => by simp [hy]
  have t2 : Tendsto (fun y : ℝ => logDeriv w (y * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun y : ℝ => C₁ / y) ?_ (tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [eventually_ge_atTop R, eventually_ge_atTop 1] with y y1 y2
    have := hlog (y * I) (by simpa using y2) (by rw [hn' y (by linarith)]; exact y1)
    rwa [hn' y (by linarith)] at this
  have t3 : Tendsto (fun y : ℝ => (m : ℂ) / (y * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun y : ℝ => (m : ℝ) / y) ?_
      (tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [eventually_ge_atTop 0] with y y1
    rw [norm_div, hn' y y1, Complex.norm_natCast]
  have hgp : g = fun k => p.eval k := funext fun k => (hp k).symm
  have t4 : Tendsto (fun y : ℝ => (derivative p).eval ((y : ℂ) * I)) atTop (𝓝 0) := by
    have t5 := (t2.sub t3).sub t1
    simp only [sub_zero] at t5
    refine t5.congr' ?_
    filter_upwards [eventually_gt_atTop (∑ κ ∈ K, κ), eventually_gt_atTop 0] with y y1 y2
    have hy0 : (y : ℂ) * I ≠ 0 := by simpa using y2.ne'
    have hP0 : canProd l (y * I) ≠ 0 := canProd_ne_zero hs hl0 fun i hi => by
      have := hY i (by rw [hi]; simpa using y2)
      rw [hi, hn' y y2.le] at this; linarith
    have e1 := logDeriv_factor (m := m) dP dg he hy0 hP0
    have e2 : deriv g (y * I) = (derivative p).eval ((y : ℂ) * I) := by rw [hgp]; exact p.deriv
    rw [e1, ← e2]; ring
  have hder0 := derivative_eq_zero_of_tendsto t4
  refine ⟨m, cexp (g 0), fun k => ?_⟩
  have h7 : g k = g 0 := is_const_of_deriv_eq_zero dg (fun z => by
    rw [hgp]; exact (p.deriv (x := z)).trans (by rw [hder0]; simp)) k 0
  rw [he, h7]

/-- A function `w` of finite order with `∑ 1/|λ| < ∞` is linear. -/
theorem ScatData.linear_of_summable (h : ScatData w b K) {n : ℂ → ℕ} (hn0 : n 0 = 0)
    (hn : ∀ z, z ≠ 0 → analyticOrderAt w z = n z) (hsum : Summable fun k : ℂ => (n k : ℝ) / ‖k‖)
    {C : ℝ} {N : ℕ} (hC : 0 ≤ C) (hN : 1 ≤ N) (hw : ∀ k, ‖w k‖ ≤ Real.exp (C * (1 + ‖k‖) ^ N)) :
    ∃ c : ℂ, ∀ k, w k = 2 * I * k + c := by
  obtain ⟨m, c, hc⟩ := h.factor hn0 hn hsum hC hN hw
  obtain ⟨C₂, hC₂⟩ := h.asym
  have hs := summable_zeroIdx hsum
  have dw := h.dw
  have dψ : Differentiable ℂ fun k => w k - 2 * I * k := by fun_prop
  have hlin : ∀ η : ℝ, 0 < η → ∀ k : ℂ, ‖k‖ ≤ η⁻¹ * Real.exp (η * ‖k‖) := fun η hη k => by
    calc ‖k‖ = η⁻¹ * (η * ‖k‖) := by field_simp
      _ ≤ _ := by gcongr; linarith [Real.add_one_le_exp (η * ‖k‖)]
  have hb := bounded_of_zero_type dψ (Y := 0) (M := C₂) (fun η hη => by
    obtain ⟨C₃, hC₃, h3⟩ := canProd_zero_type hs (show 0 < η / 2 by positivity)
    set δ := η / 2 / (m + 1)
    have hδ : 0 < δ := by positivity
    refine ⟨δ⁻¹ ^ m * C₃ * ‖c‖ + 2 * η⁻¹, fun k => ?_⟩
    have h4 : ‖k ^ m‖ ≤ δ⁻¹ ^ m * Real.exp (η / 2 * ‖k‖) := by
      rw [norm_pow]
      calc ‖k‖ ^ m ≤ (δ⁻¹ * Real.exp (δ * ‖k‖)) ^ m := by gcongr; exact hlin δ hδ k
        _ = δ⁻¹ ^ m * Real.exp (m * (δ * ‖k‖)) := by rw [mul_pow, Real.exp_natCast_mul]
        _ ≤ _ := by
            have h6 : (m : ℝ) * δ ≤ η / 2 := by
              simp only [δ]
              rw [mul_div_assoc', div_le_iff₀ (by positivity)]
              nlinarith
            rw [← mul_assoc]
            gcongr
    calc _ ≤ ‖w k‖ + ‖2 * I * k‖ := norm_sub_le _ _
      _ ≤ (δ⁻¹ ^ m * Real.exp (η / 2 * ‖k‖)) * (C₃ * Real.exp (η / 2 * ‖k‖)) * ‖c‖ +
          2 * (η⁻¹ * Real.exp (η * ‖k‖)) := by
          have h5 : ‖2 * I * k‖ = 2 * ‖k‖ := by simp
          rw [hc, norm_mul, norm_mul, h5]
          gcongr
          · exact h3 k
          · exact hlin η hη k
      _ = δ⁻¹ ^ m * C₃ * ‖c‖ * (Real.exp (η / 2 * ‖k‖) * Real.exp (η / 2 * ‖k‖)) +
          2 * (η⁻¹ * Real.exp (η * ‖k‖)) := by ring
      _ = _ := by rw [← Real.exp_add, ← add_mul, add_halves]; ring) hC₂
  refine ⟨w 0, fun k => ?_⟩
  have := dψ.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2
    ⟨C₂, by rintro _ ⟨k, rfl⟩; exact hb k⟩) k 0
  simp only [mul_zero, sub_zero] at this
  linear_combination this

/-- **Corollary 6.3.** -/
theorem not_summable_main (hV : EM V) (h0 : ¬ ∀ᵐ x : ℝ, V x = 0)
    (hord : ∃ C ρ : ℝ, ∀ k : ℂ, ‖jostFunction V k‖ ≤ Real.exp (C * (1 + ‖k‖) ^ ρ)) :
    ¬ Summable fun k : ℂ => ((resonanceMult V k).toNat : ℝ) / ‖k‖ := by
  intro hsum
  obtain ⟨C, ρ, hC⟩ := hord
  obtain ⟨K, -, h⟩ := exists_scatData hV
  rw [jostFunction_eq hV] at hC
  obtain ⟨c, hc⟩ := h.linear_of_summable (n := fun k => (resonanceMult V k).toNat)
    (by simp [resonanceMult]) (fun z hz => by
      rw [resonanceMult, ite_eq_right hz, jostFunction_eq hV]
      exact (ENat.natCast_toNat (h.order_ne_top z)).symm) hsum (abs_nonneg C)
    (N := ⌈|ρ|⌉₊ + 1) (by omega) fun k => (hC k).trans (by
      have h1 : 1 ≤ 1 + ‖k‖ := by linarith [norm_nonneg k]
      have h2 : (1 + ‖k‖) ^ ρ ≤ (1 + ‖k‖) ^ (⌈|ρ|⌉₊ + 1) := by
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le h1 ?_
        push_cast
        linarith [le_abs_self ρ, Nat.le_ceil |ρ|]
      have h3 : 0 ≤ (1 + ‖k‖) ^ ρ := by positivity
      gcongr
      exact le_abs_self C)
  exact h0 (eq_zero_of_linear hV hc)

end ResonanceSets
