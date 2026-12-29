module

public import ResonanceSets.Construct

/-!
# Scattering data with prescribed zeros: the main construction
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Filter Topology Complex Set

namespace ResonanceSets

variable {S : ℂ → ℕ} {K : Finset ℝ} {t₀ T : ℝ} {A h a ω M Q θ : ℂ → ℂ} {τ : ℂ → ℝ} {ε : ℤ}

/-- The output of the construction with the parameter `c`. -/
structure Built (S : ℂ → ℕ) (K : Finset ℝ) (P ω M Q : ℂ → ℂ) (c : ℝ) (w b D B : ℂ → ℂ) : Prop where
  data : ScatData w b K
  decay : StripDecay b
  db : DB (fun k => P k * cexp (c * Q k ^ 6)) M D B
  order : ∀ k, k ≠ 0 → analyticOrderAt w k = addEigen S K k
  zero : w 0 = 0 ↔ ω 0 = 0
  ne : b 1 ≠ 0
  prod_one : w 1 * w (-1) = ω 1 * ω (-1) * P 1 * cexp (c * Q 1 ^ 6)
  comp : ∃ C R : ℝ, 0 < C ∧ ∀ k : ℂ, R ≤ ‖k‖ →
    ‖b k‖ ≤ C * ‖ω (-k) * B k‖ ∧ ‖ω k * D k‖ ≤ C * ‖w k‖

theorem order_mul_ne {f g : ℂ → ℂ} {k : ℂ} (hf : AnalyticAt ℂ f k) (hg : AnalyticAt ℂ g k)
    (h : g k ≠ 0) : analyticOrderAt (fun k => f k * g k) k = analyticOrderAt f k := by
  have := analyticOrderAt_mul hf hg
  rw [hg.analyticOrderAt_eq_zero.2 h, add_zero] at this
  exact this

/-- The zeros of `ωD` in the closed lower half-plane. -/
theorem order_low (hA : Cut t₀ T A h a) (hτ : Scale (addLow S K) τ) (hω : OmE T ω M) {c : ℝ}
    (hQ : Differentiable ℂ Q) {D B : ℂ → ℂ}
    (hDB : DB (fun k => prodP A τ (addLow S K) k * cexp (c * Q k ^ 6)) M D B) {k : ℂ}
    (hk : k.im ≤ 0) (hk0 : k ≠ 0) :
    analyticOrderAt (fun k => ω k * D k) k = addLow S K k := by
  have dD := hDB.dD
  have dω := hω.dω
  have dφ := differentiable_phi hA hτ
  have hω0 : ω k ≠ 0 := fun h0 => by
    have := hω.prod k
    rw [h0, zero_mul, zero_mul] at this
    exact hk0 (by simpa using this.symm)
  have hDn : D (-k) ≠ 0 := by
    obtain ⟨C, -, hC⟩ := hDB.asymD
    exact (hC (-k) (by simpa using hk)).1
  have hφn : phi A τ (addLow S K) (-k) ≠ 0 := phi_ne_zero hA hτ (by
    by_contra h; have := hτ.low _ h; simp at this; linarith)
  have e1 : analyticOrderAt (fun k => ω k * D k) k = analyticOrderAt D k := by
    rw [funext fun k => mul_comm (ω k) (D k)]
    exact order_mul_ne (dD.analyticAt k) (dω.analyticAt k) hω0
  have e2 : analyticOrderAt (fun k => D k * D (-k)) k = analyticOrderAt D k :=
    order_mul_ne (dD.analyticAt k)
      ((by fun_prop : Differentiable ℂ fun k => D (-k)).analyticAt k) hDn
  rw [e1, ← e2, funext hDB.hD, order_mul_ne
    ((by unfold prodP; fun_prop : Differentiable ℂ (prodP A τ (addLow S K))).analyticAt k)
    ((by fun_prop : Differentiable ℂ fun k => cexp (c * Q k ^ 6)).analyticAt k)
    (Complex.exp_ne_zero _)]
  unfold prodP
  rw [order_mul_ne (dφ.analyticAt k)
    ((by fun_prop : Differentiable ℂ fun k => phi A τ (addLow S K) (-k)).analyticAt k) hφn]
  exact order_phi hA hτ k

theorem prod_sub_ne {z : ℂ} (hz : ∀ κ ∈ K, z ≠ κ * I) : ∏ κ ∈ K, (z - (κ : ℂ) * I) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun κ hκ => sub_ne_zero.2 (hz κ hκ)

theorem injective_I : Function.Injective fun κ : ℝ => (κ : ℂ) * I := fun a b h => by
  simpa using h

/-- The order of the zeros of `w`. -/
theorem order_w (hS : InLowerHalfPlane S) (hpos : ∀ κ ∈ K, 0 < κ) {w w₀ : ℂ → ℂ}
    (dw : Differentiable ℂ w) (dw₀ : Differentiable ℂ w₀)
    (hw : ∀ k, w k * ∏ κ ∈ K, (k + κ * I) = w₀ k * ∏ κ ∈ K, (k - κ * I))
    (hup : ∀ k : ℂ, 0 < k.im → w₀ k ≠ 0)
    (hlow : ∀ k : ℂ, k.im ≤ 0 → k ≠ 0 → analyticOrderAt w₀ k = addLow S K k) {k : ℂ} (hk0 : k ≠ 0) :
    analyticOrderAt w k = addEigen S K k := by
  classical
  have d1 : Differentiable ℂ fun k => ∏ κ ∈ K, (k + (κ : ℂ) * I) :=
    Differentiable.fun_finsetProd fun i _ => by fun_prop
  have d2 : Differentiable ℂ fun k => ∏ κ ∈ K, (k - (κ : ℂ) * I) :=
    Differentiable.fun_finsetProd fun i _ => by fun_prop
  have eI : ∀ k : ℂ, (k.re = 0 ∧ k.im ∈ K) ↔ ∃ κ ∈ K, k = (κ : ℂ) * I := fun k =>
    ⟨fun h => ⟨k.im, h.2, by apply Complex.ext <;> simp [h.1]⟩, by rintro ⟨κ, h, rfl⟩; simpa using h⟩
  rcases lt_or_ge 0 k.im with hk | hk
  · -- upper half-plane
    have hn : ∏ κ ∈ K, (k + (κ : ℂ) * I) ≠ 0 := Finset.prod_ne_zero_iff.2 fun κ hκ h => by
      have := congrArg im h; simp at this; linarith [hpos κ hκ]
    have h1 := order_mul_ne (dw.analyticAt k) (d1.analyticAt k) hn
    have h2 := order_mul_ne (d2.analyticAt k) (dw₀.analyticAt k) (hup k hk)
    rw [← h1, funext hw, funext fun k => mul_comm (w₀ k) _, h2]
    have hS0 : S k = 0 := by by_contra h; linarith [hS k h]
    obtain ⟨h3, h4⟩ := order_prod_sub K injective_I k
    unfold addEigen
    rw [hS0, zero_add]
    split_ifs with h5
    · rw [h4 ((eI k).1 h5)]; rfl
    · rw [h3 fun κ hκ h => h5 ((eI k).2 ⟨κ, hκ, h⟩)]; rfl
  · have hn : ∏ κ ∈ K, (k - (κ : ℂ) * I) ≠ 0 := prod_sub_ne fun κ hκ h => by
      have := congrArg im h; simp at this; linarith [hpos κ hκ]
    have h1 := analyticOrderAt_mul (dw.analyticAt k) (d1.analyticAt k)
    have h2 := order_mul_ne (dw₀.analyticAt k) (d2.analyticAt k) hn
    change analyticOrderAt (fun k => w k * ∏ κ ∈ K, (k + (κ : ℂ) * I)) k = _ at h1
    rw [funext hw, h2, hlow k hk hk0] at h1
    have h0 : ¬ (k.re = 0 ∧ k.im ∈ K) := fun h => by linarith [hpos _ h.2]
    have hinj : Function.Injective fun κ : ℝ => -((κ : ℂ) * I) := fun a b h => by simpa using h
    obtain ⟨h3, h4⟩ := order_prod_sub K hinj k
    simp only [sub_neg_eq_add] at h3 h4
    have eI' : (k.re = 0 ∧ -k.im ∈ K) ↔ ∃ κ ∈ K, k = -((κ : ℂ) * I) :=
      ⟨fun h => ⟨-k.im, h.2, by apply Complex.ext <;> simp [h.1]⟩,
        by rintro ⟨κ, h, rfl⟩; simpa using h⟩
    unfold addEigen
    rw [ite_eq_right h0, add_zero]
    unfold addLow at h1
    split_ifs at h1 with h5
    · rw [h4 (eI'.1 h5)] at h1
      have h6 : analyticOrderAt w k ≠ ⊤ := by rintro h6; rw [h6] at h1; simp at h1
      lift analyticOrderAt w k to ℕ using h6 with n hn
      norm_cast at h1 ⊢
      omega
    · rw [h3 fun κ hκ h => h5 (eI'.2 ⟨κ, hκ, h⟩), add_zero, add_zero] at h1
      exact h1.symm

/-- **The main construction.** For all large `c` there are scattering data with the zeros `S ⊔ iK`. -/
theorem exists_built (hA : Cut t₀ T A h a) (hτ : Scale (addLow S K) τ)
    (hS : InLowerHalfPlane S) (hpos : ∀ κ ∈ K, 0 < κ) (hω : OmE T ω M) (hQ : QF (T / 6) Q θ)
    (hωs : ∀ y : ℝ, 0 < y → 0 < (ε : ℝ) * (ω (-(y * I))).re) (hp : ParityCondition S K ε) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, c₀ ≤ c → ∃ w b D B : ℂ → ℂ,
      Built S K (prodP A τ (addLow S K)) ω M Q c w b D B := by
  classical
  have hP : Num (prodP A τ (addLow S K)) := num_phi hA hτ
  have hgap : ∀ t, ∃ y : ℝ, t ∈ K ∧ (∃ κ ∈ K, t < κ) → t < y ∧ (∀ κ ∈ K, t < κ → y < κ) ∧ y ≠ 1 ∧
      0 < (ω (-(y * I))).re * (prodP A τ (addLow S K) (y * I)).re := fun t => by
    by_cases ht : t ∈ K ∧ ∃ κ ∈ K, t < κ
    · obtain ⟨y, hy⟩ := exists_gap_point hA hτ hS hpos hω.dω hωs hp ht.1 ht.2
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose y hy using hgap
  set F := (K.filter fun t => ∃ κ ∈ K, t < κ).image y
  obtain ⟨c₀, hc₀, hc⟩ := exists_family hA.T_pos hω hP hQ F (fun z hz => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
    rw [Finset.mem_filter] at ht
    obtain ⟨h1, -, h2, h3⟩ := hy t ht
    exact ⟨(hpos t ht.1).trans h1, h2, h3⟩)
  refine ⟨c₀, hc₀, fun c hcc => ?_⟩
  obtain ⟨D, B, hDB, hpG, hB⟩ := hc c hcc
  have hdec := dec_G_sub hA.T_pos hω hP hQ c
  have hPre := hDB.pre hω.toOm fun Y => by
    obtain ⟨C, -, hC⟩ := hdec Y; exact ⟨C, hC⟩
  have hlow := fun (k : ℂ) (hk : k.im ≤ 0) (hk0 : k ≠ 0) => order_low hA hτ hω hQ.dQ hDB hk hk0
  have dw₀ := hPre.dw
  have hz : ∀ κ ∈ K, (fun k => ω k * D k) (-(κ * I)) = 0 := fun κ hκ => by
    have h0 := hpos κ hκ
    have h1 := hlow (-(κ * I)) (by simp; exact h0.le) (by simp [h0.ne'])
    by_contra h2
    rw [(dw₀.analyticAt _).analyticOrderAt_eq_zero.2 h2] at h1
    have : addLow S K (-(κ * I)) ≠ 0 := by simp [addLow, hκ]
    exact this (by exact_mod_cast h1.symm)
  obtain ⟨w, b, hd, hb, hw, C, R, hC, hCR⟩ := hPre.addEigen hpos hz fun t ht hex => by
    obtain ⟨h1, h2, -, -⟩ := hy t ⟨ht, hex⟩
    exact ⟨y t, h1, h2, hB _ (Finset.mem_image_of_mem y (Finset.mem_filter.2 ⟨ht, hex⟩))⟩
  have hD0 : D 0 ≠ 0 := by
    obtain ⟨C, -, hC⟩ := hDB.asymD; exact (hC 0 (by simp)).1
  have hprod : w 1 * w (-1) = ω 1 * ω (-1) *
      (prodP A τ (addLow S K) 1 * cexp (c * Q 1 ^ 6)) := by
    have h1 := hw 1
    have h2 := hw (-1)
    have n1 : ∏ κ ∈ K, ((1 : ℂ) + κ * I) ≠ 0 := Finset.prod_ne_zero_iff.2 fun κ _ h => by
      have := congrArg re h; simp at this
    have n2 : ∏ κ ∈ K, ((-1 : ℂ) + κ * I) ≠ 0 := Finset.prod_ne_zero_iff.2 fun κ _ h => by
      have := congrArg re h; simp at this
    have e : (∏ κ ∈ K, ((1 : ℂ) - κ * I)) * ∏ κ ∈ K, ((-1 : ℂ) - κ * I) =
        (∏ κ ∈ K, ((1 : ℂ) + κ * I)) * ∏ κ ∈ K, ((-1 : ℂ) + κ * I) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun κ _ => by ring
    have h3 := hDB.hD 1
    refine mul_right_cancel₀ (mul_ne_zero n1 n2) ?_
    calc _ = (w 1 * ∏ κ ∈ K, ((1 : ℂ) + κ * I)) * (w (-1) * ∏ κ ∈ K, ((-1 : ℂ) + κ * I)) := by ring
      _ = ω 1 * ω (-1) * (D 1 * D (-1)) *
          ((∏ κ ∈ K, ((1 : ℂ) - κ * I)) * ∏ κ ∈ K, ((-1 : ℂ) - κ * I)) := by rw [h1, h2]; ring
      _ = _ := by rw [e, h3]
  refine ⟨w, b, D, B, hd, hb, hDB, fun k hk => order_w hS hpos hd.dw dw₀ hw hPre.ne hlow hk,
    ?_, fun h0 => ?_, by rw [hprod]; ring, C, R, hC, hCR⟩
  · have h1 := hw 0
    have n1 : ∏ κ ∈ K, ((0 : ℂ) + κ * I) ≠ 0 := Finset.prod_ne_zero_iff.2 fun κ hκ => by
      have := (hpos κ hκ).ne'; simpa using this
    have n2 : ∏ κ ∈ K, ((0 : ℂ) - κ * I) ≠ 0 := Finset.prod_ne_zero_iff.2 fun κ hκ => by
      have := (hpos κ hκ).ne'; simpa using this
    constructor
    · intro h2; rw [h2, zero_mul] at h1
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h1.symm).resolve_right n2)).resolve_right hD0
    · intro h2; simp only [h2, zero_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_right n1
  · have h1 := hd.unit 1
    have h2 := hω.prod 1
    have h3 := hpG 1
    rw [hprod, h0, zero_mul, sub_zero] at h1
    have h4 : ω 1 * ω (-1) ≠ 0 := fun h => by rw [h, zero_mul] at h2; norm_num at h2
    have h5 := mul_left_cancel₀ h4 (h1.trans h2.symm)
    simp only [ofReal_one] at h3
    rw [h5, sub_self] at h3
    simp at h3

end ResonanceSets
