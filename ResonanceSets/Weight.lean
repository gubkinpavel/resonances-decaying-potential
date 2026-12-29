module

public import ResonanceSets.CutStrip
public import ResonanceSets.QFun

/-!
# Factorization with a rational weight

For a function `P` with prescribed zeros we factor `G = P e^{cQ⁶}` and `G - M` for every large `c`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Filter Topology Complex Set

namespace ResonanceSets

namespace StripO

variable {n : ℕ} {f g : ℂ → ℂ}

theorem mul_one_add (hf : StripO n fun k => f k - 1) (hg : StripO n fun k => g k - 1) :
    StripO n fun k => f k * g k - 1 :=
  (((hf.mul hg).mono (Nat.le_add_right n n)).add (hf.add hg)).congr fun k => by ring

theorem pow_one_add (hf : StripO n fun k => f k - 1) (m : ℕ) : StripO n fun k => f k ^ m - 1 := by
  induction m with
  | zero => intro Y; exact ⟨0, le_rfl, fun k _ => by simp⟩
  | succ m ih => exact (ih.mul_one_add hf).congr fun k => by rw [pow_succ]

theorem zero_of_sub_one (hf : StripO n fun k => f k - 1) : StripO 0 f :=
  ((hf.mono (Nat.zero_le n)).add (const 1)).congr fun k => by ring

/-- Multiplication by the rational weight. -/
theorem mul_weight (hf : StripO (n + 12) f) : StripO n fun k => f k * (1 + k ^ 2) ^ 6 := fun Y => by
  obtain ⟨C, h0, hC⟩ := hf Y
  refine ⟨C, h0, fun k hk => ?_⟩
  have h1 : ‖(1 + k ^ 2) ^ 6‖ ≤ (1 + ‖k‖) ^ 12 := by
    have h2 : ‖1 + k ^ 2‖ ≤ (1 + ‖k‖) ^ 2 := by
      have := norm_add_le 1 (k ^ 2)
      rw [norm_one, norm_pow] at this
      nlinarith [norm_nonneg k]
    rw [norm_pow, show 12 = 2 * 6 by rfl, pow_mul]
    gcongr
  rw [norm_mul]
  calc _ ≤ C * ((1 + ‖k‖) ^ (n + 12))⁻¹ * (1 + ‖k‖) ^ 12 := by gcongr; exact hC k hk
    _ = _ := by rw [pow_add]; field_simp

end StripO

/-- A function with prescribed zeros: even, symmetric, positive on `ℝ`, and tending to one. -/
structure Num (P : ℂ → ℂ) : Prop where
  dP : Differentiable ℂ P
  eP : ∀ k, P (-k) = P k
  sP : ∀ k, P (-conj k) = conj (P k)
  pos : ∀ u : ℝ, 0 < (P u).re
  dec : StripO 15 fun k => P k - 1

/-- An even symmetric function is real on the real line. -/
theorem real_of_even {g : ℂ → ℂ} (he : ∀ k, g (-k) = g k) (hs : ∀ k, g (-conj k) = conj (g k))
    (u : ℝ) : ((g u).re : ℂ) = g u := by
  have := hs u
  rw [conj_ofReal, he] at this
  exact conj_eq_iff_re.1 this.symm

theorem Num.lower {P : ℂ → ℂ} (hP : Num P) : ∃ m : ℝ, 0 < m ∧ ∀ u : ℝ, m ≤ (P u).re := by
  obtain ⟨C, h0, hC⟩ := hP.dec 0
  have hc : Continuous fun u : ℝ => (P u).re := by have := hP.dP.continuous; fun_prop
  obtain ⟨u₀, -, hu₀⟩ := isCompact_Icc.exists_isMinOn (s := Icc (-(2 * C)) (2 * C))
    ⟨0, by constructor <;> linarith⟩ hc.continuousOn
  refine ⟨min (P u₀).re (1 / 2), lt_min (hP.pos u₀) (by norm_num), fun u => ?_⟩
  by_cases hu : u ∈ Icc (-(2 * C)) (2 * C)
  · exact (min_le_left _ _).trans (hu₀ hu)
  · refine (min_le_right _ _).trans ?_
    have h1 : 2 * C < |u| := by
      by_contra h; exact hu (abs_le.1 (not_lt.1 h))
    have h2 := hC u (by simp)
    have h3 : ‖P u - 1‖ ≤ C * (1 + |u|)⁻¹ := h2.trans (by
      rw [norm_real, Real.norm_eq_abs]
      gcongr
      exact le_self_pow₀ (by linarith [abs_nonneg u]) (by norm_num))
    have h4 : C * (1 + |u|)⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
    have h5 := (abs_le.1 (abs_re_le_norm (P u - 1))).1
    rw [sub_re, one_re] at h5
    linarith

section

variable {T : ℝ} {ω M P Q θ : ℂ → ℂ}

theorem QF.decQ (hQ : QF (T / 6) Q θ) (c : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℂ,
    ‖(c : ℂ) * Q k ^ 6‖ ≤ C * Real.exp (T * |k.im|) * ((1 + ‖k‖) ^ 12)⁻¹ := by
  obtain ⟨C, h0, hC⟩ := hQ.growth
  refine ⟨|c| * C ^ 6, by positivity, fun k => ?_⟩
  have h1 := pow_le_pow_left₀ (by positivity) (hC k) 6
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), norm_mul, norm_pow, norm_real, Real.norm_eq_abs]
  calc _ = |c| * ((1 + ‖k‖) ^ 2 * ‖Q k‖) ^ 6 := by ring
    _ ≤ |c| * (C * Real.exp (T / 6 * |k.im|)) ^ 6 := by gcongr
    _ = _ := by
      rw [mul_pow, ← Real.exp_natCast_mul]; push_cast
      rw [show (6 : ℝ) * (T / 6 * |k.im|) = T * |k.im| by ring]; ring

variable (hT : 0 < T) (hω : OmE T ω M) (hP : Num P) (hQ : QF (T / 6) Q θ) (c : ℝ)
include hT hP hQ

theorem dec_G : (StripO 12 fun k => P k * cexp (c * Q k ^ 6) - 1) ∧
    StripO 24 fun k => cexp (c * Q k ^ 6) - 1 - c * Q k ^ 6 := by
  obtain ⟨C, h0, hC⟩ := hQ.decQ c
  obtain ⟨-, h2, h3⟩ := StripE.of_exp h0 hC
  exact ⟨(hP.dec.mono (by norm_num)).mul_one_add (h2.stripO hT.le), h3.stripO hT.le⟩

include hω

theorem dec_G_sub : StripO 12 fun k => P k * cexp (c * Q k ^ 6) - M k :=
  ((dec_G hT hP hQ c).1.sub ((hω.decM 12).stripO hT.le)).congr fun k => by ring

theorem dec_weight (hc : c ≠ 0) : StripO 3 fun k =>
    (P k * cexp (c * Q k ^ 6) - M k) * (1 + k ^ 2) ^ 6 / c - 1 := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have h1 : StripO 15 fun k => (P k - 1) - (M k - 1) +
      P k * (cexp (c * Q k ^ 6) - 1 - c * Q k ^ 6) :=
    (hP.dec.sub ((hω.decM 15).stripO hT.le)).add
      ((hP.dec.zero_of_sub_one.mul (dec_G hT hP hQ c).2).mono (by norm_num))
  have h2 : StripO 3 fun k => (1 - θ k) - 1 := hQ.decθ.neg.congr fun k => by ring
  refine (((StripO.mul_weight (n := 3) h1).const_mul (c : ℂ)⁻¹).add
    ((hP.dec.mono (by norm_num)).mul_one_add (h2.pow_one_add 6))).congr fun k => ?_
  rw [← hQ.eq]
  field_simp
  ring

/-- Positivity of `G - M` on the real line for large `c`. -/
theorem exists_pos : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, c₀ ≤ c → ∀ u : ℝ,
    0 < (P u * cexp (c * Q u ^ 6)).re ∧ 0 < (P u * cexp (c * Q u ^ 6) - M u).re := by
  obtain ⟨m, hm, hmP⟩ := hP.lower
  obtain ⟨c₁, hc₁, hQ1⟩ := hQ.real
  obtain ⟨C, hC0, hC⟩ := ((hω.decM 12).stripO hT.le).sub (hP.dec.mono (by norm_num)) 0
  refine ⟨C / (m * c₁ ^ 6) + 1, by positivity, fun c hc u => ?_⟩
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have rQ := real_of_even hQ.even hQ.sym u
  have rP := real_of_even hP.eP hP.sP u
  have rM := real_of_even hω.eM hω.sM u
  have hq : c₁ * ((1 + |u|) ^ 2)⁻¹ ≤ (Q u).re := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm]
    have h1 : 0 ≤ (Q u).re := by
      by_contra h
      have := hQ1 u
      nlinarith [sq_nonneg u]
    refine (hQ1 u).trans (mul_le_mul_of_nonneg_right ?_ h1)
    nlinarith [abs_nonneg u, sq_abs u]
  have hq6 : c₁ ^ 6 * ((1 + |u|) ^ 12)⁻¹ ≤ (Q u).re ^ 6 := by
    calc _ = (c₁ * ((1 + |u|) ^ 2)⁻¹) ^ 6 := by rw [mul_pow, inv_pow, ← pow_mul]
      _ ≤ _ := by gcongr
  have e : P u * cexp (c * Q u ^ 6) = (((P u).re * Real.exp (c * (Q u).re ^ 6) : ℝ) : ℂ) := by
    push_cast; rw [rQ, rP]
  have h2 : (M u).re - (P u).re ≤ C * ((1 + |u|) ^ 12)⁻¹ := by
    have h3 := hC u (by simp)
    rw [norm_real, Real.norm_eq_abs] at h3
    have h4 := (re_le_norm _).trans h3
    simp only [sub_re, one_re] at h4
    linarith
  have h5 : 1 + c * (Q u).re ^ 6 ≤ Real.exp (c * (Q u).re ^ 6) := by
    rw [add_comm]; exact Real.add_one_le_exp _
  have hPu := hP.pos u
  rw [e]
  refine ⟨by rw [ofReal_re]; positivity, ?_⟩
  rw [sub_re, ofReal_re]
  have h6 : C < m * (c * c₁ ^ 6) := by
    have : C / (m * c₁ ^ 6) < c := by linarith
    rw [div_lt_iff₀ (by positivity)] at this
    linarith
  have h7 : 0 < ((1 + |u|) ^ 12)⁻¹ := by positivity
  calc (0 : ℝ) < (m * (c * c₁ ^ 6) - C) * ((1 + |u|) ^ 12)⁻¹ := mul_pos (by linarith) h7
    _ = m * (c * (c₁ ^ 6 * ((1 + |u|) ^ 12)⁻¹)) - C * ((1 + |u|) ^ 12)⁻¹ := by ring
    _ ≤ (P u).re * (c * (Q u).re ^ 6) - ((M u).re - (P u).re) := by
        have := hmP u
        gcongr
    _ = (P u).re * (1 + c * (Q u).re ^ 6) - (M u).re := by ring
    _ ≤ _ := by gcongr

/-- The factorization for all large `c`, with prescribed signs at finitely many points. -/
theorem exists_family (F : Finset ℝ)
    (hF : ∀ y ∈ F, 0 < y ∧ y ≠ 1 ∧ 0 < (ω (-(y * I))).re * (P (y * I)).re) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, c₀ ≤ c → ∃ D B : ℂ → ℂ,
      DB (fun k => P k * cexp (c * Q k ^ 6)) M D B ∧
        (∀ u : ℝ, 0 < (P u * cexp (c * Q u ^ 6) - M u).re) ∧ ∀ y ∈ F, 0 < (ω (-(y * I)) * B (y * I)).re := by
  obtain ⟨c₁, hc₁, h1⟩ := exists_pos hT hω hP hQ
  set r : ℝ → ℝ := fun y => |(ω (-(y * I))).re * (M (y * I)).re| /
    ((ω (-(y * I))).re * (P (y * I)).re * (Q (y * I)).re ^ 6)
  have hr : ∀ y ∈ F, 0 ≤ r y := fun y hy => by
    obtain ⟨h2, h3, h4⟩ := hF y hy
    have := hQ.axis y h2 h3
    positivity
  refine ⟨c₁ + ∑ y ∈ F, r y, by have := Finset.sum_nonneg hr; linarith, fun c hc => ?_⟩
  have hc1 : c₁ ≤ c := by have := Finset.sum_nonneg hr; linarith
  have hc0 : 0 < c := hc₁.trans_le hc1
  have dP := hP.dP
  have dQ := hQ.dQ
  have sG : ∀ k, (fun k => P k * cexp (c * Q k ^ 6)) (-conj k) =
      conj ((fun k => P k * cexp (c * Q k ^ 6)) k) := fun k => by
    simp only [hP.sP, hQ.sym, map_mul, ← exp_conj, map_pow, conj_ofReal]
  obtain ⟨D, B, hDB⟩ := exists_DB (G := fun k => P k * cexp (c * Q k ^ 6)) (M := M) (by fun_prop)
    hω.dM (fun k => by simp only [hP.eP, hQ.even]) hω.eM sG hω.sM
    (fun u => (h1 c hc1 u).1) ((dec_G hT hP hQ c).1.mono (by norm_num)).dec3 hc0
    (fun u => (h1 c hc1 u).2) (dec_weight hT hω hP hQ c hc0.ne').dec3
  refine ⟨D, B, hDB, fun u => (h1 c hc1 u).2, fun y hy => ?_⟩
  obtain ⟨h2, h3, h4⟩ := hF y hy
  have hq := hQ.axis y h2 h3
  have rQ := real_of_sym hQ.sym y
  have rP := real_of_sym hP.sP y
  have e : (P (y * I) * cexp (c * Q (y * I) ^ 6)) =
      (((P (y * I)).re * Real.exp (c * (Q (y * I)).re ^ 6) : ℝ) : ℂ) := by
    push_cast; rw [rQ, rP]
  have e2 := congrArg re (hDB.hB (y * I))
  rw [e, sub_re, ofReal_re, show -((y : ℂ) * I) = ((-y : ℝ) : ℂ) * I by push_cast; ring,
    mul_re_of_sym hDB.sB hDB.sB] at e2
  have h5 : 0 < (B (((-y : ℝ) : ℂ) * I)).re := by
    have := hDB.posB y h2.le
    rwa [show -((y : ℂ) * I) = ((-y : ℝ) : ℂ) * I by push_cast; ring] at this
  rw [show -((y : ℂ) * I) = ((-y : ℝ) : ℂ) * I by push_cast; ring] at h4 ⊢
  rw [mul_re_of_sym hω.sω hDB.sB]
  refine pos_of_mul_pos_left (b := (B (((-y : ℝ) : ℂ) * I)).re) ?_ h5.le
  rw [mul_assoc, e2]
  set x := (ω (((-y : ℝ) : ℂ) * I)).re
  set p := (P (y * I)).re
  set q := (Q (y * I)).re
  have h6 : |x * (M (y * I)).re| < x * p * (c * q ^ 6) := by
    have h7 : r y ≤ ∑ y ∈ F, r y := Finset.single_le_sum hr hy
    have h8 : r y < c := by linarith
    have h9 : r y = |x * (M (y * I)).re| / (x * p * q ^ 6) := by
      simp only [r, x, p, q]
      rw [show -((y : ℂ) * I) = ((-y : ℝ) : ℂ) * I by push_cast; ring]
    rw [h9, div_lt_iff₀ (by positivity)] at h8
    linarith
  have h7 : c * q ^ 6 ≤ Real.exp (c * q ^ 6) := by linarith [Real.add_one_le_exp (c * q ^ 6)]
  have h8 := mul_le_mul_of_nonneg_left h7 h4.le
  have h9 := le_abs_self (x * (M (y * I)).re)
  calc (0 : ℝ) < x * p * Real.exp (c * q ^ 6) - x * (M (y * I)).re := by linarith
    _ = _ := by ring

end

end ResonanceSets
