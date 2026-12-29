module

public import Mathlib

/-!
# Definitions used in the statements

This file is generated from `scripts/Statements.lean.in` by `scripts/generate-statements.py`.
It contains exactly the definitions of `Challenge.lean`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex

namespace ResonanceSets
/-! ### Potentials and solutions -/

/-- `V` is superexponentially decreasing, (1.2): `V ∈ L¹_loc(ℝ)` and for every `N > 0` there are
`C` and `X` with `|V(x)| ≤ C e^{-N|x|}` for almost all `|x| ≥ X`. -/
def SuperexpDecreasing (V : ℝ → ℝ) : Prop :=
  LocallyIntegrable V ∧ ∀ N : ℝ, 0 < N → ∃ C X : ℝ, ∀ᵐ x : ℝ, X ≤ |x| →
    |V x| ≤ C * Real.exp (-N * |x|)

/-- `V` has compact support as an element of `L¹_loc(ℝ)`: it vanishes almost everywhere outside
a bounded interval. -/
def EssCompactSupport (V : ℝ → ℝ) : Prop := ∃ R : ℝ, ∀ᵐ x : ℝ, R ≤ |x| → V x = 0

/-- `f` solves `-f'' + V f = E f`. Since `V` is only locally integrable, this means that `f` is
continuously differentiable and `f'` is an antiderivative of `(V - E) f`. -/
def IsSolution (V : ℝ → ℝ) (E : ℂ) (f : ℝ → ℂ) : Prop :=
  ContDiff ℝ 1 f ∧ ∀ a b : ℝ, deriv f b - deriv f a = ∫ x in a..b, ((V x : ℂ) - E) * f x

/-- `E` is an eigenvalue of the operator `-d²/dx² + V` in `L²(ℝ)`: the equation `-f'' + V f = E f`
has a nonzero square integrable solution. -/
def IsEigenvalue (V : ℝ → ℝ) (E : ℝ) : Prop :=
  ∃ f : ℝ → ℂ, f ≠ 0 ∧ IsSolution V E f ∧ MemLp f 2

/-- The operator `-d²/dx² + V` in `L²(ℝ)` has no eigenvalues. -/
def NoEigenvalues (V : ℝ → ℝ) : Prop := ∀ E : ℝ, ¬ IsEigenvalue V E

/-! ### Jost solutions and the Jost function -/

/-- `f = f₊(·,k)`: the solution of (1.1), `-f'' + V f = k² f`, with `f(x) = e^{ikx} (1 + o(1))` as
`x → +∞`. -/
def IsJostPlus (V : ℝ → ℝ) (k : ℂ) (f : ℝ → ℂ) : Prop :=
  IsSolution V (k ^ 2) f ∧ Tendsto (fun x : ℝ => f x * cexp (-I * k * x)) atTop (𝓝 1)

/-- `f = f₋(·,k)`: the solution of (1.1), `-f'' + V f = k² f`, with `f(x) = e^{-ikx} (1 + o(1))`
as `x → -∞`. -/
def IsJostMinus (V : ℝ → ℝ) (k : ℂ) (f : ℝ → ℂ) : Prop :=
  IsSolution V (k ^ 2) f ∧ Tendsto (fun x : ℝ => f x * cexp (I * k * x)) atBot (𝓝 1)

/-- The Wronskian `W(u,v) = u v' - u' v` at the point `0`. For two solutions of the same equation
the Wronskian does not depend on the point. -/
def wronskian (u v : ℝ → ℂ) : ℂ := u 0 * deriv v 0 - deriv u 0 * v 0

/-- `w` is the Jost function of `V`: the entire function with `w(k) = W(f₋(·,k), f₊(·,k))` for
`Im k ≥ 0`, where the Jost solutions are determined by their asymptotics. In the lower half-plane
`w` is the analytic continuation. -/
def IsJostFunction (V : ℝ → ℝ) (w : ℂ → ℂ) : Prop :=
  Differentiable ℂ w ∧ ∀ k : ℂ, 0 ≤ k.im → ∃ fm fp : ℝ → ℂ,
    IsJostMinus V k fm ∧ IsJostPlus V k fp ∧ w k = wronskian fm fp

/-- The Jost function `w_V`. It is chosen by its defining property `IsJostFunction`; by
`jostFunction_spec` there is exactly one such function when `V` is superexponentially
decreasing. -/
def jostFunction (V : ℝ → ℝ) : ℂ → ℂ := Classical.epsilon (IsJostFunction V)

/-- `B` is the coefficient (2.2): it is analytic on `ℂ ∖ {0}` and
`B(k) = -W(f₋(·,k), f₊(·,-k)) / (2ik)` for real `k ≠ 0`. The value at zero, where `B` may have a
pole, is set to be zero. -/
def IsReflectionNumerator (V : ℝ → ℝ) (B : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ B {0}ᶜ ∧ B 0 = 0 ∧ ∀ k : ℝ, k ≠ 0 → ∃ fm fp : ℝ → ℂ,
    IsJostMinus V k fm ∧ IsJostPlus V (-k) fp ∧ B k = -wronskian fm fp / (2 * I * k)

/-- The coefficient `B_V`. With `D = w/(2ik)`, the quotient `B/D` is the right reflection
coefficient. By `jostB_spec` there is exactly one function with the defining property when `V` is
superexponentially decreasing. -/
def jostB (V : ℝ → ℝ) : ℂ → ℂ := Classical.epsilon (IsReflectionNumerator V)

/-! ### Resonance sets -/

/-- The multiplicity of `k` in the multiset `Res V` of the nonzero zeros of the Jost function. -/
def resonanceMult (V : ℝ → ℝ) (k : ℂ) : ℕ∞ :=
  if k = 0 then 0 else analyticOrderAt (jostFunction V) k

/-- `Res V = S`, where the multiset `S` is given by its multiplicity function. -/
def HasResonanceSet (V : ℝ → ℝ) (S : ℂ → ℕ) : Prop := ∀ k : ℂ, resonanceMult V k = S k

/-- The multiset `S` lies in the open lower half-plane. -/
def InLowerHalfPlane (S : ℂ → ℕ) : Prop := ∀ z : ℂ, S z ≠ 0 → z.im < 0

/-- The two conditions of Theorem 1.1 on a multiset in the lower half-plane: `S = -S̄`, and `S` has
finitely many points with `Im λ > -N` for every `N`. -/
def Admissible (S : ℂ → ℕ) : Prop :=
  (∀ z : ℂ, S (-conj z) = S z) ∧ ∀ N : ℝ, {z : ℂ | S z ≠ 0 ∧ -N < z.im}.Finite

/-- Backus' conjecture (Conjecture 1.4 of Backus, *The Breit-Wigner series for noncompactly
supported potentials on the line*, 2020) for real potentials: the Breit-Wigner series
`-∑ Im λ / |λ|²` over the nonzero resonances, with multiplicities, converges if and only if `V`
has compact support. All but finitely many resonances lie in the lower half-plane, so convergence
is the same as absolute convergence. Backus also allows complex potentials; the restriction to
real ones weakens the conjecture and so strengthens its negation. -/
def BackusConjecture : Prop :=
  ∀ V : ℝ → ℝ, SuperexpDecreasing V →
    ((Summable fun k : ℂ => ((resonanceMult V k).toNat : ℝ) * (-k.im / ‖k‖ ^ 2)) ↔
      EssCompactSupport V)

/-! ### Data with eigenvalues -/

/-- The multiset `S ⊔ {iκ : κ ∈ K}`. -/
def addEigen (S : ℂ → ℕ) (K : Finset ℝ) (z : ℂ) : ℕ :=
  S z + if z.re = 0 ∧ z.im ∈ K then 1 else 0

/-- `n_S(y) = #{κ ∈ K : κ < y} + ∑_{0<β<y} m_S(-iβ)`. The sum is finite for admissible `S`. -/
def axisCount (S : ℂ → ℕ) (K : Finset ℝ) (y : ℝ) : ℕ :=
  (K.filter (· < y)).card + ∑ᶠ β ∈ Set.Ioo 0 y, S (-(β * I))

/-- Condition (8.1): between any two neighbouring points `κ' < κ` of `K` there is `y` with
`-iy ∉ S` and `ε (-1)^{n_S(y)} = 1`. -/
def ParityCondition (S : ℂ → ℕ) (K : Finset ℝ) (ε : ℤ) : Prop :=
  ∀ κ' ∈ K, ∀ κ ∈ K, κ' < κ → (∀ t ∈ K, ¬ (κ' < t ∧ t < κ)) →
    ∃ y : ℝ, κ' < y ∧ y < κ ∧ S (-(y * I)) = 0 ∧ ε * (-1) ^ axisCount S K y = 1

end ResonanceSets
