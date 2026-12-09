import Mathlib

open Matrix

/-- Lemma 1 (normalization): for Hermitian spin operators `J_x, J_y, J_z` (indices 0,1,2)
obeying `[J_a, J_b] = i Σ_c ε_{abc} J_c` and with Casimir `Σ_a J_a^2 = C·1`, put
`S_{ab} = (J_aJ_b + J_bJ_a)/2`, `Q_{ab} = S_{ab} - (C/3) δ_{ab} 1`; then
`Σ_{a,b} Q_{ab}^2 = C(4C-3)/6 · 1`. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (J : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (C : ℝ),
    (∀ a, (J a).IsHermitian) →
    J 0 * J 1 - J 1 * J 0 = Complex.I • J 2 →
    J 1 * J 2 - J 2 * J 1 = Complex.I • J 0 →
    J 2 * J 0 - J 0 * J 2 = Complex.I • J 1 →
    ∑ a, J a * J a = (C : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) →
    let Q : Fin 3 → Fin 3 → Matrix (Fin n) (Fin n) ℂ := fun a b =>
      (1 / 2 : ℂ) • (J a * J b + J b * J a)
        - (if a = b then (C : ℂ) / 3 else 0) • (1 : Matrix (Fin n) (Fin n) ℂ)
    ∑ a, ∑ b, Q a b * Q a b = ((C : ℂ) * (4 * C - 3) / 6) • (1 : Matrix (Fin n) (Fin n) ℂ)
