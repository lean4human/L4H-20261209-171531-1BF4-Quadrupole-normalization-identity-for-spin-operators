import Target

/-!
The identity is checked in any ring `R` that is a `ℂ`-algebra, with `J 0, J 1, J 2 : R`.
Write `T` for `∑ a b, J a J b J a J b` and `U` for `∑ a b, J a J b J b J a`.

* Expanding the squares gives `∑ a b, Q a b ^ 2 = T / 2 + U / 2 - (2C/3) ∑ a, J a ^ 2 + C ^ 2 / 3`.
* `U = ∑ a, J a (∑ b, J b ^ 2) J a = C ^ 2` by the Casimir relation.
* `T = (∑ a, J a ^ 2) ^ 2 - W` with `W = ∑ a ≠ b, J a [J a, J b] J b`. The commutation relations turn
  `W` into `-i ^ 2 ∑ a, J a ^ 2 = C`, so `T = C ^ 2 - C`.

Together the sum is `(C ^ 2 - C) / 2 + C ^ 2 / 2 - 2 C ^ 2 / 3 + C ^ 2 / 3 = C (4C - 3) / 6`.
Hermiticity is not needed.
-/

theorem QuadrupoleProof.quad_identity {R : Type*} [Ring R] [Algebra ℂ R] (J : Fin 3 → R) (c : ℂ)
    (h01 : J 0 * J 1 - J 1 * J 0 = Complex.I • J 2)
    (h12 : J 1 * J 2 - J 2 * J 1 = Complex.I • J 0)
    (h20 : J 2 * J 0 - J 0 * J 2 = Complex.I • J 1)
    (hcas : ∑ a, J a * J a = c • (1 : R)) :
    ∑ a, ∑ b, ((1 / 2 : ℂ) • (J a * J b + J b * J a) - (if a = b then c / 3 else 0) • (1 : R)) *
      ((1 / 2 : ℂ) • (J a * J b + J b * J a) - (if a = b then c / 3 else 0) • (1 : R)) =
      (c * (4 * c - 3) / 6) • (1 : R) := by
  rw [Fin.sum_univ_three] at hcas
  -- `W = ∑ a ≠ b, J a [J a, J b] J b = c`.
  have hW : J 0 * (J 0 * J 1 - J 1 * J 0) * J 1 + J 0 * (J 0 * J 2 - J 2 * J 0) * J 2
      + J 1 * (J 1 * J 0 - J 0 * J 1) * J 0 + J 1 * (J 1 * J 2 - J 2 * J 1) * J 2
      + J 2 * (J 2 * J 0 - J 0 * J 2) * J 0 + J 2 * (J 2 * J 1 - J 1 * J 2) * J 1
      = c • (1 : R) := by
    calc _ = J 0 * (J 0 * J 1 - J 1 * J 0) * J 1 - J 0 * (J 2 * J 0 - J 0 * J 2) * J 2
          - J 1 * (J 0 * J 1 - J 1 * J 0) * J 0 + J 1 * (J 1 * J 2 - J 2 * J 1) * J 2
          + J 2 * (J 2 * J 0 - J 0 * J 2) * J 0 - J 2 * (J 1 * J 2 - J 2 * J 1) * J 1 := by
          noncomm_ring
      _ = Complex.I • (J 0 * J 2 * J 1 - J 0 * J 1 * J 2 - J 1 * J 2 * J 0 + J 1 * J 0 * J 2
          + J 2 * J 1 * J 0 - J 2 * J 0 * J 1) := by
          rw [h01, h12, h20]
          simp only [mul_smul_comm, smul_mul_assoc, smul_sub, smul_add]
      _ = Complex.I • -(J 0 * (J 1 * J 2 - J 2 * J 1) + J 1 * (J 2 * J 0 - J 0 * J 2)
          + J 2 * (J 0 * J 1 - J 1 * J 0)) := by
          congr 1
          noncomm_ring
      _ = Complex.I • -(Complex.I • (J 0 * J 0 + J 1 * J 1 + J 2 * J 2)) := by
          rw [h01, h12, h20]
          simp only [mul_smul_comm, smul_add]
      _ = c • (1 : R) := by
          rw [hcas, smul_neg, smul_smul, Complex.I_mul_I, neg_smul, one_smul, neg_neg]
  -- `T = (∑ a, J a ^ 2) ^ 2 - W = c ^ 2 - c`.
  have hT : J 0 * J 0 * J 0 * J 0 + J 0 * J 1 * J 0 * J 1 + J 0 * J 2 * J 0 * J 2
      + J 1 * J 0 * J 1 * J 0 + J 1 * J 1 * J 1 * J 1 + J 1 * J 2 * J 1 * J 2
      + J 2 * J 0 * J 2 * J 0 + J 2 * J 1 * J 2 * J 1 + J 2 * J 2 * J 2 * J 2
      = (c * c - c) • (1 : R) := by
    have e : J 0 * J 0 * J 0 * J 0 + J 0 * J 1 * J 0 * J 1 + J 0 * J 2 * J 0 * J 2
        + J 1 * J 0 * J 1 * J 0 + J 1 * J 1 * J 1 * J 1 + J 1 * J 2 * J 1 * J 2
        + J 2 * J 0 * J 2 * J 0 + J 2 * J 1 * J 2 * J 1 + J 2 * J 2 * J 2 * J 2
        = (J 0 * J 0 + J 1 * J 1 + J 2 * J 2) * (J 0 * J 0 + J 1 * J 1 + J 2 * J 2)
          - (J 0 * (J 0 * J 1 - J 1 * J 0) * J 1 + J 0 * (J 0 * J 2 - J 2 * J 0) * J 2
            + J 1 * (J 1 * J 0 - J 0 * J 1) * J 0 + J 1 * (J 1 * J 2 - J 2 * J 1) * J 2
            + J 2 * (J 2 * J 0 - J 0 * J 2) * J 0 + J 2 * (J 2 * J 1 - J 1 * J 2) * J 1) := by
      noncomm_ring
    rw [e, hW, hcas]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, sub_smul]
  -- `U = ∑ a, J a (∑ b, J b ^ 2) J a = c ^ 2`.
  have hU : J 0 * J 0 * J 0 * J 0 + J 0 * J 1 * J 1 * J 0 + J 0 * J 2 * J 2 * J 0
      + J 1 * J 0 * J 0 * J 1 + J 1 * J 1 * J 1 * J 1 + J 1 * J 2 * J 2 * J 1
      + J 2 * J 0 * J 0 * J 2 + J 2 * J 1 * J 1 * J 2 + J 2 * J 2 * J 2 * J 2
      = (c * c) • (1 : R) := by
    have e : J 0 * J 0 * J 0 * J 0 + J 0 * J 1 * J 1 * J 0 + J 0 * J 2 * J 2 * J 0
        + J 1 * J 0 * J 0 * J 1 + J 1 * J 1 * J 1 * J 1 + J 1 * J 2 * J 2 * J 1
        + J 2 * J 0 * J 0 * J 2 + J 2 * J 1 * J 1 * J 2 + J 2 * J 2 * J 2 * J 2
        = J 0 * (J 0 * J 0 + J 1 * J 1 + J 2 * J 2) * J 0
          + J 1 * (J 0 * J 0 + J 1 * J 1 + J 2 * J 2) * J 1
          + J 2 * (J 0 * J 0 + J 1 * J 1 + J 2 * J 2) * J 2 := by
      noncomm_ring
    rw [e, hcas]
    simp only [mul_smul_comm, smul_mul_assoc, mul_one]
    rw [← smul_add, ← smul_add, hcas, smul_smul]
  calc _ = (1 / 2 : ℂ) • (J 0 * J 0 * J 0 * J 0 + J 0 * J 1 * J 0 * J 1 + J 0 * J 2 * J 0 * J 2
          + J 1 * J 0 * J 1 * J 0 + J 1 * J 1 * J 1 * J 1 + J 1 * J 2 * J 1 * J 2
          + J 2 * J 0 * J 2 * J 0 + J 2 * J 1 * J 2 * J 1 + J 2 * J 2 * J 2 * J 2)
        + (1 / 2 : ℂ) • (J 0 * J 0 * J 0 * J 0 + J 0 * J 1 * J 1 * J 0 + J 0 * J 2 * J 2 * J 0
          + J 1 * J 0 * J 0 * J 1 + J 1 * J 1 * J 1 * J 1 + J 1 * J 2 * J 2 * J 1
          + J 2 * J 0 * J 0 * J 2 + J 2 * J 1 * J 1 * J 2 + J 2 * J 2 * J 2 * J 2)
        - (2 * c / 3) • (J 0 * J 0 + J 1 * J 1 + J 2 * J 2) + (c * c / 3) • (1 : R) := by
        simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_smul,
          sub_zero, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add,
          smul_sub, smul_smul, one_mul, mul_one, mul_assoc]
        module
    _ = (c * (4 * c - 3) / 6) • (1 : R) := by
        rw [hT, hU, hcas]
        module

theorem wishpool_solution : wishpool_target_prop := by
  intro n J C _ h01 h12 h20 hcas
  exact QuadrupoleProof.quad_identity J (C : ℂ) h01 h12 h20 hcas
