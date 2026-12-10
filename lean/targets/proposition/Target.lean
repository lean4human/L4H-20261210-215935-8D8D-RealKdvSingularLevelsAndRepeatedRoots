import Mathlib

def wishpool_target_prop : Prop :=
  let sourceQuintic (c : Polynomial ℝ) : Prop :=
    c.Monic ∧ c.natDegree = 5 ∧
      ∃ r₁ r₂ r₃ r₄ r₅ : ℝ,
        r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < r₄ ∧ r₄ < r₅ ∧
        c.eval r₁ = 0 ∧ c.eval r₂ = 0 ∧ c.eval r₃ = 0 ∧
        c.eval r₄ = 0 ∧ c.eval r₅ = 0
  let companion (w z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of (fun i j =>
      if j = 0 then
        if i = 0 then -w else -z
      else
        if i = 0 then 1 else 0)
  let momentum (c : Polynomial ℝ) (x : Fin 4 → ℝ) : ℝ × ℝ :=
    let w := x 0
    let z := x 1
    let p_w := x 2
    let p_z := x 3
    let S := Polynomial.aeval (companion w z) c
    let g₁ := S 0 1
    let g₂ := S 1 1
    ((2 * p_w * p_z + w * p_z ^ 2) / 2 + g₁,
      (-p_w ^ 2 - 2 * w * p_w * p_z + (z - w ^ 2) * p_z ^ 2) / 2 - g₂)
  let singularRealLevel (c : Polynomial ℝ) (h f : ℝ) : Prop :=
    ∃ x : Fin 4 → ℝ,
      0 ≤ (x 0) ^ 2 - 4 * x 1 ∧
      momentum c x = (h, f) ∧
      ¬ Function.Surjective
        ((fderiv ℝ (momentum c) x) : (Fin 4 → ℝ) → ℝ × ℝ)
  let separationPolynomial (c : Polynomial ℝ) (h f : ℝ) : Polynomial ℂ :=
    Polynomial.C (h : ℂ) * Polynomial.X - Polynomial.C (f : ℂ) -
      c.map (algebraMap ℝ ℂ)
  let hasMultipleRoot (P : Polynomial ℂ) : Prop :=
    ∃ r : ℂ, P.eval r = 0 ∧ P.derivative.eval r = 0
  ∀ c : Polynomial ℝ, sourceQuintic c → ∀ h f : ℝ,
    singularRealLevel c h f ↔ hasMultipleRoot (separationPolynomial c h f)
