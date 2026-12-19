import Target

private def comp8 (w z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun i j =>
    if j = 0 then
      if i = 0 then -w else -z
    else
      if i = 0 then 1 else 0)

private def g1_8 (c4 c3 c2 c1 w z : ℝ) : ℝ :=
  c1 - c2 * w + c3 * w ^ 2 - c3 * z - c4 * w ^ 3 + 2 * c4 * w * z + w ^ 4 - 3 * w ^ 2 * z + z ^ 2

private def g2_8 (c4 c3 c2 c0 w z : ℝ) : ℝ :=
  c0 - c2 * z + c3 * w * z - c4 * w ^ 2 * z + c4 * z ^ 2 + w ^ 3 * z - 2 * w * z ^ 2

private noncomputable def H8 (c4 c3 c2 c1 : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  (2 * x 2 * x 3 + x 0 * x 3 ^ 2) / 2 + g1_8 c4 c3 c2 c1 (x 0) (x 1)

private noncomputable def F8 (c4 c3 c2 c0 : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  (-(x 2) ^ 2 - 2 * x 0 * x 2 * x 3 + (x 1 - (x 0) ^ 2) * (x 3) ^ 2) / 2 -
    g2_8 c4 c3 c2 c0 (x 0) (x 1)

private noncomputable def mom8 (c4 c3 c2 c1 c0 : ℝ) (x : Fin 4 → ℝ) : ℝ × ℝ :=
  (H8 c4 c3 c2 c1 x, F8 c4 c3 c2 c0 x)

private lemma quintic_eq (c : Polynomial ℝ) (hm : c.Monic) (hd : c.natDegree = 5) :
    c = Polynomial.X ^ 5 + Polynomial.C (c.coeff 4) * Polynomial.X ^ 4 +
        Polynomial.C (c.coeff 3) * Polynomial.X ^ 3 +
        Polynomial.C (c.coeff 2) * Polynomial.X ^ 2 +
        Polynomial.C (c.coeff 1) * Polynomial.X + Polynomial.C (c.coeff 0) := by
  ext n
  have hlc : c.coeff 5 = 1 := by
    rw [← hd]
    exact hm.leadingCoeff
  match n with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | 3 => simp
  | 4 => simp
  | 5 => simp [hlc]
  | n + 6 =>
    have hlt : c.natDegree < n + 6 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    simp [Polynomial.coeff_X_pow]

private lemma aeval_comp8_entries (c : Polynomial ℝ) (hm : c.Monic) (hd : c.natDegree = 5)
    (w z : ℝ) :
    (Polynomial.aeval (comp8 w z) c) 0 1 =
      g1_8 (c.coeff 4) (c.coeff 3) (c.coeff 2) (c.coeff 1) w z ∧
    (Polynomial.aeval (comp8 w z) c) 1 1 =
      g2_8 (c.coeff 4) (c.coeff 3) (c.coeff 2) (c.coeff 0) w z := by
  set c4 := c.coeff 4
  set c3 := c.coeff 3
  set c2 := c.coeff 2
  set c1 := c.coeff 1
  set c0 := c.coeff 0
  have hc : c = Polynomial.X ^ 5 + Polynomial.C c4 * Polynomial.X ^ 4 +
      Polynomial.C c3 * Polynomial.X ^ 3 + Polynomial.C c2 * Polynomial.X ^ 2 +
      Polynomial.C c1 * Polynomial.X + Polynomial.C c0 := quintic_eq c hm hd
  rw [hc]
  simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, pow_succ, pow_zero, Matrix.mul_apply, Fin.sum_univ_two, comp8,
    Matrix.of_apply, g1_8, g2_8]
  norm_num
  constructor <;> ring

private lemma momentum_eq_mom8 (c : Polynomial ℝ) (hm : c.Monic) (hd : c.natDegree = 5) :
    (fun x : Fin 4 → ℝ =>
      let w := x 0
      let z := x 1
      let p_w := x 2
      let p_z := x 3
      let S := Polynomial.aeval (comp8 w z) c
      let g₁ := S 0 1
      let g₂ := S 1 1
      ((2 * p_w * p_z + w * p_z ^ 2) / 2 + g₁,
        (-p_w ^ 2 - 2 * w * p_w * p_z + (z - w ^ 2) * p_z ^ 2) / 2 - g₂)) =
    mom8 (c.coeff 4) (c.coeff 3) (c.coeff 2) (c.coeff 1) (c.coeff 0) := by
  funext x
  have h := aeval_comp8_entries c hm hd (x 0) (x 1)
  simp only [mom8, H8, F8, h.1, h.2]

private noncomputable def dH8_dw (c4 c3 c2 w z pz : ℝ) : ℝ :=
  -c2 + 2 * c3 * w - 3 * c4 * w ^ 2 + 2 * c4 * z + pz ^ 2 / 2 + 4 * w ^ 3 - 6 * w * z

private def dH8_dz (c4 c3 w z : ℝ) : ℝ :=
  -c3 + 2 * c4 * w - 3 * w ^ 2 + 2 * z

private def dH8_dpw (pz : ℝ) : ℝ := pz

private def dH8_dpz (w pw pz : ℝ) : ℝ := pw + pz * w

private def dF8_dw (c4 c3 w z pw pz : ℝ) : ℝ :=
  -c3 * z + 2 * c4 * w * z - pw * pz - pz ^ 2 * w - 3 * w ^ 2 * z + 2 * z ^ 2

private noncomputable def dF8_dz (c4 c3 c2 w z pz : ℝ) : ℝ :=
  c2 - c3 * w + c4 * w ^ 2 - 2 * c4 * z + pz ^ 2 / 2 - w ^ 3 + 4 * w * z

private def dF8_dpw (w pw pz : ℝ) : ℝ := -pw - pz * w

private def dF8_dpz (w z pw pz : ℝ) : ℝ := -pw * w - pz * w ^ 2 + pz * z

private noncomputable def L8 (c4 c3 c2 : ℝ) (x : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ × ℝ :=
  let w := x 0
  let z := x 1
  let pw := x 2
  let pz := x 3
  let p0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0
  let p1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1
  let p2 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2
  let p3 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3
  (dH8_dw c4 c3 c2 w z pz • p0 + dH8_dz c4 c3 w z • p1 +
      dH8_dpw pz • p2 + dH8_dpz w pw pz • p3).prod
    (dF8_dw c4 c3 w z pw pz • p0 + dF8_dz c4 c3 c2 w z pz • p1 +
      dF8_dpw w pw pz • p2 + dF8_dpz w z pw pz • p3)

private lemma hasFDerivAt_H8 (c4 c3 c2 c1 : ℝ) (x : Fin 4 → ℝ) :
    HasFDerivAt (H8 c4 c3 c2 c1)
      (dH8_dw c4 c3 c2 (x 0) (x 1) (x 3) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0 +
        dH8_dz c4 c3 (x 0) (x 1) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1 +
        dH8_dpw (x 3) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2 +
        dH8_dpz (x 0) (x 2) (x 3) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) x := by
  have h0 : HasFDerivAt (fun y : Fin 4 → ℝ => y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun y : Fin 4 → ℝ => y 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Fin 4 → ℝ => y 2)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).hasFDerivAt
  have h3 : HasFDerivAt (fun y : Fin 4 → ℝ => y 3)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).hasFDerivAt
  have hkin := (((h2.const_mul 2).mul h3).add (h0.mul (h3.pow 2))).mul_const (2 : ℝ)⁻¹
  have hg1 := (((((((hasFDerivAt_const c1 x).sub (h0.const_mul c2)).add
    ((h0.pow 2).const_mul c3)).sub (h1.const_mul c3)).sub
    ((h0.pow 3).const_mul c4)).add ((h0.const_mul (2 * c4)).mul h1)).add
    (h0.pow 4)).sub (((h0.pow 2).const_mul 3).mul h1)
  have hH0 := hkin.add (hg1.add (h1.pow 2))
  have hH : HasFDerivAt (H8 c4 c3 c2 c1) _ x :=
    hH0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
      simp only [H8, g1_8, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, div_eq_mul_inv])
  convert hH using 1
  ext v
  simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, dH8_dw, dH8_dz, dH8_dpw, dH8_dpz]
  norm_num
  ring

private lemma hasFDerivAt_F8 (c4 c3 c2 c0 : ℝ) (x : Fin 4 → ℝ) :
    HasFDerivAt (F8 c4 c3 c2 c0)
      (dF8_dw c4 c3 (x 0) (x 1) (x 2) (x 3) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0 +
        dF8_dz c4 c3 c2 (x 0) (x 1) (x 3) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1 +
        dF8_dpw (x 0) (x 2) (x 3) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2 +
        dF8_dpz (x 0) (x 1) (x 2) (x 3) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) x := by
  have h0 : HasFDerivAt (fun y : Fin 4 → ℝ => y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun y : Fin 4 → ℝ => y 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Fin 4 → ℝ => y 2)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).hasFDerivAt
  have h3 : HasFDerivAt (fun y : Fin 4 → ℝ => y 3)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).hasFDerivAt
  have hkin := ((((h2.pow 2).neg).sub (((h0.const_mul 2).mul h2).mul h3)).add
    ((h1.sub (h0.pow 2)).mul (h3.pow 2))).mul_const (2 : ℝ)⁻¹
  have hg2 := ((((((hasFDerivAt_const c0 x).sub (h1.const_mul c2)).add
    ((h0.const_mul c3).mul h1)).sub (((h0.pow 2).const_mul c4).mul h1)).add
    ((h1.pow 2).const_mul c4)).add ((h0.pow 3).mul h1)).sub
    ((h0.const_mul 2).mul (h1.pow 2))
  have hF0 := hkin.sub hg2
  have hF : HasFDerivAt (F8 c4 c3 c2 c0) _ x :=
    hF0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
      simp only [F8, g2_8, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply,
        div_eq_mul_inv])
  convert hF using 1
  ext v
  simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_neg, FunLike.coe_smul, Pi.add_apply,
    Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.mul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, dF8_dw, dF8_dz, dF8_dpw, dF8_dpz]
  norm_num
  ring

private lemma fderiv_mom8 (c4 c3 c2 c1 c0 : ℝ) (x : Fin 4 → ℝ) :
    fderiv ℝ (mom8 c4 c3 c2 c1 c0) x = L8 c4 c3 c2 x :=
  ((hasFDerivAt_H8 c4 c3 c2 c1 x).prodMk (hasFDerivAt_F8 c4 c3 c2 c0 x)).fderiv

private lemma not_surj_det_zero (L : (Fin 4 → ℝ) →L[ℝ] ℝ × ℝ)
    (hns : ¬ Function.Surjective L) (v₁ v₂ : Fin 4 → ℝ) :
    (L v₁).1 * (L v₂).2 - (L v₁).2 * (L v₂).1 = 0 := by
  by_contra hd
  set d := (L v₁).1 * (L v₂).2 - (L v₁).2 * (L v₂).1
  apply hns
  intro ⟨a, b⟩
  refine ⟨((a * (L v₂).2 - b * (L v₂).1) / d) • v₁ +
    ((b * (L v₁).1 - a * (L v₁).2) / d) • v₂, ?_⟩
  rw [map_add, map_smul, map_smul]
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    field_simp [hd]
    simp only [d]
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    field_simp [hd]
    simp only [d]
    ring

private lemma not_surj_of_lin_dep (L : (Fin 4 → ℝ) →L[ℝ] ℝ × ℝ) (u : ℝ)
    (hdep : ∀ v, u * (L v).1 - (L v).2 = 0) : ¬ Function.Surjective L := by
  intro hsurj
  obtain ⟨v, hv⟩ := hsurj (0, 1)
  have h := hdep v
  rw [hv] at h
  norm_num at h

private lemma eval_quintic (c : Polynomial ℝ) (hm : c.Monic) (hd : c.natDegree = 5) (r : ℝ) :
    c.eval r = r ^ 5 + c.coeff 4 * r ^ 4 + c.coeff 3 * r ^ 3 +
      c.coeff 2 * r ^ 2 + c.coeff 1 * r + c.coeff 0 := by
  conv_lhs => rw [quintic_eq c hm hd]
  simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X]

private lemma deriv_eval_quintic (c : Polynomial ℝ) (hm : c.Monic) (hd : c.natDegree = 5) (r : ℝ) :
    c.derivative.eval r = 5 * r ^ 4 + 4 * c.coeff 4 * r ^ 3 + 3 * c.coeff 3 * r ^ 2 +
      2 * c.coeff 2 * r + c.coeff 1 := by
  conv_lhs => rw [quintic_eq c hm hd]
  simp [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X]
  ring

private lemma eval_map_ofReal (p : Polynomial ℝ) (u : ℝ) :
    (p.map (algebraMap ℝ ℂ)).eval (u : ℂ) = ((p.eval u : ℝ) : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | monomial n a => simp [Polynomial.map_monomial, Polynomial.eval_monomial, Complex.coe_algebraMap]

private lemma multiple_root_of_real (c : Polynomial ℝ) (h f u : ℝ)
    (h0 : h * u - f - c.eval u = 0) (h1 : h - c.derivative.eval u = 0) :
    ∃ r : ℂ,
      (Polynomial.C (h : ℂ) * Polynomial.X - Polynomial.C (f : ℂ) -
        c.map (algebraMap ℝ ℂ)).eval r = 0 ∧
      (Polynomial.C (h : ℂ) * Polynomial.X - Polynomial.C (f : ℂ) -
        c.map (algebraMap ℝ ℂ)).derivative.eval r = 0 := by
  refine ⟨(u : ℂ), ?_, ?_⟩
  · simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      eval_map_ofReal]
    have hcast : ((h * u - f - c.eval u : ℝ) : ℂ) = 0 := by rw [h0]; simp
    push_cast at hcast
    exact hcast
  · rw [Polynomial.derivative_sub, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_C,
      Polynomial.derivative_map]
    simp only [zero_mul, mul_one, zero_add, sub_zero, Polynomial.eval_sub, Polynomial.eval_C,
      eval_map_ofReal]
    have hcast : ((h - c.derivative.eval u : ℝ) : ℂ) = 0 := by rw [h1]; simp
    push_cast at hcast
    exact hcast

private lemma rolle_between (f : ℝ → ℝ) (f' : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hf : ∀ x, HasDerivAt f (f' x) x) (ha : f a = 0) (hb : f b = 0) :
    ∃ t : ℝ, a < t ∧ t < b ∧ f' t = 0 := by
  have hcont : ContinuousOn f (Set.Icc a b) :=
    fun x _ => (hf x).continuousAt.continuousWithinAt
  obtain ⟨t, ⟨hat, htb⟩, ht⟩ := exists_deriv_eq_zero hab hcont (ha.trans hb.symm)
  exact ⟨t, hat, htb, by rw [← (hf t).deriv]; exact ht⟩

private lemma cubic_vieta_impossible (s y₁ y₂ y₃ : ℝ)
    (h12 : y₁ < y₂) (h23 : y₂ < y₃)
    (hr1 : 5 * y₁ ^ 3 - 3 * s * y₁ ^ 2 + 3 * y₁ - s = 0)
    (hr2 : 5 * y₂ ^ 3 - 3 * s * y₂ ^ 2 + 3 * y₂ - s = 0)
    (hr3 : 5 * y₃ ^ 3 - 3 * s * y₃ ^ 2 + 3 * y₃ - s = 0) : False := by
  have hne12 : y₁ - y₂ ≠ 0 := by linarith
  have hne23 : y₂ - y₃ ≠ 0 := by linarith
  have hne13 : y₁ - y₃ ≠ 0 := by linarith
  have e12 : 5 * (y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2) - 3 * s * (y₁ + y₂) + 3 = 0 := by
    apply mul_left_cancel₀ hne12
    linear_combination hr1 - hr2
  have e23 : 5 * (y₂ ^ 2 + y₂ * y₃ + y₃ ^ 2) - 3 * s * (y₂ + y₃) + 3 = 0 := by
    apply mul_left_cancel₀ hne23
    linear_combination hr2 - hr3
  have hs1 : 5 * (y₁ + y₂ + y₃) = 3 * s := by
    have hmul : (y₁ - y₃) * (5 * (y₁ + y₂ + y₃) - 3 * s) = 0 := by
      linear_combination e12 - e23
    have h0 := (mul_eq_zero.mp hmul).resolve_left hne13
    linarith
  have hs2 : 5 * (y₁ * y₂ + y₂ * y₃ + y₃ * y₁) = 3 := by
    linear_combination -e12 + (y₁ + y₂) * hs1
  have hs3 : 5 * (y₁ * y₂ * y₃) = s := by
    linear_combination hr1 - y₁ ^ 2 * hs1 + y₁ * hs2
  have hdisc : 5 ^ 4 * ((y₁ - y₂) * (y₂ - y₃) * (y₃ - y₁)) ^ 2 =
      -108 * ((s ^ 2 - 1) ^ 2 + 4) := by
    have hvieta :
        ((y₁ - y₂) * (y₂ - y₃) * (y₃ - y₁)) ^ 2 =
        (y₁ + y₂ + y₃) ^ 2 * (y₁ * y₂ + y₂ * y₃ + y₃ * y₁) ^ 2 -
        4 * (y₁ * y₂ + y₂ * y₃ + y₃ * y₁) ^ 3 -
        4 * (y₁ + y₂ + y₃) ^ 3 * (y₁ * y₂ * y₃) -
        27 * (y₁ * y₂ * y₃) ^ 2 +
        18 * (y₁ + y₂ + y₃) * (y₁ * y₂ + y₂ * y₃ + y₃ * y₁) * (y₁ * y₂ * y₃) := by ring
    rw [hvieta]
    have h1 : y₁ + y₂ + y₃ = 3 * s / 5 := by linarith
    have h2 : y₁ * y₂ + y₂ * y₃ + y₃ * y₁ = 3 / 5 := by linarith
    have h3 : y₁ * y₂ * y₃ = s / 5 := by linarith
    rw [h1, h2, h3]
    ring
  have hpos : 0 ≤ 5 ^ 4 * ((y₁ - y₂) * (y₂ - y₃) * (y₃ - y₁)) ^ 2 := by positivity
  nlinarith [sq_nonneg (s ^ 2 - 1)]

private lemma real_root_of_complex_multiple (c : Polynomial ℝ)
    (hm : c.Monic) (hd : c.natDegree = 5)
    (r₁ r₂ r₃ r₄ r₅ : ℝ)
    (h12 : r₁ < r₂) (h23 : r₂ < r₃) (h34 : r₃ < r₄) (h45 : r₄ < r₅)
    (hr1 : c.eval r₁ = 0) (hr2 : c.eval r₂ = 0) (hr3 : c.eval r₃ = 0)
    (hr4 : c.eval r₄ = 0) (hr5 : c.eval r₅ = 0)
    (h f : ℝ) (r : ℂ)
    (hP0 : (Polynomial.C (h : ℂ) * Polynomial.X - Polynomial.C (f : ℂ) -
      c.map (algebraMap ℝ ℂ)).eval r = 0)
    (hP1 : (Polynomial.C (h : ℂ) * Polynomial.X - Polynomial.C (f : ℂ) -
      c.map (algebraMap ℝ ℂ)).derivative.eval r = 0) :
    r.im = 0 := by
  by_contra hb
  set a : ℝ := r.re
  set b : ℝ := r.im
  set c4 : ℝ := c.coeff 4
  set c3 : ℝ := c.coeff 3
  set c2 : ℝ := c.coeff 2
  set c1 : ℝ := c.coeff 1
  set c0 : ℝ := c.coeff 0
  have hc_eval : (c.map (algebraMap ℝ ℂ)).eval r =
      r ^ 5 + (c4 : ℂ) * r ^ 4 + (c3 : ℂ) * r ^ 3 +
      (c2 : ℂ) * r ^ 2 + (c1 : ℂ) * r + (c0 : ℂ) := by
    conv_lhs => rw [quintic_eq c hm hd]
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Complex.coe_algebraMap, c4, c3, c2, c1, c0]
  have hc_deriv : (c.map (algebraMap ℝ ℂ)).derivative.eval r =
      5 * r ^ 4 + 4 * (c4 : ℂ) * r ^ 3 + 3 * (c3 : ℂ) * r ^ 2 +
      2 * (c2 : ℂ) * r + (c1 : ℂ) := by
    conv_lhs => rw [quintic_eq c hm hd]
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_C, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      Complex.coe_algebraMap, c4, c3, c2, c1]
    ring
  have h0_eq : (h : ℂ) * r - (f : ℂ) - (r ^ 5 + (c4 : ℂ) * r ^ 4 + (c3 : ℂ) * r ^ 3 +
      (c2 : ℂ) * r ^ 2 + (c1 : ℂ) * r + (c0 : ℂ)) = 0 := by
    simpa [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      hc_eval] using hP0
  have h1_eq : (h : ℂ) - (5 * r ^ 4 + 4 * (c4 : ℂ) * r ^ 3 + 3 * (c3 : ℂ) * r ^ 2 +
      2 * (c2 : ℂ) * r + (c1 : ℂ)) = 0 := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_C] at hP1
    simp only [zero_mul, mul_one, zero_add, sub_zero, Polynomial.eval_sub, Polynomial.eval_C,
      hc_deriv] at hP1
    exact hP1
  have hr_eq : r = (a : ℂ) + (b : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [a, b]
  have hpow2 : r ^ 2 = ((a ^ 2 - b ^ 2 : ℝ) : ℂ) + ((2 * a * b : ℝ) : ℂ) * Complex.I := by
    rw [hr_eq]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hpow3 : r ^ 3 = ((a ^ 3 - 3 * a * b ^ 2 : ℝ) : ℂ) +
      ((3 * a ^ 2 * b - b ^ 3 : ℝ) : ℂ) * Complex.I := by
    have : r ^ 3 = r ^ 2 * r := by ring
    rw [this, hpow2, hr_eq]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hpow4 : r ^ 4 = ((a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4 : ℝ) : ℂ) +
      ((4 * a ^ 3 * b - 4 * a * b ^ 3 : ℝ) : ℂ) * Complex.I := by
    have : r ^ 4 = r ^ 2 * r ^ 2 := by ring
    rw [this, hpow2]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hpow5 : r ^ 5 = ((a ^ 5 - 10 * a ^ 3 * b ^ 2 + 5 * a * b ^ 4 : ℝ) : ℂ) +
      ((5 * a ^ 4 * b - 10 * a ^ 2 * b ^ 3 + b ^ 5 : ℝ) : ℂ) * Complex.I := by
    have : r ^ 5 = r ^ 4 * r := by ring
    rw [this, hpow4, hr_eq]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [hpow5, hpow4, hpow3, hpow2, hr_eq] at h0_eq
  rw [hpow4, hpow3, hpow2, hr_eq] at h1_eq
  have h1_im := congr_arg Complex.im h1_eq
  have h0_im := congr_arg Complex.im h0_eq
  have h1_re := congr_arg Complex.re h1_eq
  simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, Complex.zero_im, Complex.sub_re, Complex.add_re, Complex.mul_re,
    Complex.zero_re, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, add_zero, zero_add,
    mul_one] at h1_im h0_im h1_re
  have hb3 : -2 * b ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hb)
  have hc3 : c3 = -2 * (5 * a ^ 2 + 2 * a * c4 - b ^ 2) := by
    have hmul : (-2 * b ^ 3) * (c3 + 2 * (5 * a ^ 2 + 2 * a * c4 - b ^ 2)) = 0 := by
      linear_combination h0_im - b * h1_re
    have h0 := (mul_eq_zero.mp hmul).resolve_left hb3
    linarith
  have hc2 : c2 = 2 * (10 * a ^ 3 + 3 * a ^ 2 * c4 + 2 * a * b ^ 2 + b ^ 2 * c4) := by
    have hb2 : -2 * b ≠ 0 := mul_ne_zero (by norm_num) hb
    have hmul : (-2 * b) * (c2 - 2 * (10 * a ^ 3 + 3 * a ^ 2 * c4 + 2 * a * b ^ 2 + b ^ 2 * c4)) = 0 := by
      rw [hc3] at h1_im
      linear_combination h1_im
    have h0 := (mul_eq_zero.mp hmul).resolve_left hb2
    linarith
  let cf : ℝ → ℝ := fun x => x ^ 5 + c4 * x ^ 4 + c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0
  let cf' : ℝ → ℝ := fun x => 5 * x ^ 4 + 4 * c4 * x ^ 3 + 3 * c3 * x ^ 2 + 2 * c2 * x + c1
  let cf'' : ℝ → ℝ := fun x => 20 * x ^ 3 + 12 * c4 * x ^ 2 + 6 * c3 * x + 2 * c2
  have hcf : ∀ x, c.eval x = cf x := fun x => eval_quintic c hm hd x
  have hderiv1 : ∀ x, HasDerivAt cf (cf' x) x := by
    intro x
    have hd1 : HasDerivAt (fun x : ℝ => x ^ 5 + c4 * x ^ 4 + c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0)
        (5 * x ^ 4 + c4 * (4 * x ^ 3) + c3 * (3 * x ^ 2) + c2 * (2 * x ^ 1) + c1 * 1 + 0) x := by
      exact (((((hasDerivAt_pow 5 x).add ((hasDerivAt_pow 4 x).const_mul c4)).add
        ((hasDerivAt_pow 3 x).const_mul c3)).add ((hasDerivAt_pow 2 x).const_mul c2)).add
        ((hasDerivAt_id x).const_mul c1)).add (hasDerivAt_const x c0)
    convert hd1 using 1
    simp only [cf']
    ring
  have hderiv2 : ∀ x, HasDerivAt cf' (cf'' x) x := by
    intro x
    have hd2 : HasDerivAt (fun x : ℝ => 5 * x ^ 4 + 4 * c4 * x ^ 3 + 3 * c3 * x ^ 2 + 2 * c2 * x + c1)
        (5 * (4 * x ^ 3) + 4 * c4 * (3 * x ^ 2) + 3 * c3 * (2 * x ^ 1) + 2 * c2 * 1 + 0) x := by
      exact (((((hasDerivAt_pow 4 x).const_mul 5).add ((hasDerivAt_pow 3 x).const_mul (4 * c4))).add
        ((hasDerivAt_pow 2 x).const_mul (3 * c3))).add ((hasDerivAt_id x).const_mul (2 * c2))).add
        (hasDerivAt_const x c1)
    convert hd2 using 1
    simp only [cf'']
    ring
  obtain ⟨u₁, hu1a, hu1b, hfu1⟩ := rolle_between cf cf' r₁ r₂ h12 hderiv1 ((hcf r₁).symm.trans hr1) ((hcf r₂).symm.trans hr2)
  obtain ⟨u₂, hu2a, hu2b, hfu2⟩ := rolle_between cf cf' r₂ r₃ h23 hderiv1 ((hcf r₂).symm.trans hr2) ((hcf r₃).symm.trans hr3)
  obtain ⟨u₃, hu3a, hu3b, hfu3⟩ := rolle_between cf cf' r₃ r₄ h34 hderiv1 ((hcf r₃).symm.trans hr3) ((hcf r₄).symm.trans hr4)
  obtain ⟨u₄, hu4a, hu4b, hfu4⟩ := rolle_between cf cf' r₄ r₅ h45 hderiv1 ((hcf r₄).symm.trans hr4) ((hcf r₅).symm.trans hr5)
  obtain ⟨t₁, ht1a, ht1b, hft1⟩ := rolle_between cf' cf'' u₁ u₂ (lt_trans hu1b hu2a) hderiv2 hfu1 hfu2
  obtain ⟨t₂, ht2a, ht2b, hft2⟩ := rolle_between cf' cf'' u₂ u₃ (lt_trans hu2b hu3a) hderiv2 hfu2 hfu3
  obtain ⟨t₃, ht3a, ht3b, hft3⟩ := rolle_between cf' cf'' u₃ u₄ (lt_trans hu3b hu4a) hderiv2 hfu3 hfu4
  have ht12 : t₁ < t₂ := lt_trans ht1b ht2a
  have ht23 : t₂ < t₃ := lt_trans ht2b ht3a
  set s : ℝ := (-c4 - 5 * a) / b
  have hcf''_eq : ∀ t : ℝ,
      cf'' t = 4 * b ^ 3 * (5 * ((t - a) / b) ^ 3 - 3 * s * ((t - a) / b) ^ 2 +
        3 * ((t - a) / b) - s) := by
    intro t
    simp only [cf'', hc3, hc2, s]
    field_simp
    ring
  have hroot_y : ∀ t : ℝ, cf'' t = 0 →
      5 * ((t - a) / b) ^ 3 - 3 * s * ((t - a) / b) ^ 2 + 3 * ((t - a) / b) - s = 0 := by
    intro t ht
    rw [hcf''_eq t] at ht
    exact (mul_eq_zero.mp ht).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hb))
  rcases lt_or_gt_of_ne hb with hblt | hbgt
  · have hneg : 0 < -b := neg_pos.mpr hblt
    have hy1 : (t₃ - a) / b < (t₂ - a) / b := by
      rw [← neg_div_neg_eq (t₃ - a) b, ← neg_div_neg_eq (t₂ - a) b]
      exact div_lt_div_of_pos_right (by linarith) hneg
    have hy2 : (t₂ - a) / b < (t₁ - a) / b := by
      rw [← neg_div_neg_eq (t₂ - a) b, ← neg_div_neg_eq (t₁ - a) b]
      exact div_lt_div_of_pos_right (by linarith) hneg
    exact cubic_vieta_impossible s ((t₃ - a) / b) ((t₂ - a) / b) ((t₁ - a) / b)
      hy1 hy2 (hroot_y t₃ hft3) (hroot_y t₂ hft2) (hroot_y t₁ hft1)
  · exact cubic_vieta_impossible s ((t₁ - a) / b) ((t₂ - a) / b) ((t₃ - a) / b)
      (div_lt_div_of_pos_right (by linarith) hbgt)
      (div_lt_div_of_pos_right (by linarith) hbgt)
      (hroot_y t₁ hft1) (hroot_y t₂ hft2) (hroot_y t₃ hft3)

private lemma quintic_neg_pos_aux (c4 c3 c2 c1 c0 h f B : ℝ)
    (hB1 : 1 ≤ B) (hBsum : |c4| + |c3| + |c2| + |c1| + |c0| + |h| + |f| + 1 ≤ B) :
    0 < h * (-B) - f - ((-B) ^ 5 + c4 * (-B) ^ 4 + c3 * (-B) ^ 3 +
      c2 * (-B) ^ 2 + c1 * (-B) + c0) := by
  have hB0 : 0 ≤ B := le_trans zero_le_one hB1
  have hB2 : B ≤ B ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hB0 hB1
  have hB3 : B ^ 2 ≤ B ^ 3 := by rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg B) hB1
  have hB4 : B ^ 3 ≤ B ^ 4 := by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hB1
  have h1B4 : 1 ≤ B ^ 4 := le_trans hB1 (le_trans hB2 (le_trans hB3 hB4))
  have hB4_nn : 0 ≤ B ^ 4 := le_trans zero_le_one h1B4
  have h4 : -(|c4| * B ^ 4) ≤ -c4 * B ^ 4 := by
    have := mul_le_mul_of_nonneg_right (le_abs_self c4) hB4_nn; linarith
  have h3 : -(|c3| * B ^ 4) ≤ c3 * B ^ 3 := by
    have h3a := mul_le_mul_of_nonneg_right (neg_abs_le c3) (pow_nonneg hB0 3)
    have h3b := mul_le_mul_of_nonneg_left hB4 (abs_nonneg c3)
    linarith
  have h2 : -(|c2| * B ^ 4) ≤ -c2 * B ^ 2 := by
    have h2a := mul_le_mul_of_nonneg_right (le_abs_self c2) (sq_nonneg B)
    have h2b := mul_le_mul_of_nonneg_left (le_trans hB3 hB4) (abs_nonneg c2)
    linarith
  have h1 : -(|c1| * B ^ 4) ≤ c1 * B := by
    have h1a := mul_le_mul_of_nonneg_right (neg_abs_le c1) hB0
    have h1b := mul_le_mul_of_nonneg_left (le_trans hB2 (le_trans hB3 hB4)) (abs_nonneg c1)
    linarith
  have hh : -(|h| * B ^ 4) ≤ -h * B := by
    have hha := mul_le_mul_of_nonneg_right (le_abs_self h) hB0
    have hhb := mul_le_mul_of_nonneg_left (le_trans hB2 (le_trans hB3 hB4)) (abs_nonneg h)
    linarith
  have h0 : -(|c0| * B ^ 4) ≤ -c0 := by
    have h0a := le_abs_self c0
    have h0b := mul_le_mul_of_nonneg_left h1B4 (abs_nonneg c0)
    linarith
  have hf : -(|f| * B ^ 4) ≤ -f := by
    have hfa := le_abs_self f
    have hfb := mul_le_mul_of_nonneg_left h1B4 (abs_nonneg f)
    linarith
  have hsum : (|c4| + |c3| + |c2| + |c1| + |c0| + |h| + |f| + 1) * B ^ 4 ≤ B ^ 5 := by
    have := mul_le_mul_of_nonneg_right hBsum hB4_nn
    linarith [show B * B ^ 4 = B ^ 5 by ring]
  have hexp : h * (-B) - f - ((-B) ^ 5 + c4 * (-B) ^ 4 + c3 * (-B) ^ 3 +
      c2 * (-B) ^ 2 + c1 * (-B) + c0) =
      B ^ 5 + (-c4 * B ^ 4) + (c3 * B ^ 3) + (-c2 * B ^ 2) + (c1 * B) + (-h * B) + (-c0) + (-f) := by
    ring
  rw [hexp]
  linarith

private lemma quintic_neg_pos (c4 c3 c2 c1 c0 h f u : ℝ) :
    let B : ℝ := 1 + |u| + |c4| + |c3| + |c2| + |c1| + |c0| + |h| + |f|;
    -B < u ∧
      0 < h * (-B) - f - ((-B) ^ 5 + c4 * (-B) ^ 4 + c3 * (-B) ^ 3 +
        c2 * (-B) ^ 2 + c1 * (-B) + c0) := by
  dsimp only
  have hu := abs_nonneg u; have h4 := abs_nonneg c4; have h3 := abs_nonneg c3
  have h2 := abs_nonneg c2; have h1 := abs_nonneg c1; have h0 := abs_nonneg c0
  have hh := abs_nonneg h; have hf := abs_nonneg f
  have hneg_u := neg_le_abs u
  refine ⟨by linarith, quintic_neg_pos_aux c4 c3 c2 c1 c0 h f _ (by linarith) (by linarith)⟩

private lemma forward_8D8D (c : Polynomial ℝ) (hm : c.Monic) (hd : c.natDegree = 5)
    (h f : ℝ) (x : Fin 4 → ℝ)
    (hdisc : 0 ≤ (x 0) ^ 2 - 4 * x 1)
    (hval : mom8 (c.coeff 4) (c.coeff 3) (c.coeff 2) (c.coeff 1) (c.coeff 0) x = (h, f))
    (hnsL : ¬ Function.Surjective (L8 (c.coeff 4) (c.coeff 3) (c.coeff 2) x)) :
    ∃ r : ℂ,
      (Polynomial.C (h : ℂ) * Polynomial.X - Polynomial.C (f : ℂ) -
        c.map (algebraMap ℝ ℂ)).eval r = 0 ∧
      (Polynomial.C (h : ℂ) * Polynomial.X - Polynomial.C (f : ℂ) -
        c.map (algebraMap ℝ ℂ)).derivative.eval r = 0 := by
  set c4 : ℝ := c.coeff 4
  set c3 : ℝ := c.coeff 3
  set c2 : ℝ := c.coeff 2
  set c1 : ℝ := c.coeff 1
  set c0 : ℝ := c.coeff 0
  have hH : H8 c4 c3 c2 c1 x = h := congr_arg Prod.fst hval
  have hF : F8 c4 c3 c2 c0 x = f := congr_arg Prod.snd hval
  set w := x 0
  set z := x 1
  set pw := x 2
  set pz := x 3
  have hxw : x 0 = w := rfl
  have hxz : x 1 = z := rfl
  have hxpw : x 2 = pw := rfl
  have hxpz : x 3 = pz := rfl
  set u := (-w + Real.sqrt (w ^ 2 - 4 * z)) / 2
  set v := (-w - Real.sqrt (w ^ 2 - 4 * z)) / 2
  have hw : w = -(u + v) := by simp only [u, v]; ring
  have hz : z = u * v := by
    have hsq : Real.sqrt (w ^ 2 - 4 * z) ^ 2 = w ^ 2 - 4 * z := Real.sq_sqrt hdisc
    simp only [u, v]
    nlinarith
  have hdet_e23 := not_surj_det_zero (L8 c4 c3 c2 x) hnsL (Pi.single 2 1) (Pi.single 3 1)
  have hdet_e12 := not_surj_det_zero (L8 c4 c3 c2 x) hnsL (Pi.single 1 1) (Pi.single 2 1)
  have hdet_e01 := not_surj_det_zero (L8 c4 c3 c2 x) hnsL (Pi.single 0 1) (Pi.single 1 1)
  simp only [L8, ContinuousLinearMap.prod_apply, FunLike.coe_add,
    FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply,
    Pi.single_apply, smul_eq_mul, dH8_dw, dH8_dz, dH8_dpw, dH8_dpz, dF8_dw, dF8_dz, dF8_dpw,
    dF8_dpz, hxw, hxz, hxpw, hxpz] at hdet_e23 hdet_e12 hdet_e01
  norm_num at hdet_e23 hdet_e12 hdet_e01
  have hprod : (-pw + pz * u) * (-pw + pz * v) = 0 := by
    rw [hw, hz] at hdet_e23
    linear_combination hdet_e23
  have hcase : ∀ (r s : ℝ), w = -(r + s) → z = r * s → -pw + pz * s = 0 →
      ∃ t : ℂ,
        (Polynomial.C (h : ℂ) * Polynomial.X - Polynomial.C (f : ℂ) -
          c.map (algebraMap ℝ ℂ)).eval t = 0 ∧
        (Polynomial.C (h : ℂ) * Polynomial.X - Polynomial.C (f : ℂ) -
          c.map (algebraMap ℝ ℂ)).derivative.eval t = 0 := by
    intro r s hwr hzr hpw_eq
    have hpw : pw = pz * s := by linarith
    have hr0 : h * r - f - c.eval r = 0 := by
      rw [← hH, ← hF, eval_quintic c hm hd r]
      simp only [H8, F8, g1_8, g2_8, hxw, hxz, hxpw, hxpz, c4, c3, c2, c1, c0]
      rw [hwr, hzr, hpw]
      ring
    by_cases hrs : r = s
    · apply multiple_root_of_real c h f r hr0
      rw [← hH, deriv_eval_quintic c hm hd r]
      simp only [H8, g1_8, hxw, hxz, hxpw, hxpz, c4, c3, c2, c1]
      rw [hwr, hzr, hpw, hrs]
      ring
    · by_cases hpz : pz = 0
      · have hs0 : h * s - f - c.eval s = 0 := by
          rw [← hH, ← hF, eval_quintic c hm hd s]
          simp only [H8, F8, g1_8, g2_8, hxw, hxz, hxpw, hxpz, c4, c3, c2, c1, c0]
          rw [hwr, hzr, hpw, hpz]
          ring
        have hPp_prod : (h - c.derivative.eval r) * (h - c.derivative.eval s) = 0 := by
          rw [← hH, deriv_eval_quintic c hm hd r, deriv_eval_quintic c hm hd s]
          simp only [H8, g1_8, hxw, hxz, hxpw, hxpz, c4, c3, c2, c1]
          rw [hwr, hzr, hpw, hpz] at hdet_e01 ⊢
          linear_combination (r - s) ^ 2 * hdet_e01
        rcases mul_eq_zero.mp hPp_prod with hr1' | hs1'
        · exact multiple_root_of_real c h f r hr0 hr1'
        · exact multiple_root_of_real c h f s hs0 hs1'
      · apply multiple_root_of_real c h f r hr0
        have hmul : pz * (h - c.derivative.eval r) = 0 := by
          rw [← hH, deriv_eval_quintic c hm hd r]
          simp only [H8, g1_8, hxw, hxz, hxpw, hxpz, c4, c3, c2, c1]
          rw [hwr, hzr, hpw] at hdet_e12 ⊢
          linear_combination (r - s) * hdet_e12
        exact (mul_eq_zero.mp hmul).resolve_left hpz
  rcases mul_eq_zero.mp hprod with hpu | hpv
  · exact hcase v u (by linarith) (by linarith) hpu
  · exact hcase u v hw hz hpv

private lemma backward_8D8D (c : Polynomial ℝ) (hm : c.Monic) (hd : c.natDegree = 5)
    (h f u : ℝ) (hu0 : h * u - f - c.eval u = 0) (hu1 : h - c.derivative.eval u = 0) :
    ∃ x : Fin 4 → ℝ,
      0 ≤ (x 0) ^ 2 - 4 * x 1 ∧
      mom8 (c.coeff 4) (c.coeff 3) (c.coeff 2) (c.coeff 1) (c.coeff 0) x = (h, f) ∧
      ¬ Function.Surjective (L8 (c.coeff 4) (c.coeff 3) (c.coeff 2) x) := by
  set c4 : ℝ := c.coeff 4
  set c3 : ℝ := c.coeff 3
  set c2 : ℝ := c.coeff 2
  set c1 : ℝ := c.coeff 1
  set c0 : ℝ := c.coeff 0
  have hv_ex : ∃ v : ℝ, v < u ∧ 0 < h * v - f - c.eval v := by
    have hneg := quintic_neg_pos c4 c3 c2 c1 c0 h f u
    refine ⟨-(1 + |u| + |c4| + |c3| + |c2| + |c1| + |c0| + |h| + |f|), hneg.1, ?_⟩
    rw [eval_quintic c hm hd]
    exact hneg.2
  obtain ⟨v, hvu, hPv_pos⟩ := hv_ex
  have huv : u - v ≠ 0 := by linarith
  have hpz_ex : ∃ pz : ℝ, (pz * (u - v)) ^ 2 = 2 * (h * v - f - c.eval v) := by
    refine ⟨Real.sqrt (2 * (h * v - f - c.eval v)) / (u - v), ?_⟩
    rw [div_mul_cancel₀ _ huv, Real.sq_sqrt (by linarith)]
  obtain ⟨pz, hsq⟩ := hpz_ex
  let x : Fin 4 → ℝ := ![-(u + v), u * v, pz * v, pz]
  have hx0 : x 0 = -(u + v) := rfl
  have hx1 : x 1 = u * v := rfl
  have hx2 : x 2 = pz * v := rfl
  have hx3 : x 3 = pz := rfl
  have heq_u : H8 c4 c3 c2 c1 x * u - F8 c4 c3 c2 c0 x = h * u - f := by
    have h1 : H8 c4 c3 c2 c1 x * u - F8 c4 c3 c2 c0 x - c.eval u = 0 := by
      rw [eval_quintic c hm hd u]
      simp only [H8, F8, g1_8, g2_8, hx0, hx1, hx2, hx3, c4, c3, c2, c1, c0]
      ring
    linarith
  have heq_v : H8 c4 c3 c2 c1 x * v - F8 c4 c3 c2 c0 x = h * v - f := by
    have h1 : H8 c4 c3 c2 c1 x * v - F8 c4 c3 c2 c0 x - c.eval v = (pz * (u - v)) ^ 2 / 2 := by
      rw [eval_quintic c hm hd v]
      simp only [H8, F8, g1_8, g2_8, hx0, hx1, hx2, hx3, c4, c3, c2, c1, c0]
      ring
    linarith
  have hH_eq : H8 c4 c3 c2 c1 x = h := by
    have hmul : (u - v) * (H8 c4 c3 c2 c1 x - h) = 0 := by linarith
    linarith [(mul_eq_zero.mp hmul).resolve_left huv]
  have hF_eq : F8 c4 c3 c2 c0 x = f := by rw [hH_eq] at heq_u; linarith
  refine ⟨x, ?_, Prod.ext hH_eq hF_eq, ?_⟩
  · rw [hx0, hx1]
    have hsqd : (-(u + v)) ^ 2 - 4 * (u * v) = (u - v) ^ 2 := by ring
    rw [hsqd]
    exact sq_nonneg (u - v)
  · apply not_surj_of_lin_dep (L8 c4 c3 c2 x) u
    intro dx
    have hPp : H8 c4 c3 c2 c1 x - c.derivative.eval u = 0 := by rw [hH_eq]; exact hu1
    rw [deriv_eval_quintic c hm hd u] at hPp
    have hmul : (u - v) * (u * (L8 c4 c3 c2 x dx).1 - (L8 c4 c3 c2 x dx).2) = 0 := by
      simp only [L8, ContinuousLinearMap.prod_apply, FunLike.coe_add,
        FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, dH8_dw, dH8_dz, dH8_dpw, dH8_dpz, dF8_dw, dF8_dz, dF8_dpw, dF8_dpz,
        H8, g1_8, hx0, hx1, hx2, hx3, c4, c3, c2, c1] at hPp ⊢
      linear_combination (u * dx 0 + dx 1) * hPp
    exact (mul_eq_zero.mp hmul).resolve_left huv

theorem wishpool_solution : wishpool_target_prop := by
  intro c hc h f
  rcases hc with ⟨hm, hd, r₁, r₂, r₃, r₄, r₅, h12, h23, h34, h45, hr1, hr2, hr3, hr4, hr5⟩
  have hmom := momentum_eq_mom8 c hm hd
  constructor
  · rintro ⟨x, hdisc, hval, hns⟩
    have hval' : mom8 (c.coeff 4) (c.coeff 3) (c.coeff 2) (c.coeff 1) (c.coeff 0) x = (h, f) :=
      (congr_fun hmom x).symm.trans hval
    have hnsL : ¬ Function.Surjective (L8 (c.coeff 4) (c.coeff 3) (c.coeff 2) x) := by
      rw [← fderiv_mom8 (c.coeff 4) (c.coeff 3) (c.coeff 2) (c.coeff 1) (c.coeff 0) x]
      have hfd := congr_arg (fun g => fderiv ℝ g x) hmom.symm
      exact (congr_arg (fun L : (Fin 4 → ℝ) →L[ℝ] ℝ × ℝ => ¬ Function.Surjective L) hfd).mpr hns
    exact forward_8D8D c hm hd h f x hdisc hval' hnsL
  · rintro ⟨r, hP0, hP1⟩
    have him : r.im = 0 := real_root_of_complex_multiple c hm hd r₁ r₂ r₃ r₄ r₅
      h12 h23 h34 h45 hr1 hr2 hr3 hr4 hr5 h f r hP0 hP1
    set u : ℝ := r.re
    have hr_cast : r = (u : ℂ) := by
      apply Complex.ext
      · simp [u]
      · simp [him]
    rw [hr_cast] at hP0 hP1
    have hu0 : h * u - f - c.eval u = 0 := by
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        eval_map_ofReal] at hP0
      exact_mod_cast hP0
    have hu1 : h - c.derivative.eval u = 0 := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_C,
        Polynomial.derivative_map] at hP1
      simp only [zero_mul, mul_one, zero_add, sub_zero, Polynomial.eval_sub, Polynomial.eval_C,
        eval_map_ofReal] at hP1
      exact_mod_cast hP1
    obtain ⟨x, hdisc, hval, hnsL⟩ := backward_8D8D c hm hd h f u hu0 hu1
    refine ⟨x, hdisc, (congr_fun hmom x).trans hval, ?_⟩
    have hfd :=
      (congr_arg (fun g => fderiv ℝ g x) hmom).trans
        (fderiv_mom8 (c.coeff 4) (c.coeff 3) (c.coeff 2) (c.coeff 1) (c.coeff 0) x)
    exact (congr_arg (fun L : (Fin 4 → ℝ) →L[ℝ] ℝ × ℝ => ¬ Function.Surjective L) hfd).mpr hnsL
