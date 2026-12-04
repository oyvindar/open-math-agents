import OMAStatements.S_mo_144585

/-! mo-144585 proof, in progress. Step 1: symmetry. Step 2: dyadic approximation.
Step 3: second moments.
Step 4: limit, and the final theorem `solution`. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OMA.P144585

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

omit [MeasurableSpace Ω] in
lemma restrict_neg (I : Finset ℝ≥0) (ω : Ω) :
    I.restrict ((-W) · ω) = -(I.restrict (W · ω)) := by
  ext i
  simp [Finset.restrict]

/-- Symmetry: `W` and `-W` have the same finite-dimensional laws, so the integral of an odd
measurable functional of finitely many coordinates vanishes. -/
lemma integral_odd_eq_zero (hW : IsPreBrownianReal W P) (I : Finset ℝ≥0)
    (h : (I → ℝ) → ℝ) (hm : Measurable h) (hodd : ∀ v, h (-v) = -h v) :
    ∫ ω, h (I.restrict (W · ω)) ∂P = 0 := by
  have key : ∫ ω, h (I.restrict (W · ω)) ∂P = ∫ ω, h (I.restrict ((-W) · ω)) ∂P :=
    ((hW.hasLaw I).integral_comp hm.aestronglyMeasurable).trans
      ((hW.neg.hasLaw I).integral_comp hm.aestronglyMeasurable).symm
  have hneg : (fun ω => h (I.restrict ((-W) · ω))) = fun ω => -h (I.restrict (W · ω)) := by
    funext ω
    rw [restrict_neg, hodd]
  rw [hneg, integral_neg] at key
  linarith

/-- First use of the symmetry: `E[1{W_t^2 ∈ B} W_s] = 0`. -/
lemma integral_indicator_sq_mul_eq_zero (hW : IsPreBrownianReal W P) (s t : ℝ≥0)
    {B : Set ℝ} (hB : MeasurableSet B) :
    ∫ ω, B.indicator (fun _ => (1 : ℝ)) (W t ω ^ 2) * W s ω ∂P = 0 := by
  have hs : s ∈ ({s, t} : Finset ℝ≥0) := by simp
  have ht : t ∈ ({s, t} : Finset ℝ≥0) := by simp
  let h : (({s, t} : Finset ℝ≥0) → ℝ) → ℝ := fun v =>
    B.indicator (fun _ => (1 : ℝ)) (v ⟨t, ht⟩ ^ 2) * v ⟨s, hs⟩
  have hm : Measurable h := by
    refine Measurable.mul ?_ (measurable_pi_apply _)
    exact (measurable_const.indicator hB).comp ((measurable_pi_apply _).pow_const 2)
  have hodd : ∀ v, h (-v) = -h v := by
    intro v
    simp only [h, Pi.neg_apply, neg_sq, mul_neg]
  have := integral_odd_eq_zero hW {s, t} h hm hodd
  simpa [h, Finset.restrict] using this

/-! ## Step 2: dyadic approximation of the random time `(W_t)^2` -/

/-- Dyadic level of the random time `x ^ 2`, capped at `n * 2 ^ n`. -/
noncomputable def lvl (n : ℕ) (x : ℝ) : ℕ := min ⌊(2 : ℝ) ^ n * x ^ 2⌋₊ (n * 2 ^ n)

/-- Dyadic approximation from below of the random time `x ^ 2`, capped at `n`. -/
noncomputable def tau (n : ℕ) (x : ℝ) : ℝ≥0 := (lvl n x : ℝ≥0) / 2 ^ n

lemma lvl_le (n : ℕ) (x : ℝ) : lvl n x ≤ n * 2 ^ n := min_le_right _ _

lemma lvl_mem (n : ℕ) (x : ℝ) : lvl n x ∈ Finset.range (n * 2 ^ n + 1) :=
  Finset.mem_range.2 (Nat.lt_succ_of_le (lvl_le n x))

lemma lvl_neg (n : ℕ) (x : ℝ) : lvl n (-x) = lvl n x := by
  simp [lvl]

lemma measurable_lvl (n : ℕ) : Measurable (lvl n) := by
  have h : Measurable fun x : ℝ => ⌊(2 : ℝ) ^ n * x ^ 2⌋₊ :=
    (measurable_const.mul (measurable_id.pow_const 2)).nat_floor
  exact (Measurable.of_discrete (f := fun m : ℕ => min m (n * 2 ^ n))).comp h

/-- The finitely many times the approximation looks at: `t` and the dyadic grid up to `n`. -/
noncomputable def times (n : ℕ) (t : ℝ≥0) : Finset ℝ≥0 :=
  insert t ((Finset.range (n * 2 ^ n + 1)).image fun k : ℕ => (k : ℝ≥0) / 2 ^ n)

lemma t_mem (n : ℕ) (t : ℝ≥0) : t ∈ times n t := Finset.mem_insert_self _ _

lemma tau_mem (n : ℕ) (t : ℝ≥0) (x : ℝ) : tau n x ∈ times n t :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (lvl_mem n x))

/-- Extension of a finite family of coordinates by `0` outside its index set. -/
noncomputable def ext {I : Finset ℝ≥0} (v : I → ℝ) (s : ℝ≥0) : ℝ :=
  if h : s ∈ I then v ⟨s, h⟩ else 0

lemma ext_neg {I : Finset ℝ≥0} (v : I → ℝ) (s : ℝ≥0) : ext (-v) s = -ext v s := by
  unfold ext
  split_ifs <;> simp

lemma measurable_ext {I : Finset ℝ≥0} (s : ℝ≥0) : Measurable fun v : I → ℝ => ext v s := by
  by_cases h : s ∈ I
  · simp only [ext, dif_pos h]
    exact measurable_pi_apply _
  · simp only [ext, dif_neg h]
    exact measurable_const

omit [MeasurableSpace Ω] in
lemma ext_restrict {I : Finset ℝ≥0} (ω : Ω) {s : ℝ≥0} (h : s ∈ I) :
    ext (I.restrict (W · ω)) s = W s ω := by
  simp [ext, h, Finset.restrict]

/-- The approximating functional on the finite set of times. -/
noncomputable def hn (n : ℕ) (t : ℝ≥0) (v : times n t → ℝ) : ℝ :=
  ext v (tau n (ext v t))

lemma hn_odd (n : ℕ) (t : ℝ≥0) (v : times n t → ℝ) : hn n t (-v) = -hn n t v := by
  simp only [hn, tau, ext_neg, lvl_neg]

lemma hn_eq_sum (n : ℕ) (t : ℝ≥0) (v : times n t → ℝ) :
    hn n t v = ∑ k ∈ Finset.range (n * 2 ^ n + 1),
      if lvl n (ext v t) = k then ext v ((k : ℝ≥0) / 2 ^ n) else 0 := by
  rw [Finset.sum_ite_eq, if_pos (lvl_mem n _)]
  rfl

lemma measurable_hn (n : ℕ) (t : ℝ≥0) : Measurable (hn n t) := by
  have hl : Measurable fun v : times n t → ℝ => lvl n (ext v t) :=
    (measurable_lvl n).comp (measurable_ext t)
  rw [show hn n t = fun v => ∑ k ∈ Finset.range (n * 2 ^ n + 1),
      if lvl n (ext v t) = k then ext v ((k : ℝ≥0) / 2 ^ n) else 0 from funext (hn_eq_sum n t)]
  refine Finset.measurable_sum _ fun k _ => ?_
  exact Measurable.ite (hl (measurableSet_singleton k)) (measurable_ext _) measurable_const

/-- The approximation `F_n = W_{τ_n}` of `W_{(W_t)^2}`. -/
noncomputable def Fn (n : ℕ) (t : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  W (tau n (W t ω)) ω

omit [MeasurableSpace Ω] in
lemma Fn_eq (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    Fn n t W ω = hn n t ((times n t).restrict (W · ω)) := by
  simp only [hn, Fn]
  rw [ext_restrict ω (t_mem n t), ext_restrict ω (tau_mem n t _)]

lemma integral_Fn (hW : IsPreBrownianReal W P) (n : ℕ) (t : ℝ≥0) :
    ∫ ω, Fn n t W ω ∂P = 0 := by
  rw [show (fun ω => Fn n t W ω) = fun ω => hn n t ((times n t).restrict (W · ω))
    from funext (Fn_eq n t)]
  exact integral_odd_eq_zero hW _ (hn n t) (measurable_hn n t) (hn_odd n t)

lemma aestronglyMeasurable_Fn (hW : IsPreBrownianReal W P) (n : ℕ) (t : ℝ≥0) :
    AEStronglyMeasurable (Fn n t W) P := by
  rw [show Fn n t W = fun ω => hn n t ((times n t).restrict (W · ω)) from funext (Fn_eq n t)]
  exact ((measurable_hn n t).comp_aemeasurable (hW.hasLaw _).aemeasurable).aestronglyMeasurable

lemma integrable_Fn (hW : IsPreBrownianReal W P) (n : ℕ) (t : ℝ≥0) :
    Integrable (Fn n t W) P := by
  refine Integrable.mono'
    (g := fun ω => ∑ k ∈ Finset.range (n * 2 ^ n + 1), |W ((k : ℝ≥0) / 2 ^ n) ω|)
    (integrable_finsetSum _ fun k _ => (hW.integrable_eval _).abs)
    (aestronglyMeasurable_Fn hW n t) (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Fn, tau, Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun k : ℕ => |W ((k : ℝ≥0) / 2 ^ n) ω|)
    (fun k _ => abs_nonneg _) (lvl_mem n _)

/-! ## Step 3: second moment of the approximation -/

lemma memLp_two_eval (hW : IsPreBrownianReal W P) (s : ℝ≥0) : MemLp (W s) 2 P :=
  (hW.isGaussianProcess.hasGaussianLaw_eval s).memLp_two

lemma integral_sq_eval [IsProbabilityMeasure P] (hW : IsPreBrownianReal W P) (s : ℝ≥0) :
    ∫ ω, W s ω ^ 2 ∂P = s := by
  have h := hW.covariance_eval s s
  simp only [covariance, hW.integral_eval s, sub_zero, min_self] at h
  simpa [sq] using h

/-- The residual of `W s` after regression on `W t` is independent of `W t`. -/
lemma indepFun_resid [IsProbabilityMeasure P] (hW : IsPreBrownianReal W P) {t : ℝ≥0}
    (ht : t ≠ 0) (s : ℝ≥0) :
    IndepFun (W t) (fun ω => W s ω - ((min s t : ℝ≥0) : ℝ) / t * W t ω) P := by
  set c : ℝ := ((min s t : ℝ≥0) : ℝ) / t with hc
  have hG : HasGaussianLaw (fun ω => (W t ω, W s ω)) P :=
    hW.isGaussianProcess.hasGaussianLaw_prodMk
  have hG2 : HasGaussianLaw (fun ω => (W t ω, W s ω - c * W t ω)) P := by
    have := hG.map_fun ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ - c • ContinuousLinearMap.fst ℝ ℝ ℝ))
    simpa using this
  refine hG2.indepFun_of_covariance_eq_zero ?_
  have h1 := memLp_two_eval hW t
  have h2 := memLp_two_eval hW s
  have hsub : cov[W t, fun ω => W s ω - c * W t ω; P]
      = cov[W t, W s; P] - c * cov[W t, W t; P] := by
    rw [show (fun ω => W s ω - c * W t ω) = W s - fun ω => c * W t ω from rfl,
      covariance_sub_right h1 h2 (h1.const_mul c), covariance_const_mul_right]
  have htR : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  rw [hsub, hW.covariance_eval, hW.covariance_eval, min_self, min_comm t s, hc,
    div_mul_cancel₀ _ htR, sub_self]

lemma indicator_le_one (A : Set ℝ) (x : ℝ) : |A.indicator (1 : ℝ → ℝ) x| ≤ 1 := by
  by_cases h : x ∈ A <;> simp [h]

lemma integrable_indicator_mul (hW : IsPreBrownianReal W P) (t : ℝ≥0) {A : Set ℝ}
    (hA : MeasurableSet A) {f : Ω → ℝ} (hf : Integrable f P) :
    Integrable (fun ω => A.indicator 1 (W t ω) * f ω) P := by
  have hgm : AEStronglyMeasurable (fun ω => A.indicator (1 : ℝ → ℝ) (W t ω)) P :=
    ((measurable_const.indicator hA).comp_aemeasurable (hW.aemeasurable t)).aestronglyMeasurable
  refine Integrable.mono' hf.norm (hgm.mul hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (indicator_le_one A _)

/-- The key estimate: `E[1_A(W_t) W_s^2] ≤ E[1_A(W_t) W_t^2] + s P(W_t ∈ A)`. -/
lemma integral_indicator_mul_sq_le [IsProbabilityMeasure P] (hW : IsPreBrownianReal W P)
    {t : ℝ≥0} (ht : t ≠ 0) (s : ℝ≥0) {A : Set ℝ} (hA : MeasurableSet A) :
    ∫ ω, A.indicator 1 (W t ω) * W s ω ^ 2 ∂P ≤
      ∫ ω, A.indicator 1 (W t ω) * W t ω ^ 2 ∂P + (s : ℝ) * ∫ ω, A.indicator 1 (W t ω) ∂P := by
  set c : ℝ := ((min s t : ℝ≥0) : ℝ) / t with hc
  set Y : Ω → ℝ := fun ω => W s ω - c * W t ω with hY
  have htR : (0 : ℝ) < t := by
    have : 0 < t := pos_iff_ne_zero.2 ht
    exact_mod_cast this
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one htR]
    exact_mod_cast min_le_right s t
  have hind : IndepFun (W t) Y P := indepFun_resid hW ht s
  have hmt := memLp_two_eval hW t
  have hms := memLp_two_eval hW s
  have hmY : MemLp Y 2 P := hms.sub (hmt.const_mul c)
  have hYi : Integrable Y P := hmY.integrable one_le_two
  have hEY : ∫ ω, Y ω ∂P = 0 := by
    simp only [hY]
    rw [integral_sub (hW.integrable_eval s) ((hW.integrable_eval t).const_mul c),
      integral_const_mul, hW.integral_eval s, hW.integral_eval t]
    ring
  -- independence of functions of `W t` and of `Y`
  have hφ : Measurable fun x : ℝ => A.indicator (1 : ℝ → ℝ) x * x :=
    (measurable_const.indicator hA).mul measurable_id
  have hφ' : Measurable fun x : ℝ => A.indicator (1 : ℝ → ℝ) x :=
    measurable_const.indicator hA
  have hI2 : ∫ ω, (A.indicator 1 (W t ω) * W t ω) * Y ω ∂P = 0 := by
    have hi := (hind.comp hφ measurable_id).integral_mul_eq_mul_integral
      (hφ.comp_aemeasurable (hW.aemeasurable t)).aestronglyMeasurable hYi.aestronglyMeasurable
    simp only [Function.comp_def, id] at hi
    rw [show (fun ω => A.indicator 1 (W t ω) * W t ω * Y ω)
        = (fun ω => A.indicator 1 (W t ω) * W t ω) * Y from rfl, hi, hEY, mul_zero]
  have hI3 : ∫ ω, A.indicator 1 (W t ω) * Y ω ^ 2 ∂P
      = (∫ ω, A.indicator 1 (W t ω) ∂P) * ∫ ω, Y ω ^ 2 ∂P := by
    have hi := (hind.comp hφ' (measurable_id.pow_const 2)).integral_mul_eq_mul_integral
      (hφ'.comp_aemeasurable (hW.aemeasurable t)).aestronglyMeasurable
      (hmY.integrable_sq).aestronglyMeasurable
    simpa [Function.comp_def] using hi
  have hWY : ∫ ω, W t ω * Y ω ∂P = 0 := by
    have hi := hind.integral_mul_eq_mul_integral
      (hW.aemeasurable t).aestronglyMeasurable hYi.aestronglyMeasurable
    rw [show (fun ω => W t ω * Y ω) = W t * Y from rfl, hi, hEY, mul_zero]
  -- `E[Y^2] = s - c^2 t ≤ s`
  have hY2 : ∫ ω, Y ω ^ 2 ∂P ≤ s := by
    have hdec : ∀ ω, W s ω ^ 2 = c ^ 2 * W t ω ^ 2 + 2 * c * (W t ω * Y ω) + Y ω ^ 2 := by
      intro ω; simp only [hY]; ring
    have h := integral_sq_eval hW s
    simp_rw [hdec] at h
    have j1 : Integrable (fun ω => c ^ 2 * W t ω ^ 2) P := hmt.integrable_sq.const_mul _
    have j2 : Integrable (fun ω => 2 * c * (W t ω * Y ω)) P :=
      (hmt.integrable_mul hmY).const_mul _
    have j12 : Integrable (fun ω => c ^ 2 * W t ω ^ 2 + 2 * c * (W t ω * Y ω)) P := j1.add j2
    rw [integral_add j12 hmY.integrable_sq, integral_add j1 j2, integral_const_mul,
      integral_const_mul, integral_sq_eval hW t, hWY] at h
    nlinarith [mul_nonneg (sq_nonneg c) htR.le]
  -- assemble
  have hdec : ∀ ω, A.indicator 1 (W t ω) * W s ω ^ 2
      = c ^ 2 * (A.indicator 1 (W t ω) * W t ω ^ 2)
        + 2 * c * ((A.indicator 1 (W t ω) * W t ω) * Y ω)
        + A.indicator 1 (W t ω) * Y ω ^ 2 := by
    intro ω; simp only [hY]; ring
  have i1 : Integrable (fun ω => A.indicator 1 (W t ω) * W t ω ^ 2) P :=
    integrable_indicator_mul hW t hA hmt.integrable_sq
  have i2 : Integrable (fun ω => (A.indicator 1 (W t ω) * W t ω) * Y ω) P := by
    have := integrable_indicator_mul hW t hA (hmt.integrable_mul hmY)
    simpa [mul_assoc] using this
  have i3 : Integrable (fun ω => A.indicator 1 (W t ω) * Y ω ^ 2) P :=
    integrable_indicator_mul hW t hA hmY.integrable_sq
  have k1 : Integrable (fun ω => c ^ 2 * (A.indicator 1 (W t ω) * W t ω ^ 2)) P :=
    i1.const_mul _
  have k2 : Integrable (fun ω => 2 * c * ((A.indicator 1 (W t ω) * W t ω) * Y ω)) P :=
    i2.const_mul _
  have k12 : Integrable (fun ω => c ^ 2 * (A.indicator 1 (W t ω) * W t ω ^ 2)
      + 2 * c * ((A.indicator 1 (W t ω) * W t ω) * Y ω)) P := k1.add k2
  simp_rw [hdec]
  rw [integral_add k12 i3, integral_add k1 k2, integral_const_mul, integral_const_mul,
    hI2, hI3, mul_zero, add_zero]
  have hg0 : 0 ≤ ∫ ω, A.indicator (1 : ℝ → ℝ) (W t ω) ∂P :=
    integral_nonneg fun ω => by by_cases h : W t ω ∈ A <;> simp [h]
  have hI1 : 0 ≤ ∫ ω, A.indicator (1 : ℝ → ℝ) (W t ω) * W t ω ^ 2 ∂P :=
    integral_nonneg fun ω => mul_nonneg
      (by by_cases h : W t ω ∈ A <;> simp [h]) (sq_nonneg _)
  have hc2 : c ^ 2 ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hc2 hI1, mul_le_mul_of_nonneg_left hY2 hg0]

lemma tau_le (n : ℕ) (x : ℝ) : ((tau n x : ℝ≥0) : ℝ) ≤ x ^ 2 := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  simp only [tau, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
  rw [div_le_iff₀ h2]
  calc (lvl n x : ℝ) ≤ (⌊(2 : ℝ) ^ n * x ^ 2⌋₊ : ℝ) := Nat.cast_le.2 (min_le_left _ _)
    _ ≤ 2 ^ n * x ^ 2 := Nat.floor_le (by positivity)
    _ = x ^ 2 * 2 ^ n := mul_comm _ _

lemma sum_indicator_lvl (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n * 2 ^ n + 1), (lvl n ⁻¹' {k}).indicator (1 : ℝ → ℝ) x = 1 := by
  rw [Finset.sum_eq_single (lvl n x)]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · intro h; exact absurd (lvl_mem n x) h

lemma sum_time_indicator_lvl (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n * 2 ^ n + 1),
      (((k : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ) * (lvl n ⁻¹' {k}).indicator (1 : ℝ → ℝ) x
      = ((tau n x : ℝ≥0) : ℝ) := by
  rw [Finset.sum_eq_single (lvl n x)]
  · simp [tau]
  · intro k _ hk
    simp [Ne.symm hk]
  · intro h; exact absurd (lvl_mem n x) h

omit [MeasurableSpace Ω] in
lemma Fn_sq_eq (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    Fn n t W ω ^ 2 = ∑ k ∈ Finset.range (n * 2 ^ n + 1),
      (lvl n ⁻¹' {k}).indicator 1 (W t ω) * W ((k : ℝ≥0) / 2 ^ n) ω ^ 2 := by
  rw [Finset.sum_eq_single (lvl n (W t ω))]
  · simp [Fn, tau]
  · intro k _ hk
    simp [Ne.symm hk]
  · intro h; exact absurd (lvl_mem n _) h

/-- Uniform second-moment bound for the approximations. -/
lemma integral_Fn_sq_le [IsProbabilityMeasure P] (hW : IsPreBrownianReal W P) {t : ℝ≥0}
    (ht : t ≠ 0) (n : ℕ) : ∫ ω, Fn n t W ω ^ 2 ∂P ≤ 2 * t := by
  have hA : ∀ k : ℕ, MeasurableSet (lvl n ⁻¹' {k}) :=
    fun k => measurable_lvl n (measurableSet_singleton k)
  have hmt := memLp_two_eval hW t
  have hτm : Measurable fun x : ℝ => ((tau n x : ℝ≥0) : ℝ) :=
    (Measurable.of_discrete (f := fun m : ℕ => (((m : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ))).comp
      (measurable_lvl n)
  have hτi : Integrable (fun ω => ((tau n (W t ω) : ℝ≥0) : ℝ)) P := by
    refine Integrable.mono' hmt.integrable_sq
      (hτm.comp_aemeasurable (hW.aemeasurable t)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
    exact tau_le n _
  calc ∫ ω, Fn n t W ω ^ 2 ∂P
      = ∑ k ∈ Finset.range (n * 2 ^ n + 1),
          ∫ ω, (lvl n ⁻¹' {k}).indicator 1 (W t ω) * W ((k : ℝ≥0) / 2 ^ n) ω ^ 2 ∂P := by
        simp_rw [Fn_sq_eq]
        exact integral_finsetSum _ fun k _ =>
          integrable_indicator_mul hW t (hA k) (memLp_two_eval hW _).integrable_sq
    _ ≤ ∑ k ∈ Finset.range (n * 2 ^ n + 1),
          (∫ ω, (lvl n ⁻¹' {k}).indicator 1 (W t ω) * W t ω ^ 2 ∂P
            + (((k : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ) * ∫ ω, (lvl n ⁻¹' {k}).indicator 1 (W t ω) ∂P) :=
        Finset.sum_le_sum fun k _ => integral_indicator_mul_sq_le hW ht _ (hA k)
    _ = ∫ ω, W t ω ^ 2 ∂P + ∫ ω, ((tau n (W t ω) : ℝ≥0) : ℝ) ∂P := by
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [← integral_finsetSum _ fun k _ =>
            integrable_indicator_mul hW t (hA k) hmt.integrable_sq]
          congr 1
          funext ω
          rw [← Finset.sum_mul, sum_indicator_lvl, one_mul]
        · have hk : ∀ k ∈ Finset.range (n * 2 ^ n + 1), Integrable (fun ω =>
              (((k : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ) * (lvl n ⁻¹' {k}).indicator 1 (W t ω)) P := by
            intro k _
            refine ((integrable_indicator_mul hW t (hA k) (integrable_const (1 : ℝ))).const_mul
              (((k : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ)).congr (Filter.Eventually.of_forall fun ω => ?_)
            simp
          rw [Finset.sum_congr rfl fun k _ => (integral_const_mul _ _).symm,
            ← integral_finsetSum _ hk]
          congr 1
          funext ω
          exact sum_time_indicator_lvl n _
    _ ≤ t + t := by
        rw [integral_sq_eval hW t]
        refine add_le_add le_rfl ?_
        calc ∫ ω, ((tau n (W t ω) : ℝ≥0) : ℝ) ∂P ≤ ∫ ω, W t ω ^ 2 ∂P :=
              integral_mono hτi hmt.integrable_sq fun ω => tau_le n _
          _ = t := integral_sq_eval hW t
    _ = 2 * t := by ring

/-! ## Step 4: passage to the limit -/

/-- The quantity of the problem: `W` evaluated at the random time `(W_t)^2`. -/
noncomputable def Flim (t : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  W ⟨W t ω ^ 2, sq_nonneg _⟩ ω

lemma tendsto_tau (x : ℝ) :
    Filter.Tendsto (fun n => ((tau n x : ℝ≥0) : ℝ)) Filter.atTop (nhds (x ^ 2)) := by
  have hlow : ∀ᶠ n in Filter.atTop, x ^ 2 - (1 / 2 : ℝ) ^ n ≤ ((tau n x : ℝ≥0) : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop ⌈x ^ 2⌉₊] with n hn
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    have hy : 0 ≤ (2 : ℝ) ^ n * x ^ 2 := by positivity
    have hcap : ⌊(2 : ℝ) ^ n * x ^ 2⌋₊ ≤ n * 2 ^ n := by
      have hx : x ^ 2 ≤ n := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
      have h1 : (⌊(2 : ℝ) ^ n * x ^ 2⌋₊ : ℝ) ≤ ((n * 2 ^ n : ℕ) : ℝ) := by
        calc (⌊(2 : ℝ) ^ n * x ^ 2⌋₊ : ℝ) ≤ 2 ^ n * x ^ 2 := Nat.floor_le hy
          _ ≤ 2 ^ n * n := mul_le_mul_of_nonneg_left hx h2.le
          _ = ((n * 2 ^ n : ℕ) : ℝ) := by push_cast; ring
      exact_mod_cast h1
    have hl : lvl n x = ⌊(2 : ℝ) ^ n * x ^ 2⌋₊ := min_eq_left hcap
    have e : (x ^ 2 - (1 / 2 : ℝ) ^ n) * 2 ^ n = 2 ^ n * x ^ 2 - 1 := by
      rw [sub_mul, div_pow, one_pow, div_mul_cancel₀ _ h2.ne']
      ring
    simp only [tau, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat, hl]
    rw [le_div_iff₀ h2, e]
    linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ n * x ^ 2)]
  have hg : Filter.Tendsto (fun n : ℕ => x ^ 2 - (1 / 2 : ℝ) ^ n) Filter.atTop (nhds (x ^ 2)) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    simpa using (tendsto_const_nhds (x := x ^ 2)).sub h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hg tendsto_const_nhds hlow
    (Filter.Eventually.of_forall fun n => tau_le n x)

omit [MeasurableSpace Ω] in
lemma tendsto_Fn {t : ℝ≥0} {ω : Ω} (hω : Continuous (W · ω)) :
    Filter.Tendsto (fun n => Fn n t W ω) Filter.atTop (nhds (Flim t W ω)) := by
  have h1 : Filter.Tendsto (fun n => tau n (W t ω)) Filter.atTop
      (nhds (⟨W t ω ^ 2, sq_nonneg _⟩ : ℝ≥0)) :=
    NNReal.tendsto_coe.1 (tendsto_tau _)
  exact (hω.tendsto _).comp h1

lemma ae_tendsto_Fn (hW : IsBrownianReal W P) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n => Fn n t W ω) Filter.atTop (nhds (Flim t W ω)) := by
  filter_upwards [hW.cont] with ω hω using tendsto_Fn hω

lemma aestronglyMeasurable_Flim (hW : IsBrownianReal W P) (t : ℝ≥0) :
    AEStronglyMeasurable (Flim t W) P :=
  aestronglyMeasurable_of_tendsto_ae Filter.atTop
    (fun n => aestronglyMeasurable_Fn hW.toIsPreBrownianReal n t) (ae_tendsto_Fn hW t)

lemma integrable_Fn_sq (hW : IsPreBrownianReal W P) (n : ℕ) (t : ℝ≥0) :
    Integrable (fun ω => Fn n t W ω ^ 2) P := by
  simp_rw [Fn_sq_eq]
  exact integrable_finsetSum _ fun k _ => integrable_indicator_mul hW t
    (measurable_lvl n (measurableSet_singleton k)) (memLp_two_eval hW _).integrable_sq

/-- Fatou: the limit is square integrable, with `E[F^2] ≤ 2t`. -/
lemma integrable_sq_Flim [IsProbabilityMeasure P] (hW : IsBrownianReal W P) {t : ℝ≥0}
    (ht : t ≠ 0) :
    Integrable (fun ω => Flim t W ω ^ 2) P ∧ ∫ ω, Flim t W ω ^ 2 ∂P ≤ 2 * t := by
  have hpre := hW.toIsPreBrownianReal
  have hlim := ae_tendsto_Fn hW t
  have hF2m : AEStronglyMeasurable (fun ω => Flim t W ω ^ 2) P :=
    (aestronglyMeasurable_Flim hW t).pow 2
  have hn : ∀ n, ∫⁻ ω, ENNReal.ofReal (Fn n t W ω ^ 2) ∂P ≤ ENNReal.ofReal (2 * t) := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_Fn_sq hpre n t)
      (Filter.Eventually.of_forall fun ω => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (integral_Fn_sq_le hpre ht n)
  have hliminf : ∀ᵐ ω ∂P, Filter.liminf (fun n => ENNReal.ofReal (Fn n t W ω ^ 2))
      Filter.atTop = ENNReal.ofReal (Flim t W ω ^ 2) := by
    filter_upwards [hlim] with ω hω
    exact ((ENNReal.continuous_ofReal.tendsto _).comp (hω.pow 2)).liminf_eq
  have hfat : ∫⁻ ω, ENNReal.ofReal (Flim t W ω ^ 2) ∂P ≤ ENNReal.ofReal (2 * t) := by
    calc ∫⁻ ω, ENNReal.ofReal (Flim t W ω ^ 2) ∂P
        = ∫⁻ ω, Filter.liminf (fun n => ENNReal.ofReal (Fn n t W ω ^ 2)) Filter.atTop ∂P :=
          lintegral_congr_ae (hliminf.mono fun ω h => h.symm)
      _ ≤ Filter.liminf (fun n => ∫⁻ ω, ENNReal.ofReal (Fn n t W ω ^ 2) ∂P) Filter.atTop :=
          lintegral_liminf_le' fun n => (integrable_Fn_sq hpre n t).aemeasurable.ennreal_ofReal
      _ ≤ Filter.liminf (fun _ : ℕ => ENNReal.ofReal (2 * t)) Filter.atTop :=
          Filter.liminf_le_liminf (Filter.Eventually.of_forall hn)
      _ = ENNReal.ofReal (2 * t) := Filter.liminf_const _
  have hF2i : Integrable (fun ω => Flim t W ω ^ 2) P := by
    refine ⟨hF2m, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω => sq_nonneg _)]
    exact lt_of_le_of_lt hfat ENNReal.ofReal_lt_top
  refine ⟨hF2i, ?_⟩
  have h2t : (0 : ℝ) ≤ 2 * t := by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff h2t, ofReal_integral_eq_lintegral_ofReal hF2i
    (Filter.Eventually.of_forall fun ω => sq_nonneg _)]
  exact hfat

lemma integrable_Flim [IsProbabilityMeasure P] (hW : IsBrownianReal W P) {t : ℝ≥0}
    (ht : t ≠ 0) : Integrable (Flim t W) P :=
  ((memLp_two_iff_integrable_sq (aestronglyMeasurable_Flim hW t)).2
    (integrable_sq_Flim hW ht).1).integrable one_le_two

lemma abs_le_min_add (x K : ℝ) (hK : 0 < K) : |x| ≤ min |x| K + x ^ 2 / K := by
  rcases le_total |x| K with h | h
  · rw [min_eq_left h]
    have : 0 ≤ x ^ 2 / K := by positivity
    linarith
  · rw [min_eq_right h]
    have h2 : |x| ≤ x ^ 2 / K := by
      rw [le_div_iff₀ hK, ← sq_abs]
      nlinarith [abs_nonneg x]
    linarith

/-- Truncation: `E[F] = 0`. -/
lemma integral_Flim [IsProbabilityMeasure P] (hW : IsBrownianReal W P) {t : ℝ≥0}
    (ht : t ≠ 0) : ∫ ω, Flim t W ω ∂P = 0 := by
  have hpre := hW.toIsPreBrownianReal
  have hFm := aestronglyMeasurable_Flim hW t
  have hFi := integrable_Flim hW ht
  obtain ⟨hF2i, hF2le⟩ := integrable_sq_Flim hW ht
  have hlim := ae_tendsto_Fn hW t
  have key : ∀ K : ℝ, 0 < K → |∫ ω, Flim t W ω ∂P| ≤ 8 * t / K := by
    intro K hK
    have hGm : ∀ n, AEStronglyMeasurable (fun ω => min |Fn n t W ω - Flim t W ω| K) P :=
      fun n => (continuous_abs.min continuous_const).comp_aestronglyMeasurable
        ((aestronglyMeasurable_Fn hpre n t).sub hFm)
    have hGb : ∀ n, ∀ᵐ ω ∂P, ‖min |Fn n t W ω - Flim t W ω| K‖ ≤ K := fun n =>
      Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) hK.le)]
        exact min_le_right _ _
    have hGlim : Filter.Tendsto (fun n => ∫ ω, min |Fn n t W ω - Flim t W ω| K ∂P)
        Filter.atTop (nhds 0) := by
      have h := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ))
        (fun _ => K) hGm (integrable_const K) hGb (by
          filter_upwards [hlim] with ω hω
          have h2 : Filter.Tendsto (fun n => min |Fn n t W ω - Flim t W ω| K) Filter.atTop
              (nhds (min |Flim t W ω - Flim t W ω| K)) :=
            ((continuous_abs.min (continuous_const (y := K))).tendsto _).comp
              (hω.sub tendsto_const_nhds)
          simpa [min_eq_left hK.le] using h2)
      simpa using h
    have hbound : ∀ n, |∫ ω, Flim t W ω ∂P|
        ≤ ∫ ω, min |Fn n t W ω - Flim t W ω| K ∂P + 8 * t / K := by
      intro n
      have hFni := integrable_Fn hpre n t
      have hdi : Integrable (fun ω => Fn n t W ω - Flim t W ω) P := hFni.sub hFi
      have hGi : Integrable (fun ω => min |Fn n t W ω - Flim t W ω| K) P :=
        Integrable.mono' (integrable_const K) (hGm n) (hGb n)
      have hFn2 : MemLp (Fn n t W) 2 P :=
        (memLp_two_iff_integrable_sq (aestronglyMeasurable_Fn hpre n t)).2
          (integrable_Fn_sq hpre n t)
      have hF2 : MemLp (Flim t W) 2 P := (memLp_two_iff_integrable_sq hFm).2 hF2i
      have h2i : Integrable (fun ω => (Fn n t W ω - Flim t W ω) ^ 2) P :=
        (hFn2.sub hF2).integrable_sq
      have h2iK : Integrable (fun ω => (Fn n t W ω - Flim t W ω) ^ 2 / K) P :=
        h2i.div_const K
      have hsum : Integrable (fun ω => min |Fn n t W ω - Flim t W ω| K
          + (Fn n t W ω - Flim t W ω) ^ 2 / K) P := hGi.add h2iK
      have hEq : ∫ ω, Flim t W ω ∂P = -∫ ω, (Fn n t W ω - Flim t W ω) ∂P := by
        rw [integral_sub hFni hFi, integral_Fn hpre n t]
        ring
      have j1 : Integrable (fun ω => 2 * Fn n t W ω ^ 2) P :=
        (integrable_Fn_sq hpre n t).const_mul 2
      have j2 : Integrable (fun ω => 2 * Flim t W ω ^ 2) P := hF2i.const_mul 2
      have j12 : Integrable (fun ω => 2 * Fn n t W ω ^ 2 + 2 * Flim t W ω ^ 2) P := j1.add j2
      have hsq : ∫ ω, (Fn n t W ω - Flim t W ω) ^ 2 ∂P ≤ 8 * t := by
        calc ∫ ω, (Fn n t W ω - Flim t W ω) ^ 2 ∂P
            ≤ ∫ ω, (2 * Fn n t W ω ^ 2 + 2 * Flim t W ω ^ 2) ∂P :=
              integral_mono h2i j12 fun ω => by
                nlinarith [sq_nonneg (Fn n t W ω + Flim t W ω)]
          _ = 2 * ∫ ω, Fn n t W ω ^ 2 ∂P + 2 * ∫ ω, Flim t W ω ^ 2 ∂P := by
              rw [integral_add j1 j2, integral_const_mul, integral_const_mul]
          _ ≤ 8 * t := by nlinarith [integral_Fn_sq_le hpre ht n, hF2le]
      calc |∫ ω, Flim t W ω ∂P| = |∫ ω, (Fn n t W ω - Flim t W ω) ∂P| := by
            rw [hEq, abs_neg]
        _ ≤ ∫ ω, |Fn n t W ω - Flim t W ω| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ ω, (min |Fn n t W ω - Flim t W ω| K + (Fn n t W ω - Flim t W ω) ^ 2 / K) ∂P :=
            integral_mono hdi.abs hsum fun ω => abs_le_min_add _ K hK
        _ = ∫ ω, min |Fn n t W ω - Flim t W ω| K ∂P
              + (∫ ω, (Fn n t W ω - Flim t W ω) ^ 2 ∂P) / K := by
            rw [integral_add hGi h2iK, integral_div]
        _ ≤ ∫ ω, min |Fn n t W ω - Flim t W ω| K ∂P + 8 * t / K := by
            gcongr
    have h := hGlim.add_const (8 * (t : ℝ) / K)
    rw [zero_add] at h
    exact ge_of_tendsto' h hbound
  have h0 : |∫ ω, Flim t W ω ∂P| ≤ 0 :=
    ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat (8 * (t : ℝ)))
      ((Filter.eventually_gt_atTop 0).mono fun k hk => key k (by exact_mod_cast hk))
  exact abs_nonpos_iff.1 h0

/-- The statement of mo-144585, proved. -/
theorem main_proof :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : ℝ≥0 → Ω → ℝ), IsBrownianReal W P → ∀ t : ℝ≥0,
      Integrable (fun ω => W ⟨W t ω ^ 2, sq_nonneg _⟩ ω) P ∧
      ∫ ω, W ⟨W t ω ^ 2, sq_nonneg _⟩ ω ∂P = 0 := by
  intro Ω _ P _ W hW t
  by_cases ht : t = 0
  · subst ht
    have h0 : (fun ω => W ⟨W 0 ω ^ 2, sq_nonneg _⟩ ω) =ᵐ[P] fun _ => (0 : ℝ) := by
      filter_upwards [hW.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω
      have : (⟨W 0 ω ^ 2, sq_nonneg _⟩ : ℝ≥0) = 0 := by
        ext
        simp [hω]
      rw [this]
      exact hω
    refine ⟨(integrable_const (0 : ℝ)).congr h0.symm, ?_⟩
    rw [integral_congr_ae h0]
    simp
  · exact ⟨integrable_Flim hW ht, integral_Flim hW ht⟩

end OMA.P144585

theorem OMA.solution : type_of% @OMA.S_mo_144585.main :=
  OMA.P144585.main_proof
