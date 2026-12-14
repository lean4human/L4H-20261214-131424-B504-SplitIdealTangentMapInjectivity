import Target

open MvPolynomial DirectSum

abbrev AxesPolynomials := MvPolynomial Bool ℚ

noncomputable def axesRelation : Ideal AxesPolynomials :=
  Ideal.span {X false * X true}

abbrev AxesRing := AxesPolynomials ⧸ axesRelation

noncomputable def axesQuot : AxesPolynomials →ₐ[ℚ] AxesRing := Ideal.Quotient.mkₐ ℚ axesRelation

noncomputable def axesX : AxesRing := axesQuot (X false)
noncomputable def axesY : AxesRing := axesQuot (X true)

theorem axesXY : axesX * axesY = 0 := by
  rw [axesX, axesY, ← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

noncomputable def axesEvalPoly (first second : ℚ) : AxesPolynomials →ₐ[ℚ] ℚ :=
  aeval (fun b : Bool => if b then second else first)

noncomputable def axesEval (first second : ℚ) (h : first * second = 0) : AxesRing →ₐ[ℚ] ℚ :=
  Ideal.Quotient.liftₐ axesRelation (axesEvalPoly first second) (by
    have hker : axesRelation ≤ RingHom.ker (axesEvalPoly first second).toRingHom := by
      apply Ideal.span_le.mpr
      intro x hx
      have hx' : x = X false * X true := Set.mem_singleton_iff.mp hx
      rw [hx']
      change axesEvalPoly first second (X false * X true) = 0
      simp [axesEvalPoly, h]
    exact fun _ hx => hker hx)

@[simp] theorem axesEval_X (first second : ℚ) (h : first * second = 0) :
    axesEval first second h axesX = first := by
  change axesEvalPoly first second (X false) = first
  simp [axesEvalPoly]

@[simp] theorem axesEval_Y (first second : ℚ) (h : first * second = 0) :
    axesEval first second h axesY = second := by
  change axesEvalPoly first second (X true) = second
  simp [axesEvalPoly]

noncomputable def axesSplitEval : AxesRing →ₐ[ℚ] ℚ := axesEval 1 0 (by simp)
noncomputable def axesSplitIdeal : Ideal AxesRing := RingHom.ker axesSplitEval.toRingHom

theorem axesY_ne_zero : axesY ≠ 0 := by
  intro h
  have hf := congrArg (axesEval 0 1 (by simp)) h
  simp at hf

theorem axesY_mem_square : axesY ∈ axesSplitIdeal ^ 2 := by
  have hy : axesY ∈ axesSplitIdeal := by
    change axesSplitEval axesY = 0
    simp [axesSplitEval]
  have hx : 1 - axesX ∈ axesSplitIdeal := by
    change axesSplitEval (1 - axesX) = 0
    simp [axesSplitEval]
  have hp := Ideal.mul_mem_mul hx hy
  rw [sub_mul, one_mul, axesXY, sub_zero] at hp
  simpa only [pow_two] using hp

noncomputable def axesPiece (i : ℤ) : Submodule ℚ AxesRing :=
  if i < 0 then ⊥ else (homogeneousSubmodule Bool ℚ i.toNat).map axesQuot.toLinearMap

theorem axesPiece_neg {i : ℤ} (hi : i < 0) : axesPiece i = ⊥ := by simp [axesPiece, hi]

@[simp] theorem axesPiece_nat (i : ℕ) :
    axesPiece (i : ℤ) = (homogeneousSubmodule Bool ℚ i).map axesQuot.toLinearMap := by
  simp [axesPiece]

theorem axesPiece_mem_iff {i : ℤ} {a : AxesRing} (hi : 0 ≤ i) :
    a ∈ axesPiece i ↔ ∃ p : AxesPolynomials, p.IsHomogeneous i.toNat ∧ axesQuot p = a := by
  simp only [axesPiece, not_lt.mpr hi, ite_false, Submodule.mem_map,
    mem_homogeneousSubmodule, AlgHom.toLinearMap_apply]

noncomputable instance axesGradedMonoid : SetLike.GradedMonoid axesPiece where
  one_mem := by
    apply (axesPiece_mem_iff (by omega)).mpr
    exact ⟨1, by simpa using (isHomogeneous_C (σ := Bool) (1 : ℚ)), map_one _⟩
  mul_mem {i j} {a b} ha hb := by
    by_cases hi : i < 0
    · rw [axesPiece_neg hi, Submodule.mem_bot] at ha
      simp [ha]
    by_cases hj : j < 0
    · rw [axesPiece_neg hj, Submodule.mem_bot] at hb
      simp [hb]
    have hi' : 0 ≤ i := by omega
    have hj' : 0 ≤ j := by omega
    obtain ⟨pa, hpa, rfl⟩ := (axesPiece_mem_iff hi').mp ha
    obtain ⟨pb, hpb, rfl⟩ := (axesPiece_mem_iff hj').mp hb
    apply (axesPiece_mem_iff (by omega)).mpr
    refine ⟨pa * pb, ?_, map_mul _ _ _⟩
    simpa [Int.toNat_add hi' hj'] using hpa.mul hpb

theorem axesRelation_homogeneous :
    let _ := MvPolynomial.gradedAlgebra (σ := Bool) (R := ℚ)
    axesRelation.IsHomogeneous (homogeneousSubmodule Bool ℚ) := by
  let _ := MvPolynomial.gradedAlgebra (σ := Bool) (R := ℚ)
  unfold axesRelation
  apply Ideal.homogeneous_span
  intro x hx
  have hr : x = (X false * X true : AxesPolynomials) := Set.mem_singleton_iff.mp hx
  subst x
  exact ⟨2, (isHomogeneous_X ℚ false).mul (isHomogeneous_X ℚ true)⟩

theorem axesPiece_indep : iSupIndep axesPiece := by
  classical
  let _ := MvPolynomial.gradedAlgebra (σ := Bool) (R := ℚ)
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum i hi
  have hpre (j : ℤ) : ∃ p : AxesPolynomials,
      p.IsHomogeneous j.toNat ∧ (j ∈ s → axesQuot p = v j) ∧ (j < 0 → p = 0) := by
    by_cases hs : j ∈ s
    · by_cases hj : j < 0
      · have hjv := hv j hs
        rw [axesPiece_neg hj, Submodule.mem_bot] at hjv
        exact ⟨0, isHomogeneous_zero .., by simp [hjv], by simp⟩
      · obtain ⟨p, hp, he⟩ := (axesPiece_mem_iff (by omega)).mp (hv j hs)
        exact ⟨p, hp, fun _ => he, fun h => (hj h).elim⟩
    · exact ⟨0, isHomogeneous_zero .., by simp [hs], by simp⟩
  choose pre hhom hmap hneg using hpre
  have hsum_mem : (∑ j ∈ s, pre j) ∈ axesRelation := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change axesQuot (∑ j ∈ s, pre j) = 0
    rw [map_sum, ← hsum]
    exact Finset.sum_congr rfl (fun j hj => hmap j hj)
  by_cases hilt : i < 0
  · simpa [axesPiece_neg hilt] using hv i hi
  have hmem := homogeneousComponent_mem_of_mem axesRelation_homogeneous hsum_mem i.toNat
  have he : homogeneousComponent i.toNat (∑ j ∈ s, pre j) = pre i := by
    rw [map_sum, Finset.sum_eq_single i]
    · exact homogeneousComponent_eq_self (hhom i)
    · intro j _ hji
      by_cases hj : j < 0
      · simp [hneg j hj]
      · have hni : i.toNat ≠ j.toNat := by omega
        refine homogeneousComponent_eq_zero' i.toNat (pre j) (fun m hm hh => hni (hh.symm.trans ?_))
        have hw : (1 : Bool → ℕ) = (fun _ => 1) := rfl
        rw [Finsupp.degree_eq_weight_one (R := ℕ), ← hw]
        exact hhom j (mem_support_iff.mp hm)
    · exact fun hs => (hs hi).elim
  rw [he] at hmem
  rw [← hmap i hi]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem

theorem axesPiece_sup : ⨆ i, axesPiece i = ⊤ := by
  let _ := MvPolynomial.gradedAlgebra (σ := Bool) (R := ℚ)
  apply top_unique
  intro a ha
  clear ha
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := axesRelation) a
  change axesQuot p ∈ ⨆ i, axesPiece i
  induction p using DirectSum.Decomposition.inductionOn (homogeneousSubmodule Bool ℚ) with
  | zero => simp
  | homogeneous u =>
    rename_i n
    apply Submodule.mem_iSup_of_mem (i := (n : ℤ))
    rw [axesPiece_nat]
    exact ⟨u.val, u.property, rfl⟩
  | add p q hp hq =>
    rw [map_add]
    exact Submodule.add_mem _ hp hq

noncomputable instance axesGraded : GradedAlgebra axesPiece where
  toGradedMonoid := axesGradedMonoid
  toDecomposition :=
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top axesPiece_indep axesPiece_sup).chooseDecomposition

theorem axes_hsplit (g : ℤ → Submodule ℚ AxesRing) [GradedAlgebra g]
    (hzero : ∀ m : g 0, (m : AxesRing) = algebraMap ℚ AxesRing (axesSplitEval m)) :
    Function.Bijective ((Ideal.Quotient.mkₐ ℚ axesSplitIdeal).comp
      (SetLike.GradeZero.subalgebra g).val) := by
  let inc := (SetLike.GradeZero.subalgebra g).val
  let q := Ideal.Quotient.mkₐ ℚ axesSplitIdeal
  have hh : ∀ a : AxesRing, axesSplitEval a = 0 ↔ q a = 0 := by
    intro a
    change axesSplitEval a = 0 ↔ Ideal.Quotient.mk axesSplitIdeal a = 0
    exact (Ideal.Quotient.eq_zero_iff_mem (I := axesSplitIdeal)).symm
  constructor
  · intro u v huv
    have hq : q ((u : AxesRing) - (v : AxesRing)) = 0 := by
      have heq : q (u : AxesRing) = q (v : AxesRing) := huv
      rw [map_sub, heq, sub_self]
    have h := (hh _).mpr hq
    rw [map_sub, sub_eq_zero] at h
    apply Subtype.ext
    exact (hzero u).trans (h ▸ (hzero v).symm)
  · intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    let z : g 0 := ⟨algebraMap ℚ AxesRing (axesSplitEval r),
      (SetLike.GradeZero.subalgebra g).algebraMap_mem _⟩
    refine ⟨z, ?_⟩
    change q (z : AxesRing) = q r
    rw [← sub_eq_zero, ← map_sub]
    apply (hh _).mp
    change axesSplitEval (algebraMap ℚ AxesRing (axesSplitEval r) - r) = 0
    simp

theorem axes_tangent_fails (g : ℤ → Submodule ℚ AxesRing)
    [GradedAlgebra g] (hy : axesY ∈ g 1)
    (hzero : ∀ m : g 0, (m : AxesRing) = algebraMap ℚ AxesRing (axesSplitEval m)) :
    let inc := (SetLike.GradeZero.subalgebra g).val
    let q := Ideal.Quotient.mkₐ ℚ axesSplitIdeal
    let π := (AlgEquiv.ofBijective (q.comp inc) (axes_hsplit g hzero)).symm.toAlgHom.comp q
    ¬ Function.Injective (fun m : g 1 =>
      Ideal.Quotient.mkₐ ℚ (axesSplitIdeal ^ 2) ((m : AxesRing) - inc (π (m : AxesRing)))) := by
  dsimp only
  let inc := (SetLike.GradeZero.subalgebra g).val
  let q := Ideal.Quotient.mkₐ ℚ axesSplitIdeal
  let eqv := AlgEquiv.ofBijective (q.comp inc) (axes_hsplit g hzero)
  let π := eqv.symm.toAlgHom.comp q
  have hq : q axesY = 0 := by
    change Ideal.Quotient.mk axesSplitIdeal axesY = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by change axesSplitEval axesY = 0; simp [axesSplitEval])
  have hπ : π axesY = 0 := by
    change eqv.symm (q axesY) = 0
    rw [hq, map_zero]
  intro hinj
  have he := hinj (a₁ := ⟨axesY, hy⟩) (a₂ := 0) (by
    change Ideal.Quotient.mkₐ ℚ (axesSplitIdeal ^ 2) (axesY - inc (π axesY)) =
      Ideal.Quotient.mkₐ ℚ (axesSplitIdeal ^ 2) (0 - inc (π 0))
    rw [hπ, map_zero inc, sub_zero, map_zero π, map_zero inc, sub_zero, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr axesY_mem_square)
  exact axesY_ne_zero (congrArg Subtype.val he)

theorem axesPiece_X (b : Bool) : axesQuot (X b) ∈ axesPiece 1 := by
  apply (axesPiece_mem_iff (by omega)).mpr
  exact ⟨X b, isHomogeneous_X ℚ b, rfl⟩

theorem axesPiece_zero_eval (m : axesPiece 0) :
    (m : AxesRing) = algebraMap ℚ AxesRing (axesSplitEval m) := by
  obtain ⟨p, hp, hpm⟩ := (axesPiece_mem_iff (by omega)).mp m.property
  change p.IsHomogeneous 0 at hp
  have hp' : p ∈ homogeneousSubmodule Bool ℚ 0 := hp
  rw [homogeneousSubmodule_zero, Submodule.mem_one] at hp'
  obtain ⟨r, rfl⟩ := hp'
  rw [← hpm, AlgHom.commutes, AlgHom.commutes]
  simp


theorem axesPiece_semisimple : IsSemisimpleRing (axesPiece 0) := by
  let f := axesSplitEval.comp (SetLike.GradeZero.subalgebra axesPiece).val
  have fh : Function.Bijective f := by
    constructor
    · intro u v he
      apply Subtype.ext
      exact (axesPiece_zero_eval u).trans (he ▸ (axesPiece_zero_eval v).symm)
    · intro r
      exact ⟨algebraMap ℚ (SetLike.GradeZero.subalgebra axesPiece) r, f.commutes r⟩
  exact (AlgEquiv.ofBijective f fh).symm.toRingEquiv.isSemisimpleRing

theorem axesPiece_finite (i : ℤ) : Module.Finite ℚ (axesPiece i) := by
  apply Module.Finite.of_fg_top
  rw [Submodule.fg_top]
  by_cases hi : i < 0
  · rw [axesPiece_neg hi]; exact Submodule.fg_bot
  · rw [axesPiece, ite_eq_right hi]
    exact (homogeneousSubmodule_fg Bool ℚ _).map _

theorem axesPiece_standard :
    Algebra.adjoin ℚ ((axesPiece 0 : Set AxesRing) ∪ (axesPiece 1 : Set AxesRing)) = ⊤ := by
  let S := Algebra.adjoin ℚ ((axesPiece 0 : Set AxesRing) ∪ (axesPiece 1 : Set AxesRing))
  have hle : Algebra.adjoin ℚ (Set.range (X : Bool → AxesPolynomials)) ≤ S.comap axesQuot := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨b, rfl⟩
    exact Algebra.subset_adjoin (Or.inr (axesPiece_X b))
  rw [adjoin_range_X] at hle
  apply top_unique
  intro a _
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := axesRelation) a
  exact hle (show p ∈ (⊤ : Subalgebra ℚ AxesPolynomials) from trivial)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hf := h ℚ AxesRing axesPiece (fun _ hi => axesPiece_neg hi)
    axesPiece_semisimple axesPiece_standard axesPiece_finite axesSplitIdeal
    (axes_hsplit axesPiece axesPiece_zero_eval)
  exact axes_tangent_fails axesPiece (axesPiece_X true) axesPiece_zero_eval hf
