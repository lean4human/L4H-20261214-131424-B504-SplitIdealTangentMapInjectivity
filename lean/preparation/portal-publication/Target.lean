import Mathlib

open DirectSum

/-- The affirmative assertion of Dramburg's Remark 4.6(2), arXiv:2609.03288v1. -/
noncomputable def wishpool_target_prop : Prop :=
  ∀ (k A : Type 0) [Field k] [Ring A] [Algebra k A]
    (g : ℤ → Submodule k A) [GradedAlgebra g],
    (∀ i < 0, g i = ⊥) →
    IsSemisimpleRing (g 0) →
    Algebra.adjoin k ((g 0 : Set A) ∪ (g 1 : Set A)) = ⊤ →
    (∀ i, Module.Finite k (g i)) →
    ∀ (J : Ideal A) [J.IsTwoSided],
      let inc := (SetLike.GradeZero.subalgebra g).val
      let q := Ideal.Quotient.mkₐ k J
      let q₀ := q.comp inc
      ∀ hsplit : Function.Bijective q₀,
        let π := (AlgEquiv.ofBijective q₀ hsplit).symm.toAlgHom.comp q
        -- The canonical map from J/J² to A/J² is injective.
        Function.Injective (fun m : g 1 =>
          Ideal.Quotient.mkₐ k (J ^ 2) ((m : A) - inc (π (m : A))))
