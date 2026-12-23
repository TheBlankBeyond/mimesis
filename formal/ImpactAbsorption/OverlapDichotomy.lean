import ImpactAbsorption.EnergyOverlapContinuous
import ImpactAbsorption.StrictImprovement

/-!
# The dichotomy in the class of all continuous laws
-/

namespace ImpactGeneral

open Real Set

theorem overlap_dichotomy_continuous {R eps : ℝ} {A : Set ℝ} (R1 : 1 < R) (Ac : IsCompact A)
    (Apos : A ⊆ Ioi 0) (e0 : 0 < eps) (e1 : eps ≤ exp (-1)) :
    ((∃ a ∈ A, Icc a (R * a) ⊆ A) →
      IsLeast {rho | ∃ Phi, Continuous0 Phi ∧ HasRatioA (Icc 1 R) (fun _ => A) eps Phi rho}
        (1 + log R / exp 1 - eps)) ∧
    ((¬ ∃ a ∈ A, Icc a (R * a) ⊆ A) →
      ∃ rho < 1 + log R / exp 1 - eps, ∃ Phi, Continuous0 Phi ∧
        HasRatioA (Icc 1 R) (fun _ => A) eps Phi rho ∧
        (∀ m ∈ Icc 1 R, ∀ u0 ∈ A, ∃ v, Motion Phi m u0 1 v)) := by
  have hM : Masses (Icc 1 R) R := masses_Icc R1.le
  have e1' : eps < 1 := lt_of_le_of_lt e1 (by rw [← exp_zero]; exact exp_lt_exp.mpr (by norm_num))
  obtain ⟨_, h2⟩ := overlap_dichotomy R1 Ac Apos e0 e1
  refine ⟨fun ⟨a, ha, h⟩ => ?_, fun h => ?_⟩
  · have a0 : 0 < a := Apos ha
    rw [← I_Icc R1.le e0 e1]
    refine least_ratio_continuous hM a0 (fun m hm => ?_) (fun _ _ => Apos) e0 e1'
    refine (Icc_subset_Icc_right ?_).trans h
    exact div_le_self (mul_nonneg (by linarith) a0.le) hm.1
  · obtain ⟨rho, lt, Phi, ad, r, mv⟩ := h2 h
    exact ⟨rho, lt, Phi, ⟨ad.cont, ad.nonneg⟩, r, mv⟩

end ImpactGeneral
