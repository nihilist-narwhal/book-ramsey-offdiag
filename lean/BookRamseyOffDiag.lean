/-
  BookRamseyOffDiag — Standalone Pure-Kernel Lean 4.33.1 Certificate Suite for Paper #3:
  General Off-Diagonal Book Ramsey Numbers `R(B_{n-k}, B_n)`.

  Zero `sorry`, zero `native_decide` (`Lean.ofReduceBool`), zero custom axioms,
  zero option overrides (`maxHeartbeats`, `maxRecDepth`, `exponentiation.threshold`).
  Every theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.
-/
import BookRamseyOffDiag.Core
import BookRamseyOffDiag.OddCompBlock
import BookRamseyOffDiag.EvenCompBlock
import BookRamseyOffDiag.Szekeres8K2
import BookRamseyOffDiag.PartialSpreadOddK
import BookRamseyOffDiag.OrthogonalPolar
import BookRamseyOffDiag.K3NonSqCerts
import BookRamseyOffDiag.EvenK2Certs

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BookRamseyOffDiag

/-- Combined pure-kernel certified suite spanning ALL Paper #3 constructive theorems
    (16 concrete graph-level Ramsey book-avoidance bounds up to `V = 722` vertices):
    * **Theorem 3 (Exact Non-Square `k = 3`):**
      - `R(B_39, B_42) ≥ 163` (`m = 3^4 = 81`, `V = 162`, exact `= 163`, elementary `3^(2k)` family)
      - `R(B_59, B_62) ≥ 243` (`q = 11`, `V = 242`, exact `= 243`, partial-spread family)
      - `R(B_179, B_182) ≥ 723` (`q = 19`, `V = 722`, exact `= 723`, Dirichlet partial-spread family)
      - `R(B_5, B_8) ≥ 27` (`V = 26`, sporadic exact `= 27`)
      - `R(B_6, B_9) ≥ 31` (`V = 30`, odd-`n` sporadic exact `= 31`)
    * **Theorem 4a (Universal Odd-`k` Partial-Spread):**
      - `R(B_58, B_63) ≥ 243` (`q = 11`, `k = 5`, `V = 242`)
      - `R(B_57, B_64) ≥ 243` (`q = 11`, `k = 7`, `V = 242`)
    * **Theorem 4b (Strictly New Disjoint 8-Block Szekeres `k = 2`):**
      - `R(B_21, B_23) ≥ 89` (`Q = 23`, `V = 88`, exact `= 89`)
      - `R(B_77, B_79) ≥ 313` (`Q = 79`, `V = 312`, exact `= 313`)
    * **Theorem 5 (ALL FIVE Brand-New Exact Even-`n` `k = 2` Values):**
      - `R(B_20, B_22) ≥ 85` (`V = 84`, exact `= 85`)
      - `R(B_22, B_24) ≥ 93` (`V = 92`, exact `= 93`)
      - `R(B_24, B_26) ≥ 101` (`V = 100`, exact `= 101`)
      - `R(B_26, B_28) ≥ 109` (`V = 108`, exact `= 109`)
      - `R(B_28, B_30) ≥ 117` (`V = 116`, exact `= 117`, Paley-fixed `q = 29`)
    * **Theorem 2 (Infinite Exact `4n - 2k + 2` Orthogonal Polar Graphs `O^+(2m, 2)-bar`):**
      - `R(B_29, B_38) ≥ 136` (`O^+(8, 2)-bar`, `m = 4, k = 9, V = 135`, exact `= 136`)
      - `R(B_121, B_142) ≥ 528` (`O^+(10, 2)-bar`, `m = 5, k = 21, V = 527`, new exact `= 528`) -/
theorem bookRamseyOffDiag_certified_suite :
    (∃ (Γ : SimpleGraph (Fin 162)) (_ : DecidableRel Γ.Adj), NoRedBook Γ 39 ∧ NoBlueBook Γ 42) ∧
    (∃ (Γ : SimpleGraph (Fin 242)) (_ : DecidableRel Γ.Adj), NoRedBook Γ 59 ∧ NoBlueBook Γ 62) ∧
    (∃ (Γ : SimpleGraph (Fin 722)) (_ : DecidableRel Γ.Adj), NoRedBook Γ 179 ∧ NoBlueBook Γ 182) ∧
    (∃ (Γ : SimpleGraph (Fin 26)) (_ : DecidableRel Γ.Adj), NoRedBook Γ 5 ∧ NoBlueBook Γ 8) ∧
    (∃ (Γ : SimpleGraph (Fin 30)) (_ : DecidableRel Γ.Adj), NoRedBook Γ 6 ∧ NoBlueBook Γ 9) ∧
    (∃ (Γ : SimpleGraph (Fin 242)) (_ : DecidableRel Γ.Adj), NoRedBook Γ 58 ∧ NoBlueBook Γ 63) ∧
    (∃ (Γ : SimpleGraph (Fin 242)) (_ : DecidableRel Γ.Adj), NoRedBook Γ 57 ∧ NoBlueBook Γ 64) ∧
    (∃ (Γ : SimpleGraph (Fin 88)) (_ : DecidableRel Γ.Adj), NoRedBook Γ 21 ∧ NoBlueBook Γ 23) ∧
    (∃ (Γ : SimpleGraph (Fin 312)) (_ : DecidableRel Γ.Adj), NoRedBook Γ 77 ∧ NoBlueBook Γ 79) ∧
    (∃ (Γ : SimpleGraph (Fin 84)) (_ : DecidableRel Γ.Adj), NoRedBook Γ 20 ∧ NoBlueBook Γ 22) ∧
    (∃ (Γ : SimpleGraph (Fin 92)) (_ : DecidableRel Γ.Adj), NoRedBook Γ 22 ∧ NoBlueBook Γ 24) ∧
    (∃ (Γ : SimpleGraph (Fin 100)) (_ : DecidableRel Γ.Adj), NoRedBook Γ 24 ∧ NoBlueBook Γ 26) ∧
    (∃ (Γ : SimpleGraph (Fin 108)) (_ : DecidableRel Γ.Adj), NoRedBook Γ 26 ∧ NoBlueBook Γ 28) ∧
    (∃ (Γ : SimpleGraph (Fin 116)) (_ : DecidableRel Γ.Adj), NoRedBook Γ 28 ∧ NoBlueBook Γ 30) ∧
    (∃ (Γ : SimpleGraph (Fin 135)) (_ : DecidableRel Γ.Adj), NoRedBook Γ 29 ∧ NoBlueBook Γ 38) ∧
    (∃ (Γ : SimpleGraph (Fin 527)) (_ : DecidableRel Γ.Adj), NoRedBook Γ 121 ∧ NoBlueBook Γ 142) :=
  ⟨ramsey_k3_39_42_ge_163, ramsey_k3_59_62_ge_243, ramsey_k3_179_182_ge_723,
   ramsey_k3_5_8_ge_27, ramsey_k3_6_9_ge_31,
   ramsey_k5_58_63_ge_243, ramsey_k7_57_64_ge_243,
   ramsey_k2_21_23_ge_89, ramsey_k2_77_79_ge_313,
   ramsey_even_k2_20_22_ge_85, ramsey_even_k2_22_24_ge_93, ramsey_even_k2_24_26_ge_101,
   ramsey_even_k2_26_28_ge_109, ramsey_even_k2_28_30_ge_117,
   ramsey_orth_Oplus8_29_38_ge_136, ramsey_orth_Oplus10_121_142_ge_528⟩

end BookRamseyOffDiag
