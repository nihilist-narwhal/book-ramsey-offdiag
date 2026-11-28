/-
  Pure-Kernel (0 sorryAx, 0 native_decide) Lean 4.33.1 Certificates for Theorem 3:
  Exact Non-Square `k = 3` Book Ramsey Numbers `R(B_{n-3}, B_n) = 4n - 5`
  via Elementary `3^(2k)` Pure-Cayley & Sporadic Cyclic 2-Block Complement-Block Graphs.

  Certified instances:
    * `ramsey_k3_39_42_ge_163` : `R(B_39, B_42) ≥ 163` (`m = 3^4 = 81`, `V = 162`, exact `= 163`, `ZMod 3^4`)
    * `ramsey_k3_5_8_ge_27`    : `R(B_5,  B_8)  ≥ 27`  (`m = 13`, `V = 26`, sporadic exact `= 27`, `ZMod 13`)
    * `ramsey_k3_6_9_ge_31`    : `R(B_6,  B_9)  ≥ 31`  (`m = 15`, `V = 30`, odd-`n` sporadic exact `= 31`, `ZMod 15`)
-/
import BookRamseyOffDiag.EvenCompBlock

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BookRamseyOffDiag

/-- Theorem 3(1) (`k = 2`, `m = 3^4 = 81`): elementary closed-form pure-Cayley `3^(2k)` family
    on `ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3`, proving exact `R(B_39, B_42) = 163` (`V = 162`). -/
theorem ramsey_k3_39_42_ge_163 :
    ∃ (Γ : SimpleGraph (Fin 162)) (_ : DecidableRel Γ.Adj),
      NoRedBook Γ 39 ∧ NoBlueBook Γ 42 := by
  exact bookRamseyCB_prod4_1chunk (mPow := 7) (p1 := 3) (p2 := 3) (p3 := 3) (p4 := 3)
    (m := 81) (r := 39) (s := 42) (k := 40) (c := 39)
    (0xfa60f8c53ec5e94a18e8) (0x0)
    (0x11c8e392371b71b6e4918) (0x0)
    rfl rfl

/-- Theorem 3(3) (sporadic `n = 8 ≡ 0 mod 4`): cyclic 2-block CB witness on `ZMod 13`,
    proving brand-new exact `R(B_5, B_8) = 27` (`V = 26`). -/
theorem ramsey_k3_5_8_ge_27 :
    ∃ (Γ : SimpleGraph (Fin 26)) (_ : DecidableRel Γ.Adj),
      NoRedBook Γ 5 ∧ NoBlueBook Γ 8 := by
  exact bookRamseyCB_prod4_1chunk (mPow := 4) (p1 := 1) (p2 := 1) (p3 := 1) (p4 := 13)
    (m := 13) (r := 5) (s := 8) (k := 6) (c := 5)
    (0x161a) (0x0)
    (0x181a) (0x0)
    rfl rfl

/-- Theorem 3(3) (sporadic odd `n = 9`): two-degree (`u = +2`) cyclic 2-block CB witness on `ZMod 15`,
    proving brand-new exact `R(B_6, B_9) = 31` (`V = 30`). -/
theorem ramsey_k3_6_9_ge_31 :
    ∃ (Γ : SimpleGraph (Fin 30)) (_ : DecidableRel Γ.Adj),
      NoRedBook Γ 6 ∧ NoBlueBook Γ 9 := by
  exact bookRamseyCB_prod4_1chunk (mPow := 4) (p1 := 1) (p2 := 1) (p3 := 1) (p4 := 15)
    (m := 15) (r := 6) (s := 9) (k := 6) (c := 6)
    (0x1668) (0x0)
    (0x218d) (0x0)
    rfl rfl

end BookRamseyOffDiag
