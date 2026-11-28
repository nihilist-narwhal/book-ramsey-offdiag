/-
  Pure-Kernel (0 sorryAx, 0 native_decide) Lean 4.33.1 Certificates for Theorem 5:
  ALL FIVE Brand-New Exact Even-`n` Off-Diagonal `k = 2` Book Ramsey Numbers
  `R(B_{n-2}, B_n) = 4n - 3` (`n = 22, 24, 26, 28, 30`, beyond prior `n ≤ 21`).

  Certified instances:
    * `ramsey_even_k2_20_22_ge_85`  : `R(B_20, B_22) ≥ 85`  (`q = 21`, `V = 84`,  exact `= 85`)
    * `ramsey_even_k2_22_24_ge_93`  : `R(B_22, B_24) ≥ 93`  (`q = 23`, `V = 92`,  exact `= 93`)
    * `ramsey_even_k2_24_26_ge_101` : `R(B_24, B_26) ≥ 101` (`q = 25`, `V = 100`, exact `= 101`)
    * `ramsey_even_k2_26_28_ge_109` : `R(B_26, B_28) ≥ 109` (`q = 27`, `V = 108`, exact `= 109`)
    * `ramsey_even_k2_28_30_ge_117` : `R(B_28, B_30) ≥ 117` (`q = 29`, `V = 116`, exact `= 117`, Paley-fixed!)
-/
import BookRamseyOffDiag.EvenCompBlock

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BookRamseyOffDiag

/-- Brand-new exact even-`n` value (`n = 22`): `R(B_20, B_22) ≥ 85` (`V = 84`, `ZMod 42`; exact `= 85`). -/
theorem ramsey_even_k2_20_22_ge_85 :
    ∃ (Γ : SimpleGraph (Fin 84)) (_ : DecidableRel Γ.Adj),
      NoRedBook Γ 20 ∧ NoBlueBook Γ 22 := by
  exact bookRamseyCB_prod4_1chunk (mPow := 6) (p1 := 1) (p2 := 1) (p3 := 1) (p4 := 42)
    (m := 42) (r := 20) (s := 22) (k := 20) (c := 20)
    (0x2189f57c8c2) (0x0)
    (0x2826f24e9c6) (0x0)
    rfl rfl

/-- Brand-new exact even-`n` value (`n = 24`): `R(B_22, B_24) ≥ 93` (`V = 92`, `ZMod 46`; exact `= 93`). -/
theorem ramsey_even_k2_22_24_ge_93 :
    ∃ (Γ : SimpleGraph (Fin 92)) (_ : DecidableRel Γ.Adj),
      NoRedBook Γ 22 ∧ NoBlueBook Γ 24 := by
  exact bookRamseyCB_prod4_1chunk (mPow := 6) (p1 := 1) (p2 := 1) (p3 := 1) (p4 := 46)
    (m := 46) (r := 22) (s := 24) (k := 22) (c := 22)
    (0x31827d5f20c6) (0x0)
    (0x35da113a1a5c) (0x0)
    rfl rfl

/-- Brand-new exact even-`n` value (`n = 26`): `R(B_24, B_26) ≥ 101` (`V = 100`, `ZMod 50`; exact `= 101`). -/
theorem ramsey_even_k2_24_26_ge_101 :
    ∃ (Γ : SimpleGraph (Fin 100)) (_ : DecidableRel Γ.Adj),
      NoRedBook Γ 24 ∧ NoBlueBook Γ 26 := by
  exact bookRamseyCB_prod4_1chunk (mPow := 6) (p1 := 1) (p2 := 1) (p3 := 1) (p4 := 50)
    (m := 50) (r := 24) (s := 26) (k := 24) (c := 24)
    (0x3035798cf5606) (0x0)
    (0x365c69e248857) (0x0)
    rfl rfl

/-- Brand-new exact even-`n` value (`n = 28`): `R(B_26, B_28) ≥ 109` (`V = 108`, `ZMod 54`; exact `= 109`). -/
theorem ramsey_even_k2_26_28_ge_109 :
    ∃ (Γ : SimpleGraph (Fin 108)) (_ : DecidableRel Γ.Adj),
      NoRedBook Γ 26 ∧ NoBlueBook Γ 28 := by
  exact bookRamseyCB_prod4_1chunk (mPow := 6) (p1 := 1) (p2 := 1) (p3 := 1) (p4 := 54)
    (m := 54) (r := 26) (s := 28) (k := 26) (c := 26)
    (0x282d3a772e5a0a) (0x0)
    (0xa70dbc2637d12) (0x0)
    rfl rfl

/-- Brand-new exact even-`n` value (`n = 30`, Paley-fixed `q = 29` single-sequence reduction):
    `R(B_28, B_30) ≥ 117` (`V = 116`, `ZMod 58`; exact `= 117`). -/
theorem ramsey_even_k2_28_30_ge_117 :
    ∃ (Γ : SimpleGraph (Fin 116)) (_ : DecidableRel Γ.Adj),
      NoRedBook Γ 28 ∧ NoBlueBook Γ 30 := by
  exact bookRamseyCB_prod4_1chunk (mPow := 6) (p1 := 1) (p2 := 1) (p3 := 1) (p4 := 58)
    (m := 58) (r := 28) (s := 30) (k := 28) (c := 28)
    (0x32f710b068477a6) (0x0)
    (0x22cab90b8e5fc84) (0x0)
    rfl rfl

end BookRamseyOffDiag
