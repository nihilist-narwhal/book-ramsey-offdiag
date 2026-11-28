/-
  Pure-Kernel (0 sorryAx, 0 native_decide) Lean 4.33.1 Formalization of Theorem 4b:
  8-Block Szekeres Off-Diagonal `k = 2` Theorem (`szekeres8_k2_bookFree`):
  `R(B_{Q-2}, B_Q) ≥ 4Q - 3` (`R(B_{2q-1}, B_{2q+1}) ≥ 8q + 1`) for EVERY odd-order
  symmetric-skew Legendre pair on any finite `AddCommGroup G` of odd order `q`
  (both `eps = -1`, i.e. `Q ≡ 3 mod 8`, AND `eps = +1`, i.e. `Q ≡ 7 mod 8`).

  Certified strictly new disjoint exact instances:
    * `ramsey_k2_21_23_ge_89`  : `R(B_21, B_23) ≥ 89`  (`Q = 23`, `q = 11`, `V = 88`, exact `= 89`)
    * `ramsey_k2_77_79_ge_313` : `R(B_77, B_79) ≥ 313` (`Q = 79`, `q = 39`, `V = 312`, exact `= 313`)
-/
import BookRamseyOffDiag.Core

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BookRamseyOffDiag

open Finset

-- ============================================================================
-- Part 1: Fixed 4x4 / 8x8 Block Matrices (`W = -ε H`, Both `eps = -1` and `+1`)
-- ============================================================================

private def epsZ8k2 (epsPos : Bool) : ℤ :=
  if epsPos then 1 else -1

private def h4k2 (epsPos : Bool) (i j : Fin 4) : ℤ :=
  if epsPos then
    if i = j then 1 else -1
  else
    if i.val + j.val = 3 then -1 else 1

private def w4k2 (epsPos : Bool) (i j : Fin 4) : ℤ :=
  -epsZ8k2 epsPos * h4k2 epsPos i j

private def fin4LoK2 (a : Fin 8) (h : a.val < 4) : Fin 4 := ⟨a.val, h⟩
private def fin4HiK2 (a : Fin 8) (h : ¬ a.val < 4) : Fin 4 := ⟨a.val - 4, by omega⟩

private def mx8k2 (epsPos : Bool) (a b : Fin 8) : ℤ :=
  if ha : a.val < 4 then
    if hb : b.val < 4 then h4k2 epsPos (fin4LoK2 a ha) (fin4LoK2 b hb) else 0
  else
    if hb : b.val < 4 then 0 else -h4k2 epsPos (fin4HiK2 a ha) (fin4HiK2 b hb)

private def my8k2 (epsPos : Bool) (a b : Fin 8) : ℤ :=
  if ha : a.val < 4 then
    if hb : b.val < 4 then 0 else -epsZ8k2 epsPos * h4k2 epsPos (fin4LoK2 a ha) (fin4HiK2 b hb)
  else
    if hb : b.val < 4 then epsZ8k2 epsPos * h4k2 epsPos (fin4HiK2 a ha) (fin4LoK2 b hb) else 0

private def mi8k2 (epsPos : Bool) (a b : Fin 8) : ℤ :=
  if ha : a.val < 4 then
    if hb : b.val < 4 then
      if a = b then 0 else epsZ8k2 epsPos * h4k2 epsPos (fin4LoK2 a ha) (fin4LoK2 b hb)
    else
      w4k2 epsPos (fin4LoK2 a ha) (fin4HiK2 b hb)
  else
    if hb : b.val < 4 then
      w4k2 epsPos (fin4LoK2 b hb) (fin4HiK2 a ha)
    else
      if a = b then 0 else -epsZ8k2 epsPos * h4k2 epsPos (fin4HiK2 a ha) (fin4HiK2 b hb)

private def sig8k2 (epsPos : Bool) (a : Fin 8) : ℤ :=
  if a.val < 4 then 2 + epsZ8k2 epsPos else 2 - epsZ8k2 epsPos

private def cX8k2 (epsPos : Bool) (a b : Fin 8) : ℤ :=
  (if a = b then -8 * epsZ8k2 epsPos else 0) +
    ∑ c : Fin 8, (mx8k2 epsPos a c * mi8k2 epsPos b c + mi8k2 epsPos a c * mx8k2 epsPos b c)

private def cI8k2 (epsPos : Bool) (a b : Fin 8) : ℤ :=
  ∑ c : Fin 8, mi8k2 epsPos a c * mi8k2 epsPos b c

private lemma mx8k2_symm : ∀ epsPos a b, mx8k2 epsPos b a = mx8k2 epsPos a b := by decide
private lemma my8k2_skew : ∀ epsPos a b, my8k2 epsPos b a = -my8k2 epsPos a b := by decide
private lemma mi8k2_symm : ∀ epsPos a b, mi8k2 epsPos b a = mi8k2 epsPos a b := by decide
private lemma mi8k2_diag : ∀ epsPos a, mi8k2 epsPos a a = 0 := by decide

private lemma mi8k2_offdiag_pm1 :
    ∀ epsPos a b, a ≠ b → (mi8k2 epsPos a b = -1 ∨ mi8k2 epsPos a b = 1) := by decide

private lemma mx8k2_my8k2_pm1 :
    ∀ epsPos a b,
      (mx8k2 epsPos a b = 0 ∧ (my8k2 epsPos a b = -1 ∨ my8k2 epsPos a b = 1)) ∨
      (my8k2 epsPos a b = 0 ∧ (mx8k2 epsPos a b = -1 ∨ mx8k2 epsPos a b = 1)) := by decide

private lemma rowSum8k2_id :
    ∀ epsPos a,
      -(1 + epsZ8k2 epsPos) * (∑ c : Fin 8, mx8k2 epsPos a c) + (∑ c : Fin 8, mi8k2 epsPos a c) =
        sig8k2 epsPos a := by decide

private lemma mx8k2_sq :
    ∀ epsPos a b, ∑ c : Fin 8, mx8k2 epsPos a c * mx8k2 epsPos b c = if a = b then 4 else 0 := by decide

private lemma my8k2_sq :
    ∀ epsPos a b, ∑ c : Fin 8, my8k2 epsPos a c * my8k2 epsPos b c = if a = b then 4 else 0 := by decide

private lemma mx8k2_my8k2_comm :
    ∀ epsPos a b,
      ∑ c : Fin 8, mx8k2 epsPos a c * my8k2 epsPos b c =
        ∑ c : Fin 8, my8k2 epsPos a c * mx8k2 epsPos b c := by decide

private lemma my8k2_mi8k2_cancel :
    ∀ epsPos a b,
      ∑ c : Fin 8, (my8k2 epsPos a c * mi8k2 epsPos b c - mi8k2 epsPos a c * my8k2 epsPos b c) = 0 := by
  decide

private lemma cX8k2_bound_mx :
    ∀ epsPos a b, mx8k2 epsPos a b ≠ 0 →
      ((if a = b then -8 else 0) + cX8k2 epsPos a b * 1 ≤
          -(mx8k2 epsPos a b * 1) * (sig8k2 epsPos a + sig8k2 epsPos b - 4)) ∧
      ((if a = b then -8 else 0) + cX8k2 epsPos a b * (-1) ≤
          -(mx8k2 epsPos a b * (-1)) * (sig8k2 epsPos a + sig8k2 epsPos b - 4)) := by decide

private lemma cX8k2_bound_my :
    ∀ epsPos a b, mx8k2 epsPos a b = 0 →
      a ≠ b ∧ cX8k2 epsPos a b = 0 ∧ sig8k2 epsPos a + sig8k2 epsPos b - 4 = 0 := by decide

private lemma cI8k2_bound :
    ∀ epsPos a b, a ≠ b →
      cI8k2 epsPos a b ≤ -mi8k2 epsPos a b * (sig8k2 epsPos a + sig8k2 epsPos b - 4) := by decide

-- ============================================================================
-- Part 2: General 8-Block Szekeres k = 2 Theorem (`szekeres8_k2_bookFree`)
-- ============================================================================

section Szekeres8K2General

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private def xZeroK2 (X : Finset G) (d : G) : ℤ :=
  if d = 0 then 0 else if d ∈ X then 1 else -1

private def yZeroK2 (Y : Finset G) (d : G) : ℤ :=
  if d = 0 then 0 else if d ∈ Y then 1 else -1

private def deltaZK2 (d : G) : ℤ :=
  if d = 0 then 1 else 0

/-- 8-block Szekeres `k = 2` Seidel entry `S_{(a, u), (b, v)}` as a function of `d = v - u`. -/
def szekeres8K2Seidel (epsPos : Bool) (X Y : Finset G) (a b : Fin 8) (d : G) : ℤ :=
  mx8k2 epsPos a b * xZeroK2 X d + my8k2 epsPos a b * yZeroK2 Y d + mi8k2 epsPos a b * deltaZK2 d

private lemma xZeroK2_neg (X : Finset G) (hXsym : ∀ d : G, d ∈ X ↔ -d ∈ X) (d : G) :
    xZeroK2 X (-d) = xZeroK2 X d := by
  unfold xZeroK2
  by_cases hd : d = 0
  · subst hd; simp
  · have hnd : -d ≠ 0 := neg_ne_zero.mpr hd
    simp only [hd, hnd, ↓reduceIte]
    by_cases h : d ∈ X
    · simp [h, (hXsym d).mp h]
    · have h' : -d ∉ X := fun hm => h ((hXsym d).mpr hm)
      simp [h, h']

private lemma yZeroK2_neg (Y : Finset G) (hYskew : ∀ d : G, d ≠ 0 → (d ∈ Y ↔ -d ∉ Y)) (d : G) :
    yZeroK2 Y (-d) = -yZeroK2 Y d := by
  unfold yZeroK2
  by_cases hd : d = 0
  · subst hd; simp
  · have hnd : -d ≠ 0 := neg_ne_zero.mpr hd
    simp only [hd, hnd, ↓reduceIte]
    by_cases h : d ∈ Y
    · simp [h, (hYskew d hd).mp h]
    · have h' : -d ∈ Y := by by_contra hn; exact h ((hYskew d hd).mpr hn)
      simp [h, h']

private lemma deltaZK2_neg (d : G) : deltaZK2 (-d) = deltaZK2 d := by
  unfold deltaZK2; by_cases hd : d = 0
  · subst hd; simp
  · simp [hd, neg_ne_zero.mpr hd]

private lemma szekeres8K2Seidel_symm (epsPos : Bool) (X Y : Finset G)
    (hXsym : ∀ d : G, d ∈ X ↔ -d ∈ X)
    (hYskew : ∀ d : G, d ≠ 0 → (d ∈ Y ↔ -d ∉ Y))
    (a b : Fin 8) (d : G) :
    szekeres8K2Seidel epsPos X Y b a (-d) = szekeres8K2Seidel epsPos X Y a b d := by
  unfold szekeres8K2Seidel
  rw [mx8k2_symm, my8k2_skew, mi8k2_symm, xZeroK2_neg X hXsym, yZeroK2_neg Y hYskew, deltaZK2_neg]
  ring

private lemma szekeres8K2Seidel_diag (epsPos : Bool) (X Y : Finset G) (a : Fin 8) :
    szekeres8K2Seidel epsPos X Y a a 0 = 0 := by
  simp [szekeres8K2Seidel, xZeroK2, yZeroK2, mi8k2_diag]

private lemma szekeres8K2Seidel_offdiag_pm1 (epsPos : Bool) (X Y : Finset G)
    (a b : Fin 8) (d : G) (hne : a ≠ b ∨ d ≠ 0) :
    szekeres8K2Seidel epsPos X Y a b d = -1 ∨ szekeres8K2Seidel epsPos X Y a b d = 1 := by
  unfold szekeres8K2Seidel
  by_cases hd : d = 0
  · subst hd
    have hab : a ≠ b := hne.resolve_right (not_not.mpr rfl)
    simp only [xZeroK2, yZeroK2, deltaZK2, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one]
    exact mi8k2_offdiag_pm1 epsPos a b hab
  · simp only [xZeroK2, yZeroK2, deltaZK2, hd, ↓reduceIte, mul_zero, add_zero]
    rcases mx8k2_my8k2_pm1 epsPos a b with ⟨hmx, hmy⟩ | ⟨hmy, hmx⟩
    · simp only [hmx, zero_mul, zero_add]
      rcases hmy with h | h <;> (by_cases hy : d ∈ Y <;> simp [h, hy])
    · simp only [hmy, zero_mul, add_zero]
      rcases hmx with h | h <;> (by_cases hx : d ∈ X <;> simp [h, hx])

/-- The 8-block Szekeres `k = 2` graph on `Fin 8 × G` (`V = 8q = 4Q - 4` vertices). -/
def szekeres8K2Graph (epsPos : Bool) (X Y : Finset G)
    (hXsym : ∀ d : G, d ∈ X ↔ -d ∈ X)
    (hYskew : ∀ d : G, d ≠ 0 → (d ∈ Y ↔ -d ∉ Y)) :
    SimpleGraph (Fin 8 × G) where
  Adj u v := szekeres8K2Seidel epsPos X Y u.1 v.1 (v.2 - u.2) = -1
  symm := ⟨fun u v h => by
    have hs : u.2 - v.2 = -(v.2 - u.2) := by abel
    rw [hs, szekeres8K2Seidel_symm epsPos X Y hXsym hYskew]
    exact h⟩
  loopless := ⟨fun u h => by
    rw [sub_self, szekeres8K2Seidel_diag] at h
    omega⟩

instance instDecSzekeres8K2Adj (epsPos : Bool) (X Y : Finset G)
    (hXsym : ∀ d : G, d ∈ X ↔ -d ∈ X)
    (hYskew : ∀ d : G, d ≠ 0 → (d ∈ Y ↔ -d ∉ Y)) :
    DecidableRel (szekeres8K2Graph epsPos X Y hXsym hYskew).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ = -1))

private lemma seidel_szekeres8K2Graph (epsPos : Bool) (X Y : Finset G)
    (hXsym : ∀ d : G, d ∈ X ↔ -d ∈ X)
    (hYskew : ∀ d : G, d ≠ 0 → (d ∈ Y ↔ -d ∉ Y))
    (u v : Fin 8 × G) :
    seidel (szekeres8K2Graph epsPos X Y hXsym hYskew) u v =
      szekeres8K2Seidel epsPos X Y u.1 v.1 (v.2 - u.2) := by
  unfold seidel
  by_cases huv : u = v
  · subst huv; simp [szekeres8K2Seidel_diag]
  · have hne : u.1 ≠ v.1 ∨ v.2 - u.2 ≠ 0 := by
      by_cases hb : u.1 = v.1
      · right; intro h0; apply huv; exact Prod.ext hb (sub_eq_zero.mp h0).symm
      · left; exact hb
    simp only [huv, ↓reduceIte, szekeres8K2Graph]
    rcases szekeres8K2Seidel_offdiag_pm1 epsPos X Y u.1 v.1 (v.2 - u.2) hne with h | h <;> simp [h]

/-- **Theorem 4b (`szekeres8_k2_bookFree` — 8-Block Szekeres `k = 2` Theorem):**
    Over ANY finite `AddCommGroup G` of odd order `q ≥ 3` (`Q = 2q + 1`), any symmetric-skew
    Legendre pair `(X, Y)` (for either sign branch `epsPos : Bool`) produces an `8q`-vertex
    graph with `NoRedBook Γ (2 * q - 1) ∧ NoBlueBook Γ (2 * q + 1)`, proving
    `R(B_{Q-2}, B_Q) ≥ 4Q - 3`. -/
theorem szekeres8_k2_bookFree [Fintype G] (epsPos : Bool) {q : ℕ}
    (hq : 3 ≤ q) (hcard : Fintype.card G = q) (X Y : Finset G)
    (hX0 : ((0 : G) ∈ X) ↔ epsPos = true)
    (hXsym : ∀ d : G, d ∈ X ↔ -d ∈ X)
    (hXcard : 2 * X.card + 1 = q)
    (hY0 : (0 : G) ∈ Y)
    (hYskew : ∀ d : G, d ≠ 0 → (d ∈ Y ↔ -d ∉ Y))
    (hYcard : 2 * Y.card = q + 1)
    (hAA_BB : ∀ d : G, d ≠ 0 → 2 * (autoCorr X d + autoCorr Y d) + 1 = q) :
    NoRedBook (szekeres8K2Graph epsPos X Y hXsym hYskew) (2 * q - 1) ∧
    NoBlueBook (szekeres8K2Graph epsPos X Y hXsym hYskew) (2 * q + 1) := by
  let Γ := szekeres8K2Graph epsPos X Y hXsym hYskew
  have hxZero_decomp : ∀ d : G,
      xZeroK2 X d = (if d ∈ X then (1 : ℤ) else -1) - epsZ8k2 epsPos * deltaZK2 d := by
    intro d; unfold xZeroK2 deltaZK2 epsZ8k2
    by_cases hd : d = 0
    · subst hd
      cases epsPos
      · have h0 : (0 : G) ∉ X := fun hm => by simp [hX0] at hm
        simp [h0]
      · have h0 : (0 : G) ∈ X := hX0.mpr rfl
        simp [h0]
    · simp [hd]
  have hyZero_decomp : ∀ d : G,
      yZeroK2 Y d = (if d ∈ Y then (1 : ℤ) else -1) - deltaZK2 d := by
    intro d; unfold yZeroK2 deltaZK2
    by_cases hd : d = 0
    · subst hd; simp [hY0]
    · simp [hd]
  have hsum_chi : ∀ S : Finset G,
      ∑ t : G, (if t ∈ S then (1 : ℤ) else -1) = 2 * (S.card : ℤ) - (q : ℤ) := by
    intro S
    have hpt : ∀ t : G, (if t ∈ S then (1 : ℤ) else -1) = 2 * (if t ∈ S then (1 : ℤ) else 0) - 1 := by
      intro t; by_cases h : t ∈ S <;> simp [h]
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : ∑ t : G, (if t ∈ S then (1 : ℤ) else 0) = (S.card : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 2; ext t; simp
    have h2 : ∑ _ : G, (1 : ℤ) = (q : ℤ) := by
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one]
    rw [h1, h2]
  have hsum_deltaZ : ∀ u : G, ∑ w : G, deltaZK2 (w - u) = 1 := by
    intro u
    have hpt : ∀ w : G, deltaZK2 (w - u) = if w = u then (1 : ℤ) else 0 := by
      intro w; unfold deltaZK2; by_cases h : w = u
      · subst h; simp
      · simp [h, sub_ne_zero.mpr h]
    simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsum_xZero : ∀ u : G, ∑ w : G, xZeroK2 X (w - u) = -(1 + epsZ8k2 epsPos) := by
    intro u
    simp_rw [hxZero_decomp, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_deltaZ]
    have hshift : ∑ w : G, (if w - u ∈ X then (1 : ℤ) else -1) =
        ∑ t : G, (if t ∈ X then (1 : ℤ) else -1) :=
      Fintype.sum_equiv (Equiv.subRight u) _ _ (fun _ => rfl)
    rw [hshift, hsum_chi]
    have hXcardZ : 2 * (X.card : ℤ) + 1 = (q : ℤ) := by exact_mod_cast hXcard
    linarith
  have hsum_yZero : ∀ u : G, ∑ w : G, yZeroK2 Y (w - u) = 0 := by
    intro u
    simp_rw [hyZero_decomp, Finset.sum_sub_distrib, hsum_deltaZ]
    have hshift : ∑ w : G, (if w - u ∈ Y then (1 : ℤ) else -1) =
        ∑ t : G, (if t ∈ Y then (1 : ℤ) else -1) :=
      Fintype.sum_equiv (Equiv.subRight u) _ _ (fun _ => rfl)
    rw [hshift, hsum_chi]
    have hYcardZ : 2 * (Y.card : ℤ) = (q : ℤ) + 1 := by exact_mod_cast hYcard
    linarith
  have hsum_delta_left : ∀ (f : G → ℤ) (u v : G),
      ∑ w : G, deltaZK2 (w - u) * f (w - v) = f (u - v) := by
    intro f u v
    have hpt : ∀ w : G, deltaZK2 (w - u) * f (w - v) = if w = u then f (w - v) else 0 := by
      intro w; unfold deltaZK2; by_cases h : w = u
      · subst h; simp
      · simp [h, sub_ne_zero.mpr h]
    simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsum_delta_right : ∀ (f : G → ℤ) (u v : G),
      ∑ w : G, f (w - u) * deltaZK2 (w - v) = f (v - u) := by
    intro f u v
    have hpt : ∀ w : G, f (w - u) * deltaZK2 (w - v) = if w = v then f (w - u) else 0 := by
      intro w; unfold deltaZK2; by_cases h : w = v
      · subst h; simp
      · simp [h, sub_ne_zero.mpr h]
    simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsum_xy_comm : ∀ u v : G,
      (∑ w : G, xZeroK2 X (w - u) * yZeroK2 Y (w - v)) +
      (∑ w : G, yZeroK2 Y (w - u) * xZeroK2 X (w - v)) = 0 := by
    intro u v
    have heq : ∑ w : G, yZeroK2 Y (w - u) * xZeroK2 X (w - v) =
        -(∑ w : G, xZeroK2 X (w - u) * yZeroK2 Y (w - v)) := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.subLeft (u + v)) _ _ (fun w => ?_)
      have h1 : u + v - w - u = -(w - v) := by abel
      have h2 : u + v - w - v = -(w - u) := by abel
      change yZeroK2 Y (w - u) * xZeroK2 X (w - v) =
        -(xZeroK2 X (u + v - w - u) * yZeroK2 Y (u + v - w - v))
      rw [h1, h2, xZeroK2_neg X hXsym, yZeroK2_neg Y hYskew]; ring
    linarith
  have hsum_xx_yy_ne : ∀ u v : G, u ≠ v →
      (∑ w : G, xZeroK2 X (w - u) * xZeroK2 X (w - v)) +
      (∑ w : G, yZeroK2 Y (w - u) * yZeroK2 Y (w - v)) =
        -2 - 2 * epsZ8k2 epsPos * xZeroK2 X (v - u) := by
    intro u v huv
    let d := v - u
    have hd0 : d ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
    have hshiftX : ∑ w : G, xZeroK2 X (w - u) * xZeroK2 X (w - v) =
        ∑ t : G, xZeroK2 X t * xZeroK2 X (t - d) := by
      refine Fintype.sum_equiv (Equiv.subRight u) _ _ (fun w => ?_)
      have hs : w - u - d = w - v := by dsimp [d]; abel
      change xZeroK2 X (w - u) * xZeroK2 X (w - v) = xZeroK2 X (w - u) * xZeroK2 X (w - u - d)
      rw [hs]
    have hshiftY : ∑ w : G, yZeroK2 Y (w - u) * yZeroK2 Y (w - v) =
        ∑ t : G, yZeroK2 Y t * yZeroK2 Y (t - d) := by
      refine Fintype.sum_equiv (Equiv.subRight u) _ _ (fun w => ?_)
      have hs : w - u - d = w - v := by dsimp [d]; abel
      change yZeroK2 Y (w - u) * yZeroK2 Y (w - v) = yZeroK2 Y (w - u) * yZeroK2 Y (w - u - d)
      rw [hs]
    rw [hshiftX, hshiftY]
    have hXpt : ∀ t : G, xZeroK2 X t * xZeroK2 X (t - d) =
        (if t ∈ X then (1 : ℤ) else -1) * (if t - d ∈ X then (1 : ℤ) else -1) -
        epsZ8k2 epsPos * (deltaZK2 t * (if t - d ∈ X then (1 : ℤ) else -1)) -
        epsZ8k2 epsPos * ((if t ∈ X then (1 : ℤ) else -1) * deltaZK2 (t - d)) +
        (epsZ8k2 epsPos * epsZ8k2 epsPos) * (deltaZK2 t * deltaZK2 (t - d)) := by
      intro t; rw [hxZero_decomp t, hxZero_decomp (t - d)]; ring
    have hYpt : ∀ t : G, yZeroK2 Y t * yZeroK2 Y (t - d) =
        (if t ∈ Y then (1 : ℤ) else -1) * (if t - d ∈ Y then (1 : ℤ) else -1) -
        deltaZK2 t * (if t - d ∈ Y then (1 : ℤ) else -1) -
        (if t ∈ Y then (1 : ℤ) else -1) * deltaZK2 (t - d) +
        deltaZK2 t * deltaZK2 (t - d) := by
      intro t; rw [hyZero_decomp t, hyZero_decomp (t - d)]; ring
    have hdd0 : ∀ t : G, deltaZK2 t * deltaZK2 (t - d) = 0 := by
      intro t; unfold deltaZK2; by_cases ht : t = 0
      · subst ht; simp [neg_ne_zero.mpr hd0]
      · simp [ht]
    have hdLX : ∑ t : G, deltaZK2 t * (if t - d ∈ X then (1 : ℤ) else -1) =
        if -d ∈ X then 1 else -1 := by
      simpa using hsum_delta_left (fun z => if z ∈ X then (1 : ℤ) else -1) 0 d
    have hdRX : ∑ t : G, (if t ∈ X then (1 : ℤ) else -1) * deltaZK2 (t - d) =
        if d ∈ X then 1 else -1 := by
      simpa using hsum_delta_right (fun z => if z ∈ X then (1 : ℤ) else -1) 0 d
    have hdLY : ∑ t : G, deltaZK2 t * (if t - d ∈ Y then (1 : ℤ) else -1) =
        if -d ∈ Y then 1 else -1 := by
      simpa using hsum_delta_left (fun z => if z ∈ Y then (1 : ℤ) else -1) 0 d
    have hdRY : ∑ t : G, (if t ∈ Y then (1 : ℤ) else -1) * deltaZK2 (t - d) =
        if d ∈ Y then 1 else -1 := by
      simpa using hsum_delta_right (fun z => if z ∈ Y then (1 : ℤ) else -1) 0 d
    simp_rw [hXpt, hYpt, hdd0, mul_zero, add_zero, Finset.sum_sub_distrib, ← Finset.mul_sum,
             sum_chi_mul_shift hcard, hdLX, hdRX, hdLY, hdRY]
    have hXsym' : (if -d ∈ X then (1 : ℤ) else -1) = (if d ∈ X then (1 : ℤ) else -1) := by
      by_cases h : d ∈ X
      · simp [h, (hXsym d).mp h]
      · have h' : -d ∉ X := fun hm => h ((hXsym d).mpr hm)
        simp [h, h']
    have hYskew' : (if -d ∈ Y then (1 : ℤ) else -1) + (if d ∈ Y then (1 : ℤ) else -1) = 0 := by
      by_cases h : d ∈ Y
      · simp [h, (hYskew d hd0).mp h]
      · have h' : -d ∈ Y := by by_contra hn; exact h ((hYskew d hd0).mpr hn)
        simp [h, h']
    have hxd : (if d ∈ X then (1 : ℤ) else -1) = xZeroK2 X d := by simp [xZeroK2, hd0]
    have hXcardZ : 2 * (X.card : ℤ) + 1 = (q : ℤ) := by exact_mod_cast hXcard
    have hYcardZ : 2 * (Y.card : ℤ) = (q : ℤ) + 1 := by exact_mod_cast hYcard
    have hautoZ : 2 * ((autoCorr X d : ℤ) + (autoCorr Y d : ℤ)) + 1 = (q : ℤ) := by
      exact_mod_cast hAA_BB d hd0
    dsimp [d] at hxd ⊢
    rw [hXsym', hxd]
    linarith
  have hrowSum : ∀ (a : Fin 8) (u : G),
      ∑ z : Fin 8 × G, seidel Γ (a, u) z = sig8k2 epsPos a := by
    intro a u
    rw [Fintype.sum_prod_type]
    dsimp only [Γ]
    simp_rw [seidel_szekeres8K2Graph, szekeres8K2Seidel,
             Finset.sum_add_distrib, ← Finset.mul_sum,
             hsum_xZero, hsum_yZero, hsum_deltaZ, mul_zero, mul_one,
             Finset.sum_const_zero, add_zero, ← Finset.sum_mul]
    have hcomm : (∑ x : Fin 8, mx8k2 epsPos a x) * -(1 + epsZ8k2 epsPos) =
        -(1 + epsZ8k2 epsPos) * (∑ x : Fin 8, mx8k2 epsPos a x) := mul_comm _ _
    rw [hcomm, rowSum8k2_id]
  have hS2_expand : ∀ (a b : Fin 8) (u v : G),
      ∑ z : Fin 8 × G, seidel Γ (a, u) z * seidel Γ (b, v) z =
        (if a = b then (4 : ℤ) else 0) *
          (∑ w : G, xZeroK2 X (w - u) * xZeroK2 X (w - v) +
           ∑ w : G, yZeroK2 Y (w - u) * yZeroK2 Y (w - v)) +
        (∑ c : Fin 8, (mx8k2 epsPos a c * mi8k2 epsPos b c + mi8k2 epsPos a c * mx8k2 epsPos b c)) *
          xZeroK2 X (v - u) +
        cI8k2 epsPos a b * deltaZK2 (v - u) := by
    intro a b u v
    rw [Fintype.sum_prod_type]
    dsimp only [Γ]
    simp_rw [seidel_szekeres8K2Graph, szekeres8K2Seidel]
    have hpt : ∀ (c : Fin 8) (w : G),
        (mx8k2 epsPos a c * xZeroK2 X (w - u) + my8k2 epsPos a c * yZeroK2 Y (w - u) +
          mi8k2 epsPos a c * deltaZK2 (w - u)) *
        (mx8k2 epsPos b c * xZeroK2 X (w - v) + my8k2 epsPos b c * yZeroK2 Y (w - v) +
          mi8k2 epsPos b c * deltaZK2 (w - v)) =
        (mx8k2 epsPos a c * mx8k2 epsPos b c) * (xZeroK2 X (w - u) * xZeroK2 X (w - v)) +
        (my8k2 epsPos a c * my8k2 epsPos b c) * (yZeroK2 Y (w - u) * yZeroK2 Y (w - v)) +
        (mx8k2 epsPos a c * my8k2 epsPos b c) * (xZeroK2 X (w - u) * yZeroK2 Y (w - v)) +
        (my8k2 epsPos a c * mx8k2 epsPos b c) * (yZeroK2 Y (w - u) * xZeroK2 X (w - v)) +
        (mx8k2 epsPos a c * mi8k2 epsPos b c) * (xZeroK2 X (w - u) * deltaZK2 (w - v)) +
        (mi8k2 epsPos a c * mx8k2 epsPos b c) * (deltaZK2 (w - u) * xZeroK2 X (w - v)) +
        (my8k2 epsPos a c * mi8k2 epsPos b c) * (yZeroK2 Y (w - u) * deltaZK2 (w - v)) +
        (mi8k2 epsPos a c * my8k2 epsPos b c) * (deltaZK2 (w - u) * yZeroK2 Y (w - v)) +
        (mi8k2 epsPos a c * mi8k2 epsPos b c) * (deltaZK2 (w - u) * deltaZK2 (w - v)) := fun _ _ => by ring
    have hneg_uv : u - v = -(v - u) := by abel
    have hxx_neg : xZeroK2 X (u - v) = xZeroK2 X (v - u) := by rw [hneg_uv, xZeroK2_neg X hXsym]
    have hyy_neg : yZeroK2 Y (u - v) = -yZeroK2 Y (v - u) := by rw [hneg_uv, yZeroK2_neg Y hYskew]
    have hdd_neg : deltaZK2 (u - v) = deltaZK2 (v - u) := by rw [hneg_uv, deltaZK2_neg]
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum,
             hsum_delta_left, hsum_delta_right, hxx_neg, hyy_neg, hdd_neg,
             ← Finset.sum_mul, mx8k2_sq, my8k2_sq]
    have hxy_cancel :
        (∑ c : Fin 8, mx8k2 epsPos a c * my8k2 epsPos b c) *
          (∑ w : G, xZeroK2 X (w - u) * yZeroK2 Y (w - v)) +
        (∑ c : Fin 8, my8k2 epsPos a c * mx8k2 epsPos b c) *
          (∑ w : G, yZeroK2 Y (w - u) * xZeroK2 X (w - v)) = 0 := by
      rw [mx8k2_my8k2_comm]
      have hcomm := hsum_xy_comm u v
      calc (∑ c : Fin 8, my8k2 epsPos a c * mx8k2 epsPos b c) *
              (∑ w : G, xZeroK2 X (w - u) * yZeroK2 Y (w - v)) +
            (∑ c : Fin 8, my8k2 epsPos a c * mx8k2 epsPos b c) *
              (∑ w : G, yZeroK2 Y (w - u) * xZeroK2 X (w - v))
          = (∑ c : Fin 8, my8k2 epsPos a c * mx8k2 epsPos b c) *
              ((∑ w : G, xZeroK2 X (w - u) * yZeroK2 Y (w - v)) +
               (∑ w : G, yZeroK2 Y (w - u) * xZeroK2 X (w - v))) := by ring
        _ = 0 := by rw [hcomm, mul_zero]
    have hymi_cancel :
        (∑ c : Fin 8, my8k2 epsPos a c * mi8k2 epsPos b c) * yZeroK2 Y (v - u) +
        (∑ c : Fin 8, mi8k2 epsPos a c * my8k2 epsPos b c) * -yZeroK2 Y (v - u) = 0 := by
      have hc := my8k2_mi8k2_cancel epsPos a b
      rw [Finset.sum_sub_distrib] at hc
      calc (∑ c : Fin 8, my8k2 epsPos a c * mi8k2 epsPos b c) * yZeroK2 Y (v - u) +
            (∑ c : Fin 8, mi8k2 epsPos a c * my8k2 epsPos b c) * -yZeroK2 Y (v - u)
          = ((∑ c : Fin 8, my8k2 epsPos a c * mi8k2 epsPos b c) -
             (∑ c : Fin 8, mi8k2 epsPos a c * my8k2 epsPos b c)) * yZeroK2 Y (v - u) := by ring
        _ = 0 := by rw [hc, zero_mul]
    have hxmi :
        (∑ c : Fin 8, mx8k2 epsPos a c * mi8k2 epsPos b c) * xZeroK2 X (v - u) +
        (∑ c : Fin 8, mi8k2 epsPos a c * mx8k2 epsPos b c) * xZeroK2 X (v - u) =
        (∑ c : Fin 8, (mx8k2 epsPos a c * mi8k2 epsPos b c + mi8k2 epsPos a c * mx8k2 epsPos b c)) *
          xZeroK2 X (v - u) := by
      rw [Finset.sum_add_distrib]; ring
    dsimp only [cI8k2]
    linarith
  have hS2_le : ∀ (a b : Fin 8) (u v : G), (a, u) ≠ (b, v) →
      ∑ z : Fin 8 × G, seidel Γ (a, u) z * seidel Γ (b, v) z ≤
        -seidel Γ (a, u) (b, v) * (sig8k2 epsPos a + sig8k2 epsPos b - 4) := by
    intro a b u v hne
    rw [hS2_expand, seidel_szekeres8K2Graph]
    by_cases huv : u = v
    · subst huv
      have hab : a ≠ b := fun h => hne (by subst h; rfl)
      simp only [hab, ↓reduceIte, zero_mul, zero_add, sub_self, szekeres8K2Seidel,
                 xZeroK2, yZeroK2, deltaZK2, mul_zero, add_zero, mul_one]
      exact cI8k2_bound epsPos a b hab
    · have hd0 : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
      have hdel0 : deltaZK2 (v - u) = 0 := by simp [deltaZK2, hd0]
      rw [hsum_xx_yy_ne u v huv, hdel0, mul_zero, add_zero]
      have hlhs :
          (if a = b then (4 : ℤ) else 0) * (-2 - 2 * epsZ8k2 epsPos * xZeroK2 X (v - u)) +
          (∑ c : Fin 8, (mx8k2 epsPos a c * mi8k2 epsPos b c + mi8k2 epsPos a c * mx8k2 epsPos b c)) *
            xZeroK2 X (v - u) =
          (if a = b then -8 else 0) + cX8k2 epsPos a b * xZeroK2 X (v - u) := by
        unfold cX8k2; split_ifs <;> ring
      rw [hlhs]
      simp only [szekeres8K2Seidel, hdel0, mul_zero, add_zero]
      by_cases hmx : mx8k2 epsPos a b = 0
      · have ⟨hab, hcX0, hsig0⟩ := cX8k2_bound_my epsPos a b hmx
        simp [hab, hcX0, hsig0]
      · have hmy : my8k2 epsPos a b = 0 := by
          rcases mx8k2_my8k2_pm1 epsPos a b with ⟨h0, _⟩ | ⟨h0, _⟩
          · exact absurd h0 hmx
          · exact h0
        simp only [hmy, zero_mul, add_zero]
        have hbd := cX8k2_bound_mx epsPos a b hmx
        have hxpm : xZeroK2 X (v - u) = 1 ∨ xZeroK2 X (v - u) = -1 := by
          unfold xZeroK2; simp only [hd0, ↓reduceIte]; split_ifs <;> simp
        rcases hxpm with hx | hx <;> rw [hx]
        · exact hbd.1
        · exact hbd.2
  have hVcard : Fintype.card (Fin 8 × G) = 8 * q := by
    rw [Fintype.card_prod, Fintype.card_fin, hcard]
  have hq1 : 1 ≤ 2 * q := by omega
  constructor
  · -- NoRedBook Γ (2 * q - 1)
    intro ⟨a, u⟩ ⟨b, v⟩ hadj
    have hne : (a, u) ≠ (b, v) := fun h => Γ.loopless.irrefl _ (h ▸ hadj)
    have h4 := four_mul_redCodeg Γ hadj
    have hS := hS2_le a b u v hne
    have hseid : seidel Γ (a, u) (b, v) = -1 := by
      dsimp only [Γ]; simp [seidel, hne, hadj]
    rw [hVcard, hrowSum a u, hrowSum b v] at h4
    rw [hseid] at hS
    set c : ℕ := (Finset.univ.filter (fun w => Γ.Adj (a, u) w ∧ Γ.Adj (b, v) w)).card
    have hsub : ((2 * q - 1 : ℕ) : ℤ) = 2 * (q : ℤ) - 1 := by
      rw [Nat.cast_sub hq1]; push_cast; ring
    have hbound : 4 * (c : ℤ) < 4 * ((2 * q - 1 : ℕ) : ℤ) := by
      rw [hsub]; push_cast at h4; linarith
    omega
  · -- NoBlueBook Γ (2 * q + 1)
    intro ⟨a, u⟩ ⟨b, v⟩ hne hnot
    have h4 := four_mul_blueCodeg Γ hne hnot
    have hS := hS2_le a b u v hne
    have hseid : seidel Γ (a, u) (b, v) = 1 := by
      dsimp only [Γ]; simp [seidel, hne, hnot]
    rw [hVcard, hrowSum a u, hrowSum b v] at h4
    rw [hseid] at hS
    set c : ℕ := (Finset.univ.filter (fun w => w ≠ (a, u) ∧ w ≠ (b, v) ∧ ¬ Γ.Adj (a, u) w ∧ ¬ Γ.Adj (b, v) w)).card
    have hbound : 4 * (c : ℤ) < 4 * ((2 * q + 1 : ℕ) : ℤ) := by
      push_cast at h4 ⊢; linarith
    omega

end Szekeres8K2General

-- ============================================================================
-- Part 3: Pure-Kernel GMP Bitmask Reflection Bridge over `ZMod q`
-- ============================================================================

def checkSz8K2OneDiff (qPow q : ℕ) (x0 x1 y0 y1 d : ℕ) : Bool :=
  let nd := q - d
  if Nat.ble (nd + 1) d then true
  else
    let xx := countTree qPow 0 q (fun i =>
      let j := i + d
      let jmod := if Nat.ble q j then j - q else j
      getBit2 x0 x1 i && getBit2 x0 x1 jmod)
    let yy := countTree qPow 0 q (fun i =>
      let j := i + d
      let jmod := if Nat.ble q j then j - q else j
      getBit2 y0 y1 i && getBit2 y0 y1 jmod)
    Nat.beq (2 * (xx + yy) + 1) q

def checkSz8K2Header (epsPos : Bool) (qPow q : ℕ) (x0 x1 y0 y1 : ℕ) : Bool :=
  Nat.ble 3 q &&
  Nat.beq (q % 2) 1 &&
  Nat.ble q (2 ^ qPow) &&
  (getBit2 x0 x1 0 == epsPos) &&
  getBit2 y0 y1 0 &&
  allTree qPow 1 q (fun d =>
    let nd := q - d
    if Nat.ble (nd + 1) d then true
    else (getBit2 x0 x1 d == getBit2 x0 x1 nd) && (getBit2 y0 y1 d == !(getBit2 y0 y1 nd))) &&
  Nat.beq (2 * countTree qPow 0 q (fun i => getBit2 x0 x1 i) + 1) q &&
  Nat.beq (2 * countTree qPow 0 q (fun i => getBit2 y0 y1 i)) (q + 1)

def checkSz8K2DiffRange (rPow qPow q lo hi : ℕ) (x0 x1 y0 y1 : ℕ) : Bool :=
  allTree rPow lo hi (fun d => checkSz8K2OneDiff qPow q x0 x1 y0 y1 d)

theorem bookRamseySz8K2_of_forall {epsPos : Bool} {qPow q : ℕ} (x0 x1 y0 y1 : ℕ)
    (hhdr : checkSz8K2Header epsPos qPow q x0 x1 y0 y1 = true)
    (hdiffs : ∀ d : ℕ, 1 ≤ d → d < q → checkSz8K2OneDiff qPow q x0 x1 y0 y1 d = true) :
    ∃ (Γ : SimpleGraph (Fin (8 * q))) (_ : DecidableRel Γ.Adj),
      NoRedBook Γ (2 * q - 1) ∧ NoBlueBook Γ (2 * q + 1) := by
  simp only [checkSz8K2Header, Bool.and_eq_true, beq_iff_eq] at hhdr
  rcases hhdr with ⟨⟨⟨⟨⟨⟨⟨hq3_d, _hqodd_d⟩, hqp_d⟩, hx0⟩, hy0⟩, hsym_all⟩, hxcard_d⟩, hycard_d⟩
  have hq3 : 3 ≤ q := Nat.ble_eq.mp hq3_d
  have hqp : q ≤ 2 ^ qPow := Nat.ble_eq.mp hqp_d
  have hxcard_cnt : 2 * countTree qPow 0 q (fun i => getBit2 x0 x1 i) + 1 = q := Nat.beq_eq.mp hxcard_d
  have hycard_cnt : 2 * countTree qPow 0 q (fun i => getBit2 y0 y1 i) = q + 1 := Nat.beq_eq.mp hycard_d
  have : NeZero q := ⟨by omega⟩
  have hcard : Fintype.card (ZMod q) = q := ZMod.card q
  let X : Finset (ZMod q) := Finset.univ.filter (fun z : ZMod q => getBit2 x0 x1 z.val = true)
  let Y : Finset (ZMod q) := Finset.univ.filter (fun z : ZMod q => getBit2 y0 y1 z.val = true)
  have hcard_eq : ∀ (f : ℕ → Bool),
      (Finset.univ.filter (fun z : ZMod q => f z.val = true)).card = countTree qPow 0 q f := by
    intro f; rw [countTree_full q qPow hqp f]
    refine Finset.card_bij (fun z _ => ⟨z.val, ZMod.val_lt z⟩) ?_ ?_ ?_
    · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; exact hz
    · intro _ _ _ _ h; exact ZMod.val_injective q (congrArg Fin.val h)
    · intro ⟨i, hi⟩ hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      refine ⟨(i : ZMod q), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_natCast, Nat.mod_eq_of_lt hi]
        exact hf
      · ext; simp [ZMod.val_natCast, Nat.mod_eq_of_lt hi]
  have hXcard : 2 * X.card + 1 = q := by rw [hcard_eq]; exact hxcard_cnt
  have hYcard : 2 * Y.card = q + 1 := by rw [hcard_eq]; exact hycard_cnt
  have hX0 : ((0 : ZMod q) ∈ X) ↔ epsPos = true := by
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_zero, hx0]
  have hY0 : (0 : ZMod q) ∈ Y := by
    simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_zero, hy0]
  have hneg_val : ∀ z : ZMod q, z ≠ 0 → (-z).val = q - z.val := by
    intro z hz; rw [ZMod.neg_val, if_neg hz]
  have hsym_one : ∀ d : ZMod q, d ≠ 0 → d.val ≤ q - d.val →
      getBit2 x0 x1 d.val = getBit2 x0 x1 (-d).val ∧
      getBit2 y0 y1 d.val = !(getBit2 y0 y1 (-d).val) := by
    intro d hd0 hle
    have hd_pos : 1 ≤ d.val := Nat.pos_of_ne_zero (fun h => hd0 ((ZMod.val_eq_zero d).mp h))
    have hstep := allTree_sound _ qPow 1 q hsym_all d.val hd_pos (ZMod.val_lt d) (by have := ZMod.val_lt d; omega)
    have hnot : Nat.ble (q - d.val + 1) d.val = false := by
      cases hb : Nat.ble (q - d.val + 1) d.val with
      | false => rfl
      | true => have := Nat.ble_eq.mp hb; omega
    simp only [hnot, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hstep
    rw [hneg_val d hd0]; exact hstep
  have hXsym : ∀ d : ZMod q, d ∈ X ↔ -d ∈ X := by
    intro d; simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hd0 : d = 0
    · subst hd0; simp
    · by_cases hle : d.val ≤ q - d.val
      · rw [(hsym_one d hd0 hle).1]
      · have hle' : (-d).val ≤ q - (-d).val := by rw [hneg_val d hd0]; have := ZMod.val_lt d; omega
        have heq := (hsym_one (-d) (neg_ne_zero.mpr hd0) hle').1
        rw [neg_neg] at heq; rw [heq]
  have hYskew : ∀ d : ZMod q, d ≠ 0 → (d ∈ Y ↔ -d ∉ Y) := by
    intro d hd0; simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hle : d.val ≤ q - d.val
    · rw [(hsym_one d hd0 hle).2]; cases getBit2 y0 y1 (-d).val <;> decide
    · have hle' : (-d).val ≤ q - (-d).val := by rw [hneg_val d hd0]; have := ZMod.val_lt d; omega
      have heq := (hsym_one (-d) (neg_ne_zero.mpr hd0) hle').2
      rw [neg_neg] at heq; rw [heq]; cases getBit2 y0 y1 d.val <;> decide
  have hadd_mod : ∀ (z d : ZMod q),
      (z + d).val = if Nat.ble q (z.val + d.val) then z.val + d.val - q else z.val + d.val := by
    intro z d
    have hz := ZMod.val_lt z; have hd := ZMod.val_lt d
    rw [ZMod.val_add]
    by_cases hge : q ≤ z.val + d.val
    · have hb : Nat.ble q (z.val + d.val) = true := Nat.ble_eq.mpr hge
      rw [if_pos hb, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    · have hb : Nat.ble q (z.val + d.val) = false := by
        cases h : Nat.ble q (z.val + d.val) with
        | false => rfl
        | true => have := Nat.ble_eq.mp h; omega
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact Nat.mod_eq_of_lt (by omega)
  have hauto_eq : ∀ (m0 m1 : ℕ) (S : Finset (ZMod q))
      (hS : S = Finset.univ.filter (fun z : ZMod q => getBit2 m0 m1 z.val = true)) (d : ZMod q),
      autoCorr S d = countTree qPow 0 q (fun i =>
        let j := i + d.val
        let jmod := if Nat.ble q j then j - q else j
        getBit2 m0 m1 i && getBit2 m0 m1 jmod) := by
    intro m0 m1 S hS d
    rw [← hcard_eq]; unfold autoCorr; subst hS; congr 1; ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, hadd_mod]
  have hAA_BB_le : ∀ d : ZMod q, d ≠ 0 → d.val ≤ q - d.val →
      2 * (autoCorr X d + autoCorr Y d) + 1 = q := by
    intro d hd0 hle
    have hd_pos : 1 ≤ d.val := Nat.pos_of_ne_zero (fun h => hd0 ((ZMod.val_eq_zero d).mp h))
    have hstep := hdiffs d.val hd_pos (ZMod.val_lt d)
    have hnot : Nat.ble (q - d.val + 1) d.val = false := by
      cases hb : Nat.ble (q - d.val + 1) d.val with
      | false => rfl
      | true => have := Nat.ble_eq.mp hb; omega
    simp only [checkSz8K2OneDiff, hnot, Bool.false_eq_true, ↓reduceIte, Nat.beq_eq] at hstep
    rw [← hauto_eq x0 x1 X rfl d, ← hauto_eq y0 y1 Y rfl d] at hstep
    exact hstep
  have hAA_BB : ∀ d : ZMod q, d ≠ 0 → 2 * (autoCorr X d + autoCorr Y d) + 1 = q := by
    intro d hd0
    by_cases hle : d.val ≤ q - d.val
    · exact hAA_BB_le d hd0 hle
    · have hle' : (-d).val ≤ q - (-d).val := by rw [hneg_val d hd0]; have := ZMod.val_lt d; omega
      have hnd := hAA_BB_le (-d) (neg_ne_zero.mpr hd0) hle'
      rwa [autoCorr_neg X d, autoCorr_neg Y d] at hnd
  have hmain := szekeres8_k2_bookFree epsPos hq3 hcard X Y hX0 hXsym hXcard hY0 hYskew hYcard hAA_BB
  have hcard_V : Fintype.card (Fin 8 × ZMod q) = 8 * q := by
    rw [Fintype.card_prod, Fintype.card_fin, hcard]
  exact transport_bookFree (Fintype.equivFinOfCardEq hcard_V) _ hmain

theorem bookRamseySz8K2_1chunk {epsPos : Bool} {qPow q : ℕ} (x0 x1 y0 y1 : ℕ)
    (hhdr : checkSz8K2Header epsPos qPow q x0 x1 y0 y1 = true)
    (hd : checkSz8K2DiffRange qPow qPow q 1 q x0 x1 y0 y1 = true) :
    ∃ (Γ : SimpleGraph (Fin (8 * q))) (_ : DecidableRel Γ.Adj),
      NoRedBook Γ (2 * q - 1) ∧ NoBlueBook Γ (2 * q + 1) := by
  have hqp : q ≤ 2 ^ qPow := by
    simp only [checkSz8K2Header, Bool.and_eq_true] at hhdr
    exact Nat.ble_eq.mp hhdr.1.1.1.1.1.2
  exact bookRamseySz8K2_of_forall x0 x1 y0 y1 hhdr (fun d hd1 hdq =>
    allTree_sound _ qPow 1 q hd d hd1 hdq (by omega))

-- ============================================================================
-- Part 4: Certified Strictly New Disjoint 8-Block Szekeres k = 2 Bounds
-- ============================================================================

/-- First strictly new disjoint 8-block Szekeres `k = 2` value:
    `R(B_21, B_23) ≥ 89` (`Q = 23`, `q = 11`, `V = 88`; exact `= 89` by Dai & Lin Thm 1.2). -/
theorem ramsey_k2_21_23_ge_89 :
    ∃ (Γ : SimpleGraph (Fin 88)) (_ : DecidableRel Γ.Adj),
      NoRedBook Γ 21 ∧ NoBlueBook Γ 23 := by
  exact bookRamseySz8K2_1chunk (epsPos := true) (qPow := 4) (q := 11)
    (0x50b) (0x0) (0x659) (0x0) rfl rfl

/-- Second strictly new disjoint 8-block Szekeres `k = 2` value:
    `R(B_77, B_79) ≥ 313` (`Q = 79`, `q = 39`, `V = 312`; exact `= 313` by Dai & Lin Thm 1.2). -/
theorem ramsey_k2_77_79_ge_313 :
    ∃ (Γ : SimpleGraph (Fin 312)) (_ : DecidableRel Γ.Adj),
      NoRedBook Γ 77 ∧ NoBlueBook Γ 79 := by
  exact bookRamseySz8K2_1chunk (epsPos := true) (qPow := 6) (q := 39)
    (0x3382bd41cd) (0x0) (0x4490e8f6dd) (0x0) rfl rfl

end BookRamseyOffDiag
