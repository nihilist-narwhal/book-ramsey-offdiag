/-
  Pure-Kernel (0 sorryAx, 0 native_decide) Lean 4.33.1 Formalization of Lemma 1:
  General 2-Block Odd-Order Complement-Block Reduction (`oddCB_bookFree`) on `V = 2m`
  for Arbitrary Odd `k` (and Conference Specialization `oddCB_conf_bookFree`).

  Covers BOTH abelian Cayley constructions AND non-Cayley back-circulant partial-spread
  constructions `S = [[U, W], [W^T, -U]]` on any finite type `α` of cardinality `m`.
-/
import BookRamseyOffDiag.Core

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BookRamseyOffDiag

open Finset

/-- Block Seidel matrix entry `S = [[U, W], [W^T, -U]]` on `Bool × α`. -/
def oddCBSeidel {α : Type*} (U W : α → α → ℤ) (x y : Bool × α) : ℤ :=
  match x, y with
  | (false, i), (false, j) => U i j
  | (false, i), (true, j)  => W i j
  | (true, i),  (false, j) => W j i
  | (true, i),  (true, j)  => -U i j

/-- SimpleGraph on `Bool × α` whose Seidel matrix is `S = [[U, W], [W^T, -U]]`
    (red edge iff `S_{xy} = -1`). -/
def oddCBGraph {α : Type*} (U W : α → α → ℤ)
    (hUsym : ∀ i j, U j i = U i j)
    (hUdiag : ∀ i, U i i = 0) :
    SimpleGraph (Bool × α) where
  Adj x y := oddCBSeidel U W x y = -1
  symm := ⟨by
    rintro ⟨b1, i⟩ ⟨b2, j⟩ h
    cases b1 <;> cases b2 <;> simp only [oddCBSeidel] at h ⊢
    · rw [hUsym]; exact h
    · exact h
    · exact h
    · rw [hUsym]; exact h⟩
  loopless := ⟨by
    rintro ⟨b, i⟩ h
    cases b <;> simp only [oddCBSeidel, hUdiag, neg_zero] at h <;> omega⟩

instance instDecOddCBAdj {α : Type*} (U W : α → α → ℤ)
    (hUsym : ∀ i j, U j i = U i j)
    (hUdiag : ∀ i, U i i = 0) :
    DecidableRel (oddCBGraph U W hUsym hUdiag).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ = -1))

private lemma seidel_oddCBGraph {α : Type*} [DecidableEq α] (U W : α → α → ℤ)
    (hUsym : ∀ i j, U j i = U i j)
    (hUdiag : ∀ i, U i i = 0)
    (hUpm1 : ∀ i j, i ≠ j → U i j = -1 ∨ U i j = 1)
    (hWpm1 : ∀ i j, W i j = -1 ∨ W i j = 1)
    (x y : Bool × α) :
    seidel (oddCBGraph U W hUsym hUdiag) x y = oddCBSeidel U W x y := by
  rcases x with ⟨b1, i⟩; rcases y with ⟨b2, j⟩
  unfold seidel
  by_cases hxy : (b1, i) = (b2, j)
  · injection hxy with hb hij
    subst hb; subst hij
    cases b1 <;> simp [oddCBSeidel, hUdiag]
  · simp only [hxy, ↓reduceIte, oddCBGraph]
    cases b1 <;> cases b2 <;> simp only [oddCBSeidel]
    · have hij : i ≠ j := fun h => hxy (by subst h; rfl)
      rcases hUpm1 i j hij with h | h <;> simp [h]
    · rcases hWpm1 i j with h | h <;> simp [h]
    · rcases hWpm1 j i with h | h <;> simp [h]
    · have hij : i ≠ j := fun h => hxy (by subst h; rfl)
      rcases hUpm1 i j hij with h | h <;> simp [h]

/-- **Lemma 1 (`oddCB_bookFree` — General 2-Block Odd-Order Complement-Block Reduction):**
    Let `α` be any finite type of cardinality `m`, `U` a symmetric zero-diagonal `±1` matrix
    with constant row sum `u`, and `W` a `±1` matrix with constant row and column sum `k`
    commuting with `U` (`U W = W U`). If `r + s = m` and `s = r + k` (i.e. `m = 2n - k`,
    `V = 2m = 4n - 2k`, `r = n - k`, `s = n`) and for every `i ≠ j`:
      `(U^2 + W W^T)_{i, j} ≤ -2 u U_{i, j}` and `(U^2 + W^T W)_{i, j} ≤ -2 u U_{i, j}`,
    then `oddCBGraph U W` on `Bool × α` (`2m` vertices) avoids red `B_r` and blue `B_s`,
    proving `R(B_r, B_s) ≥ 2m + 1`. -/
theorem oddCB_bookFree {α : Type*} [Fintype α] [DecidableEq α]
    {m r s : ℕ} {u k : ℤ}
    (hcard : Fintype.card α = m)
    (hrs : r + s = m) (hk : (s : ℤ) - (r : ℤ) = k)
    (U W : α → α → ℤ)
    (hUsym : ∀ i j, U j i = U i j)
    (hUdiag : ∀ i, U i i = 0)
    (hUpm1 : ∀ i j, i ≠ j → U i j = -1 ∨ U i j = 1)
    (hWpm1 : ∀ i j, W i j = -1 ∨ W i j = 1)
    (hUrow : ∀ i, ∑ j : α, U i j = u)
    (hWrow : ∀ i, ∑ j : α, W i j = k)
    (hWcol : ∀ j, ∑ i : α, W i j = k)
    (hUW : ∀ i j, ∑ l : α, U i l * W l j = ∑ l : α, W i l * U l j)
    (hTop : ∀ i j, i ≠ j →
      (∑ l : α, U i l * U j l) + (∑ l : α, W i l * W j l) ≤ -2 * u * U i j)
    (hBot : ∀ i j, i ≠ j →
      (∑ l : α, U i l * U j l) + (∑ l : α, W l i * W l j) ≤ -2 * u * U i j) :
    NoRedBook (oddCBGraph U W hUsym hUdiag) r ∧
    NoBlueBook (oddCBGraph U W hUsym hUdiag) s := by
  let Γ := oddCBGraph U W hUsym hUdiag
  have hVcard : Fintype.card (Bool × α) = 2 * m := by
    rw [Fintype.card_prod, Fintype.card_bool, hcard]
  have hseid : ∀ x y : Bool × α, seidel Γ x y = oddCBSeidel U W x y :=
    seidel_oddCBGraph U W hUsym hUdiag hUpm1 hWpm1
  have hrowSum : ∀ (b : Bool) (i : α),
      ∑ z : Bool × α, seidel Γ (b, i) z = if b then k - u else u + k := by
    intro b i
    rw [Fintype.sum_prod_type]
    simp_rw [hseid, Fintype.sum_bool]
    cases b <;> simp only [oddCBSeidel, Bool.false_eq_true, ↓reduceIte]
    · rw [hUrow i, hWrow i]; ring
    · rw [Finset.sum_neg_distrib, hUrow i, hWcol i]; ring
  have hS2 : ∀ (b1 b2 : Bool) (i j : α),
      ∑ z : Bool × α, seidel Γ (b1, i) z * seidel Γ (b2, j) z =
        match b1, b2 with
        | false, false => (∑ l : α, U i l * U j l) + (∑ l : α, W i l * W j l)
        | false, true  => 0
        | true,  false => 0
        | true,  true  => (∑ l : α, U i l * U j l) + (∑ l : α, W l i * W l j) := by
    intro b1 b2 i j
    rw [Fintype.sum_prod_type]
    simp_rw [hseid, Fintype.sum_bool]
    cases b1 <;> cases b2 <;> simp only [oddCBSeidel]
    · ring
    · have h1 : ∑ l : α, U i l * W l j = ∑ l : α, W i l * U l j := hUW i j
      have h2 : ∑ l : α, W i l * (-U j l) = -(∑ l : α, W i l * U l j) := by
        simp_rw [mul_neg, Finset.sum_neg_distrib, hUsym j]
      have h3 : ∑ l : α, U i l * W l j + ∑ l : α, W i l * (-U j l) = 0 := by rw [h1, h2]; ring
      linarith
    · have h1 : ∑ l : α, U j l * W l i = ∑ l : α, W j l * U l i := hUW j i
      have h2 : ∑ l : α, W l i * U j l = ∑ l : α, U j l * W l i := by
        congr 1; funext l; ring
      have h3 : ∑ l : α, (-U i l) * W j l = -(∑ l : α, W j l * U l i) := by
        have hpt : ∀ l : α, (-U i l) * W j l = -(W j l * U l i) := fun l => by
          rw [hUsym l i]; ring
        simp_rw [hpt, Finset.sum_neg_distrib]
      rw [h2, h1, h3]; ring
    · have hpt : ∀ l : α, (-U i l) * (-U j l) = U i l * U j l := fun _ => by ring
      simp_rw [hpt]
  have hS2_le : ∀ (b1 b2 : Bool) (i j : α), (b1, i) ≠ (b2, j) →
      ∑ z : Bool × α, seidel Γ (b1, i) z * seidel Γ (b2, j) z ≤
        -seidel Γ (b1, i) (b2, j) *
          ((if b1 then k - u else u + k) + (if b2 then k - u else u + k) - 2 * k) := by
    intro b1 b2 i j hne
    rw [hS2 b1 b2 i j, hseid]
    cases b1 <;> cases b2 <;> simp only [oddCBSeidel, Bool.false_eq_true, ↓reduceIte]
    · have hij : i ≠ j := fun h => hne (by subst h; rfl)
      have ht := hTop i j hij
      linarith
    · have h0 : u + k + (k - u) - 2 * k = 0 := by ring
      rw [h0, mul_zero]
    · have h0 : k - u + (u + k) - 2 * k = 0 := by ring
      rw [h0, mul_zero]
    · have hij : i ≠ j := fun h => hne (by subst h; rfl)
      have hb := hBot i j hij
      linarith
  have hmZ : (m : ℤ) = (r : ℤ) + (s : ℤ) := by exact_mod_cast hrs.symm
  constructor
  · -- NoRedBook Γ r
    intro ⟨b1, i⟩ ⟨b2, j⟩ hadj
    have hne : (b1, i) ≠ (b2, j) := fun h => Γ.loopless.irrefl _ (h ▸ hadj)
    have h4 := four_mul_redCodeg Γ hadj
    have hS := hS2_le b1 b2 i j hne
    have hseid_ij : seidel Γ (b1, i) (b2, j) = -1 := by
      dsimp only [Γ]; simp [seidel, hne, hadj]
    rw [hVcard, hrowSum b1 i, hrowSum b2 j] at h4
    rw [hseid_ij] at hS
    set c : ℕ := (Finset.univ.filter (fun w => Γ.Adj (b1, i) w ∧ Γ.Adj (b2, j) w)).card
    have hbound : 4 * (c : ℤ) < 4 * (r : ℤ) := by push_cast at h4 ⊢; linarith
    omega
  · -- NoBlueBook Γ s
    intro ⟨b1, i⟩ ⟨b2, j⟩ hne hnot
    have h4 := four_mul_blueCodeg Γ hne hnot
    have hS := hS2_le b1 b2 i j hne
    have hseid_ij : seidel Γ (b1, i) (b2, j) = 1 := by
      dsimp only [Γ]; simp [seidel, hne, hnot]
    rw [hVcard, hrowSum b1 i, hrowSum b2 j] at h4
    rw [hseid_ij] at hS
    set c : ℕ := (Finset.univ.filter (fun w => w ≠ (b1, i) ∧ w ≠ (b2, j) ∧ ¬ Γ.Adj (b1, i) w ∧ ¬ Γ.Adj (b2, j) w)).card
    have hbound : 4 * (c : ℤ) < 4 * (s : ℤ) := by push_cast at h4 ⊢; linarith
    omega

/-- **Conference Specialization of Lemma 1 (`oddCB_conf_bookFree`):**
    When `U` is a conference graph Seidel matrix (`U 1 = 0`, `(U^2)_{ij} = -1` for `i ≠ j`),
    any commuting `±1` matrix `W` with row/col sum `k` and off-diagonal `(W W^T)_{ij}, (W^T W)_{ij} ≤ 1`
    gives a `2m`-vertex Ramsey `(B_r, B_s)` graph with `r + s = m`, `s - r = k`. -/
theorem oddCB_conf_bookFree {α : Type*} [Fintype α] [DecidableEq α]
    {m r s : ℕ} {k : ℤ}
    (hcard : Fintype.card α = m)
    (hrs : r + s = m) (hk : (s : ℤ) - (r : ℤ) = k)
    (U W : α → α → ℤ)
    (hUsym : ∀ i j, U j i = U i j)
    (hUdiag : ∀ i, U i i = 0)
    (hUpm1 : ∀ i j, i ≠ j → U i j = -1 ∨ U i j = 1)
    (hWpm1 : ∀ i j, W i j = -1 ∨ W i j = 1)
    (hUrow : ∀ i, ∑ j : α, U i j = 0)
    (hUsq : ∀ i j, i ≠ j → ∑ l : α, U i l * U j l = -1)
    (hWrow : ∀ i, ∑ j : α, W i j = k)
    (hWcol : ∀ j, ∑ i : α, W i j = k)
    (hUW : ∀ i j, ∑ l : α, U i l * W l j = ∑ l : α, W i l * U l j)
    (hWWt : ∀ i j, i ≠ j → ∑ l : α, W i l * W j l ≤ 1)
    (hWtW : ∀ i j, i ≠ j → ∑ l : α, W l i * W l j ≤ 1) :
    NoRedBook (oddCBGraph U W hUsym hUdiag) r ∧
    NoBlueBook (oddCBGraph U W hUsym hUdiag) s :=
  oddCB_bookFree hcard hrs hk U W hUsym hUdiag hUpm1 hWpm1 hUrow hWrow hWcol hUW
    (fun i j hij => by rw [hUsq i j hij]; have := hWWt i j hij; linarith)
    (fun i j hij => by rw [hUsq i j hij]; have := hWtW i j hij; linarith)

end BookRamseyOffDiag
