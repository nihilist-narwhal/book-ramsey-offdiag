/-
  Core Definitions, Universal Seidel Co-Degree Identities, Autocorrelation Helpers,
  and Pre-Split 256-Bit 2-Limb GMP Binary-Tree Reflection Primitives.

  Zero `sorry`, zero `native_decide`, zero custom axioms, zero option overrides.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BookRamseyOffDiag

open Finset

-- ============================================================================
-- Part 1: Exact Book-Free Graph Definitions (`R(B_r, B_s) ≥ V + 1`)
-- ============================================================================

/-- `G` has no red book `B_r`: every adjacent pair `(u, v)` has `< r` common neighbors. -/
def NoRedBook {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) : Prop :=
  ∀ u v : V, G.Adj u v → (Finset.univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card < r

/-- `G` has no blue book `B_s`: every distinct non-adjacent pair `(u, v)` has `< s` common
    non-neighbors distinct from `u` and `v`. -/
def NoBlueBook {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) : Prop :=
  ∀ u v : V, u ≠ v → ¬ G.Adj u v →
    (Finset.univ.filter (fun w => w ≠ u ∧ w ≠ v ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w)).card < s

/-- Transport `NoRedBook ∧ NoBlueBook` along any vertex equivalence `V ≃ W`. -/
theorem transport_bookFree {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e : V ≃ W) (G : SimpleGraph V) [DecidableRel G.Adj] {r s : ℕ}
    (hG : NoRedBook G r ∧ NoBlueBook G s) :
    ∃ (H : SimpleGraph W) (_ : DecidableRel H.Adj), NoRedBook H r ∧ NoBlueBook H s := by
  let H : SimpleGraph W := {
    Adj := fun u v => G.Adj (e.symm u) (e.symm v)
    symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
    loopless := ⟨fun u h => G.loopless.irrefl (e.symm u) h⟩
  }
  have : DecidableRel H.Adj := fun u v => inferInstanceAs (Decidable (G.Adj (e.symm u) (e.symm v)))
  refine ⟨H, this, ?_, ?_⟩
  · intro u v huv
    have hcard :
        (Finset.univ.filter (fun w : W => H.Adj u w ∧ H.Adj v w)).card =
        (Finset.univ.filter (fun w : V => G.Adj (e.symm u) w ∧ G.Adj (e.symm v) w)).card := by
      refine Finset.card_bij (fun w _ => e.symm w) ?_ ?_ ?_
      · intro w hw; simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw
      · intro _ _ _ _ h; exact e.symm.injective h
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        refine ⟨e w, ?_, e.symm_apply_apply w⟩
        simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
        exact hw
    rw [hcard]; exact hG.1 (e.symm u) (e.symm v) huv
  · intro u v hne hnot
    have hcard :
        (Finset.univ.filter (fun w : W => w ≠ u ∧ w ≠ v ∧ ¬ H.Adj u w ∧ ¬ H.Adj v w)).card =
        (Finset.univ.filter (fun w : V => w ≠ e.symm u ∧ w ≠ e.symm v ∧ ¬ G.Adj (e.symm u) w ∧ ¬ G.Adj (e.symm v) w)).card := by
      refine Finset.card_bij (fun w _ => e.symm w) ?_ ?_ ?_
      · intro w hw
        simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact ⟨fun h => hw.1 (e.symm.injective h), fun h => hw.2.1 (e.symm.injective h), hw.2.2⟩
      · intro _ _ _ _ h; exact e.symm.injective h
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        refine ⟨e w, ?_, e.symm_apply_apply w⟩
        simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
        exact ⟨fun h => hw.1 (by rw [← h, e.symm_apply_apply]),
               fun h => hw.2.1 (by rw [← h, e.symm_apply_apply]), hw.2.2⟩
    rw [hcard]; exact hG.2 (e.symm u) (e.symm v) (fun h => hne (e.symm.injective h)) hnot

-- ============================================================================
-- Part 2: Universal Seidel Co-Degree Identities for Any Finite SimpleGraph
-- ============================================================================

/-- Seidel adjacency matrix entry: `0` on diagonal, `-1` on red edges, `+1` on blue non-edges. -/
def seidel {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℤ :=
  if u = v then 0 else if G.Adj u v then -1 else 1

lemma seidel_symm {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    seidel G u v = seidel G v u := by
  unfold seidel
  by_cases h : u = v
  · subst h; simp
  · have h' : v ≠ u := Ne.symm h
    simp only [h, h', ↓reduceIte]
    by_cases ha : G.Adj u v
    · simp [ha, G.symm.symm _ _ ha]
    · have ha' : ¬ G.Adj v u := fun hba => ha (G.symm.symm _ _ hba)
      simp [ha, ha']

lemma four_mul_redCodeg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    4 * ((Finset.univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card : ℤ) =
      (Fintype.card V : ℤ) - 4 - (∑ w : V, seidel G u w) - (∑ w : V, seidel G v w) +
        (∑ w : V, seidel G u w * seidel G v w) := by
  have hne : u ≠ v := fun h => G.loopless.irrefl u (h ▸ huv)
  have hvu : G.Adj v u := G.symm.symm _ _ huv
  have hsu : seidel G u u = 0 := by simp [seidel]
  have hsv : seidel G v v = 0 := by simp [seidel]
  have hsuv : seidel G u v = -1 := by simp [seidel, hne, huv]
  have hsvu : seidel G v u = -1 := by simp [seidel, Ne.symm hne, hvu]
  have hsum_expand :
      ∑ w : V, (1 - seidel G u w) * (1 - seidel G v w) =
        (Fintype.card V : ℤ) - (∑ w : V, seidel G u w) - (∑ w : V, seidel G v w) +
          (∑ w : V, seidel G u w * seidel G v w) := by
    have hpt : ∀ w : V, (1 - seidel G u w) * (1 - seidel G v w) =
        1 - seidel G u w - seidel G v w + seidel G u w * seidel G v w := fun _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
             Finset.card_univ, nsmul_eq_mul, mul_one]
  have hsum_split :
      ∑ w : V, (1 - seidel G u w) * (1 - seidel G v w) =
        4 + ∑ w : V, (if G.Adj u w ∧ G.Adj v w then (4 : ℤ) else 0) := by
    have hpt : ∀ w : V,
        (1 - seidel G u w) * (1 - seidel G v w) =
          (if w = u then (2 : ℤ) else 0) + (if w = v then (2 : ℤ) else 0) +
          (if G.Adj u w ∧ G.Adj v w then (4 : ℤ) else 0) := by
      intro w
      by_cases hwu : w = u
      · subst hwu
        simp [hsu, hsvu, hne]
      · by_cases hwv : w = v
        · subst hwv
          simp [hsuv, hsv, hwu]
        · have huw : u ≠ w := Ne.symm hwu
          have hvw : v ≠ w := Ne.symm hwv
          by_cases hau : G.Adj u w <;> by_cases hav : G.Adj v w <;>
            simp [seidel, hwu, hwv, huw, hvw, hau, hav]
    simp_rw [hpt, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hsum_card :
      ∑ w : V, (if G.Adj u w ∧ G.Adj v w then (4 : ℤ) else 0) =
        4 * ((Finset.univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  linarith

lemma four_mul_blueCodeg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (hne : u ≠ v) (hnot : ¬ G.Adj u v) :
    4 * ((Finset.univ.filter (fun w => w ≠ u ∧ w ≠ v ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w)).card : ℤ) =
      (Fintype.card V : ℤ) - 4 + (∑ w : V, seidel G u w) + (∑ w : V, seidel G v w) +
        (∑ w : V, seidel G u w * seidel G v w) := by
  have hnot' : ¬ G.Adj v u := fun h => hnot (G.symm.symm _ _ h)
  have hsu : seidel G u u = 0 := by simp [seidel]
  have hsv : seidel G v v = 0 := by simp [seidel]
  have hsuv : seidel G u v = 1 := by simp [seidel, hne, hnot]
  have hsvu : seidel G v u = 1 := by simp [seidel, Ne.symm hne, hnot']
  have hsum_expand :
      ∑ w : V, (1 + seidel G u w) * (1 + seidel G v w) =
        (Fintype.card V : ℤ) + (∑ w : V, seidel G u w) + (∑ w : V, seidel G v w) +
          (∑ w : V, seidel G u w * seidel G v w) := by
    have hpt : ∀ w : V, (1 + seidel G u w) * (1 + seidel G v w) =
        1 + seidel G u w + seidel G v w + seidel G u w * seidel G v w := fun _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hsum_split :
      ∑ w : V, (1 + seidel G u w) * (1 + seidel G v w) =
        4 + ∑ w : V, (if w ≠ u ∧ w ≠ v ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w then (4 : ℤ) else 0) := by
    have hpt : ∀ w : V,
        (1 + seidel G u w) * (1 + seidel G v w) =
          (if w = u then (2 : ℤ) else 0) + (if w = v then (2 : ℤ) else 0) +
          (if w ≠ u ∧ w ≠ v ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w then (4 : ℤ) else 0) := by
      intro w
      by_cases hwu : w = u
      · subst hwu; simp [hsu, hsvu, hne]
      · by_cases hwv : w = v
        · subst hwv; simp [hsuv, hsv, hwu]
        · have huw : u ≠ w := Ne.symm hwu
          have hvw : v ≠ w := Ne.symm hwv
          by_cases hau : G.Adj u w <;> by_cases hav : G.Adj v w <;>
            simp [seidel, hwu, hwv, huw, hvw, hau, hav]
    simp_rw [hpt, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hsum_card :
      ∑ w : V, (if w ≠ u ∧ w ≠ v ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w then (4 : ℤ) else 0) =
        4 * ((Finset.univ.filter (fun w => w ≠ u ∧ w ≠ v ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w)).card : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  linarith

-- ============================================================================
-- Part 3: Autocorrelation & Periodic Autocorrelation Function (PAF) Helpers
-- ============================================================================

/-- Autocorrelation `|{x ∈ S | x + d ∈ S}|` on any finite `AddCommGroup`. -/
def autoCorr {G : Type*} [AddCommGroup G] [DecidableEq G] (S : Finset G) (d : G) : ℕ :=
  (S.filter (fun x => x + d ∈ S)).card

/-- Signed periodic autocorrelation function `PAF_S(d) = ∑_x s(x) s(x + d)` where
    `s(x) = -1` for `x ∈ S` and `+1` for `x ∉ S`. -/
def paf {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (S : Finset G) (d : G) : ℤ :=
  ∑ x : G, (if x ∈ S then (-1 : ℤ) else 1) * (if x + d ∈ S then (-1 : ℤ) else 1)

lemma autoCorr_eq_sub {G : Type*} [AddCommGroup G] [DecidableEq G] (S : Finset G) (d : G) :
    (S.filter (fun x => x - d ∈ S)).card = autoCorr S d := by
  unfold autoCorr
  refine Finset.card_bij (fun x _ => x - d) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.2, by simpa [sub_add_cancel] using hx.1⟩
  · intro _ _ _ _ h; exact sub_left_injective h
  · intro y hy
    simp only [Finset.mem_filter] at hy
    refine ⟨y + d, ?_, by abel⟩
    simp only [Finset.mem_filter]
    exact ⟨hy.2, by simpa [add_sub_cancel_right] using hy.1⟩

lemma autoCorr_neg {G : Type*} [AddCommGroup G] [DecidableEq G] (S : Finset G) (d : G) :
    autoCorr S (-d) = autoCorr S d := by
  have hsub : S.filter (fun x => x + -d ∈ S) = S.filter (fun x => x - d ∈ S) := by
    congr 1; funext x; rw [sub_eq_add_neg]
  change (S.filter (fun x => x + -d ∈ S)).card = autoCorr S d
  rw [hsub, autoCorr_eq_sub]

lemma card_compl_inter_shift {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) (d : G) :
    (Finset.univ.filter (fun t : G => t ∉ S ∧ t - d ∉ S)).card + 2 * S.card =
      Fintype.card G + autoCorr S d := by
  let S2 : Finset G := S.map ⟨fun x => x + d, add_left_injective d⟩
  have hS2_card : S2.card = S.card := Finset.card_map _
  have hmemS2 : ∀ t : G, t ∈ S2 ↔ t - d ∈ S := by
    intro t; simp only [S2, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa [add_sub_cancel_right] using hx
    · intro ht; exact ⟨t - d, ht, sub_add_cancel t d⟩
  have hinter : (S ∩ S2).card = autoCorr S d := by
    rw [← autoCorr_eq_sub]; congr 1; ext t
    simp [Finset.mem_inter, Finset.mem_filter, hmemS2]
  have hunion : (S ∪ S2).card + (S ∩ S2).card = S.card + S2.card := Finset.card_union_add_card_inter S S2
  have hcompl :
      (Finset.univ.filter (fun t : G => t ∉ S ∧ t - d ∉ S)).card + (S ∪ S2).card = Fintype.card G := by
    have heq : Finset.univ.filter (fun t : G => t ∉ S ∧ t - d ∉ S) = (S ∪ S2)ᶜ := by
      ext t; simp [Finset.mem_filter, Finset.mem_compl, hmemS2]
    rw [heq, Finset.card_compl_add_card]
  omega

lemma sum_chi_mul_shift {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {q : ℕ} (hcard : Fintype.card G = q) (S : Finset G) (d : G) :
    ∑ t : G, (if t ∈ S then (1 : ℤ) else -1) * (if t - d ∈ S then (1 : ℤ) else -1) =
      4 * (autoCorr S d : ℤ) - 4 * (S.card : ℤ) + (q : ℤ) := by
  have hpt : ∀ t : G,
      (if t ∈ S then (1 : ℤ) else -1) * (if t - d ∈ S then (1 : ℤ) else -1) =
        4 * (if t ∈ S ∧ t - d ∈ S then (1 : ℤ) else 0) -
        2 * (if t ∈ S then (1 : ℤ) else 0) -
        2 * (if t - d ∈ S then (1 : ℤ) else 0) + 1 := by
    intro t; by_cases h1 : t ∈ S <;> by_cases h2 : t - d ∈ S <;> simp [h1, h2]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : ∑ t : G, (if t ∈ S ∧ t - d ∈ S then (1 : ℤ) else 0) = (autoCorr S d : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← autoCorr_eq_sub]
    congr 2; ext t; simp
  have h2 : ∑ t : G, (if t ∈ S then (1 : ℤ) else 0) = (S.card : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext t; simp
  have h3 : ∑ t : G, (if t - d ∈ S then (1 : ℤ) else 0) = (S.card : ℤ) := by
    rw [← h2]
    exact Fintype.sum_equiv (Equiv.subRight d) _ _ (fun _ => rfl)
  have h4 : ∑ _ : G, (1 : ℤ) = (q : ℤ) := by
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one]
  rw [h1, h2, h3, h4]; ring

lemma paf_eq_autoCorr {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (hcard : Fintype.card G = m) (S : Finset G) (d : G) :
    paf S d = 4 * (autoCorr S d : ℤ) - 4 * (S.card : ℤ) + (m : ℤ) := by
  unfold paf
  have hpt : ∀ t : G,
      (if t ∈ S then (-1 : ℤ) else 1) * (if t + d ∈ S then (-1 : ℤ) else 1) =
        (if t ∈ S then (1 : ℤ) else -1) * (if t - (-d) ∈ S then (1 : ℤ) else -1) := by
    intro t; rw [sub_neg_eq_add]; by_cases h1 : t ∈ S <;> by_cases h2 : t + d ∈ S <;> simp [h1, h2]
  simp_rw [hpt]
  rw [sum_chi_mul_shift hcard S (-d), autoCorr_neg]

-- ============================================================================
-- Part 4: Pre-Split 256-Bit 2-Limb GMP & Binary-Tree Kernel Reflection Helpers
-- ============================================================================

/-- Test bit `i < 512` of a pre-split 2-limb 256-bit bitmask `(m0, m1)`. Exponents `< 256`! -/
def getBit2 (m0 m1 i : ℕ) : Bool :=
  if Nat.ble 256 i then Nat.beq ((m1 / 2 ^ (i - 256)) % 2) 1
  else Nat.beq ((m0 / 2 ^ i) % 2) 1

/-- Row-major addition on `ZMod p1 × ZMod p2 × ZMod p3 × ZMod p4`. -/
def addProd4 (p1 p2 p3 p4 i d : ℕ) : ℕ :=
  let p34 := p3 * p4
  let p234 := p2 * p34
  let i1 := i / p234; let ir1 := i % p234
  let i2 := ir1 / p34; let ir2 := ir1 % p34
  let i3 := ir2 / p4; let i4 := ir2 % p4
  let d1 := d / p234; let dr1 := d % p234
  let d2 := dr1 / p34; let dr2 := dr1 % p34
  let d3 := dr2 / p4; let d4 := dr2 % p4
  ((((i1 + d1) % p1) * p2 + ((i2 + d2) % p2)) * p3 + ((i3 + d3) % p3)) * p4 + ((i4 + d4) % p4)

/-- Row-major negation on `ZMod p1 × ZMod p2 × ZMod p3 × ZMod p4`. -/
def negProd4 (p1 p2 p3 p4 d : ℕ) : ℕ :=
  let p34 := p3 * p4
  let p234 := p2 * p34
  let d1 := d / p234; let dr1 := d % p234
  let d2 := dr1 / p34; let dr2 := dr1 % p34
  let d3 := dr2 / p4; let d4 := dr2 % p4
  ((((p1 - d1) % p1) * p2 + ((p2 - d2) % p2)) * p3 + ((p3 - d3) % p3)) * p4 + ((p4 - d4) % p4)

/-- Pruned binary-tree count on `[lo, min hi (lo + 2^d))`. -/
def countTree : ℕ → ℕ → ℕ → (ℕ → Bool) → ℕ
  | 0, lo, hi, p => if Nat.ble (lo + 1) hi then (if p lo then 1 else 0) else 0
  | d + 1, lo, hi, p =>
    if Nat.ble hi lo then 0
    else countTree d lo hi p + countTree d (lo + 2 ^ d) hi p

/-- Pruned binary-tree universal check on `[lo, min hi (lo + 2^d))`. -/
def allTree : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, hi, p => if Nat.ble (lo + 1) hi then p lo else true
  | d + 1, lo, hi, p =>
    if Nat.ble hi lo then true
    else allTree d lo hi p && allTree d (lo + 2 ^ d) hi p

lemma allTree_sound (p : ℕ → Bool) :
    ∀ (d lo hi : ℕ), allTree d lo hi p = true →
      ∀ i : ℕ, lo ≤ i → i < hi → i < lo + 2 ^ d → p i = true
  | 0, lo, hi, h, i, hlo, hhi, hpow => by
    have hi_eq : i = lo := by omega
    subst hi_eq
    have hble : Nat.ble (i + 1) hi = true := Nat.ble_eq.mpr hhi
    simpa [allTree, hble] using h
  | d + 1, lo, hi, h, i, hlo, hhi, hpow => by
    have hnot : Nat.ble hi lo = false := by
      cases hb : Nat.ble hi lo with
      | false => rfl
      | true => have := Nat.ble_eq.mp hb; omega
    simp only [allTree, hnot, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    have hp : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    by_cases hlt : i < lo + 2 ^ d
    · exact allTree_sound p d lo hi h.1 i hlo hhi hlt
    · exact allTree_sound p d (lo + 2 ^ d) hi h.2 i (by omega) hhi (by omega)

lemma countTree_eq_card_fin (m : ℕ) (p : ℕ → Bool) :
    ∀ (d lo : ℕ),
      countTree d lo m p =
        (Finset.univ.filter (fun i : Fin m => lo ≤ i.1 ∧ i.1 < lo + 2 ^ d ∧ p i.1 = true)).card
  | 0, lo => by
    unfold countTree
    by_cases hlt : lo < m
    · have hble : Nat.ble (lo + 1) m = true := Nat.ble_eq.mpr hlt
      simp only [hble, ↓reduceIte]
      by_cases hp : p lo = true
      · simp only [hp, ↓reduceIte]
        have heq : Finset.univ.filter (fun i : Fin m => lo ≤ i.1 ∧ i.1 < lo + 2 ^ 0 ∧ p i.1 = true) =
                   {⟨lo, hlt⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          constructor
          · intro h; omega
          · intro h; subst h; exact ⟨le_rfl, by omega, hp⟩
        rw [heq, Finset.card_singleton]
      · have hpf : p lo = false := Bool.eq_false_iff.mpr hp
        simp only [hpf, Bool.false_eq_true, ↓reduceIte]
        have heq : Finset.univ.filter (fun i : Fin m => lo ≤ i.1 ∧ i.1 < lo + 2 ^ 0 ∧ p i.1 = true) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro ⟨h1, h2, h3⟩; have hi : i.1 = lo := by omega
          rw [hi] at h3; exact hp h3
        rw [heq, Finset.card_empty]
    · have hble : Nat.ble (lo + 1) m = false := by
        cases hb : Nat.ble (lo + 1) m with
        | false => rfl
        | true => have := Nat.ble_eq.mp hb; omega
      simp only [hble, Bool.false_eq_true, ↓reduceIte]
      have heq : Finset.univ.filter (fun i : Fin m => lo ≤ i.1 ∧ i.1 < lo + 2 ^ 0 ∧ p i.1 = true) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro ⟨h1, _, _⟩; exact hlt (Nat.lt_of_le_of_lt h1 i.2)
      rw [heq, Finset.card_empty]
  | d + 1, lo => by
    unfold countTree
    by_cases hge : m ≤ lo
    · have hble : Nat.ble m lo = true := Nat.ble_eq.mpr hge
      simp only [hble, ↓reduceIte]
      have heq : Finset.univ.filter (fun i : Fin m => lo ≤ i.1 ∧ i.1 < lo + 2 ^ (d + 1) ∧ p i.1 = true) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro ⟨h1, _, _⟩; have := i.2; omega
      rw [heq, Finset.card_empty]
    · have hble : Nat.ble m lo = false := by
        cases hb : Nat.ble m lo with
        | false => rfl
        | true => have := Nat.ble_eq.mp hb; omega
      simp only [hble, Bool.false_eq_true, ↓reduceIte]
      rw [countTree_eq_card_fin m p d lo, countTree_eq_card_fin m p d (lo + 2 ^ d)]
      have hp : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
      have hdisj : Disjoint
          (Finset.univ.filter (fun i : Fin m => lo ≤ i.1 ∧ i.1 < lo + 2 ^ d ∧ p i.1 = true))
          (Finset.univ.filter (fun i : Fin m => lo + 2 ^ d ≤ i.1 ∧ i.1 < lo + 2 ^ d + 2 ^ d ∧ p i.1 = true)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨by omega, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        by_cases hlt : i.1 < lo + 2 ^ d
        · exact Or.inl ⟨h1, hlt, h3⟩
        · exact Or.inr ⟨by omega, by omega, h3⟩

lemma countTree_full (m d : ℕ) (hm : m ≤ 2 ^ d) (p : ℕ → Bool) :
    countTree d 0 m p = (Finset.univ.filter (fun i : Fin m => p i.1 = true)).card := by
  rw [countTree_eq_card_fin m p d 0]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have := i.2; exact ⟨fun h => h.2.2, fun h => ⟨Nat.zero_le _, by omega, h⟩⟩

lemma mixedRadix_lt {p1 p2 p3 p4 a1 a2 a3 a4 : ℕ}
    (h1 : a1 < p1) (h2 : a2 < p2) (h3 : a3 < p3) (h4 : a4 < p4) :
    ((a1 * p2 + a2) * p3 + a3) * p4 + a4 < p1 * p2 * p3 * p4 := by
  have hb1 : a1 * p2 + a2 < p1 * p2 := by
    have := Nat.mul_le_mul_right p2 h1; rw [Nat.succ_mul] at this; omega
  have hb2 : (a1 * p2 + a2) * p3 + a3 < p1 * p2 * p3 := by
    have := Nat.mul_le_mul_right p3 hb1; rw [Nat.succ_mul] at this; omega
  have hb3 := Nat.mul_le_mul_right p4 hb2; rw [Nat.succ_mul] at hb3; omega

lemma mixedRadix_decode {p1 p2 p3 p4 a1 a2 a3 a4 : ℕ}
    (_h1 : a1 < p1) (h2 : a2 < p2) (h3 : a3 < p3) (h4 : a4 < p4) :
    let idx := ((a1 * p2 + a2) * p3 + a3) * p4 + a4
    let p34 := p3 * p4
    let p234 := p2 * p34
    idx / p234 = a1 ∧ (idx % p234) / p34 = a2 ∧ ((idx % p234) % p34) / p4 = a3 ∧ ((idx % p234) % p34) % p4 = a4 := by
  intro idx p34 p234
  have hp4 : 0 < p4 := Nat.zero_lt_of_lt h4
  have hp34 : 0 < p34 := Nat.mul_pos (Nat.zero_lt_of_lt h3) hp4
  have hp234 : 0 < p234 := Nat.mul_pos (Nat.zero_lt_of_lt h2) hp34
  have hr2_lt : a3 * p4 + a4 < p34 := by
    have := Nat.mul_le_mul_right p4 h3; rw [Nat.succ_mul] at this; omega
  have hr1_lt : a2 * p34 + (a3 * p4 + a4) < p234 := by
    have := Nat.mul_le_mul_right p34 h2; rw [Nat.succ_mul] at this; omega
  have hidx_eq : idx = (a2 * p34 + (a3 * p4 + a4)) + p234 * a1 := by
    dsimp [idx, p234, p34]
    have e1 : ((a1 * p2 + a2) * p3 + a3) * p4 + a4 = a1 * (p2 * (p3 * p4)) + (a2 * (p3 * p4) + (a3 * p4 + a4)) := by
      simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    rw [e1, Nat.add_comm, Nat.mul_comm a1]
  have hdiv1 : idx / p234 = a1 := by
    rw [hidx_eq, Nat.add_mul_div_left _ _ hp234, Nat.div_eq_of_lt hr1_lt, Nat.zero_add]
  have hmod1 : idx % p234 = a2 * p34 + (a3 * p4 + a4) := by
    rw [hidx_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1_lt]
  have hmod1' : idx % p234 = (a3 * p4 + a4) + p34 * a2 := by rw [hmod1, Nat.add_comm, Nat.mul_comm a2]
  have hdiv2 : (idx % p234) / p34 = a2 := by
    rw [hmod1', Nat.add_mul_div_left _ _ hp34, Nat.div_eq_of_lt hr2_lt, Nat.zero_add]
  have hmod2 : (idx % p234) % p34 = a3 * p4 + a4 := by
    rw [hmod1', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr2_lt]
  have hmod2' : (idx % p234) % p34 = a4 + p4 * a3 := by rw [hmod2, Nat.add_comm, Nat.mul_comm a3]
  have hdiv3 : ((idx % p234) % p34) / p4 = a3 := by
    rw [hmod2', Nat.add_mul_div_left _ _ hp4, Nat.div_eq_of_lt h4, Nat.zero_add]
  have hmod3 : ((idx % p234) % p34) % p4 = a4 := by
    rw [hmod2', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h4]
  exact ⟨hdiv1, hdiv2, hdiv3, hmod3⟩

end BookRamseyOffDiag
