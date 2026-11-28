/-
  Pure-Kernel (0 sorryAx, 0 native_decide) Lean 4.33.1 Formalization of
  Theorem 3(2) & Theorem 4a: Universal Back-Circulant Partial-Spread Odd-`k` Theorem
  (`partialSpread_oddK_bookFree`) over ANY finite field `F` of order `q ≡ 3 mod 4`
  and EVERY odd `1 ≤ k ≤ q`, proving `R(B_{(q^2 - k)/2}, B_{(q^2 + k)/2}) ≥ 2 q^2 + 1`.

  Certified concrete instances (verified cleanly in the kernel via `ZMod q`!):
    * `ramsey_k3_59_62_ge_243`   : `q = 11, k = 3, V = 242` (exact `R(B_59, B_62) = 243`)
    * `ramsey_k3_179_182_ge_723` : `q = 19, k = 3, V = 722` (exact `R(B_179, B_182) = 723`, Dirichlet family!)
    * `ramsey_k5_58_63_ge_243`   : `q = 11, k = 5, V = 242` (`R(B_58, B_63) ≥ 243`)
    * `ramsey_k7_57_64_ge_243`   : `q = 11, k = 7, V = 242` (`R(B_57, B_64) ≥ 243`)
-/
import BookRamseyOffDiag.OddCompBlock
import Mathlib.FieldTheory.Finite.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BookRamseyOffDiag

open Finset

-- ============================================================================
-- Part 1: Partial-Spread Conference Graph on `F × F` (Arbitrary Finite Field)
-- ============================================================================

section PartialSpreadGeneral

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Line index of a nonzero point `(x, y) ∈ F × F`:
    `none` = vertical line `x = 0`, `some none` = horizontal line `y = 0`,
    `some (some s)` = line `y = s * x` (`s ≠ 0`). -/
private def lineOf (p : F × F) : Option (Option F) :=
  if p.1 = 0 then none else if p.2 = 0 then some none else some (some (p.2 * p.1⁻¹))

/-- Line incidence predicate (includes the origin `(0, 0)` on every line). -/
private def onLine (l : Option (Option F)) (p : F × F) : Prop :=
  match l with
  | none          => p.1 = 0
  | some none     => p.2 = 0
  | some (some s) => p.2 = s * p.1

private instance instDecOnLine (l : Option (Option F)) (p : F × F) : Decidable (onLine l p) := by
  cases l with
  | none => dsimp [onLine]; infer_instance
  | some o =>
    cases o with
    | none => dsimp [onLine]; infer_instance
    | some s => dsimp [onLine]; infer_instance

omit [Fintype F] in
private lemma onLine_iff_lineOf {p : F × F} (hp : p ≠ 0) (l : Option (Option F))
    (hl : ∀ s, l = some (some s) → s ≠ 0) :
    onLine l p ↔ lineOf p = l := by
  cases l with
  | none =>
    simp only [onLine, lineOf]
    by_cases h1 : p.1 = 0
    · simp [h1]
    · by_cases h2 : p.2 = 0 <;> simp [h1, h2]
  | some o =>
    cases o with
    | none =>
      simp only [onLine, lineOf]
      by_cases h1 : p.1 = 0
      · simp only [h1, ↓reduceIte, reduceCtorEq, iff_false]
        intro h2; exact hp (Prod.ext h1 h2)
      · by_cases h2 : p.2 = 0 <;> simp [h1, h2]
    | some s =>
      have hs : s ≠ 0 := hl s rfl
      simp only [onLine, lineOf]
      by_cases h1 : p.1 = 0
      · simp only [h1, mul_zero, ↓reduceIte, reduceCtorEq, iff_false]
        intro h2; exact hp (Prod.ext h1 h2)
      · by_cases h2 : p.2 = 0
        · simp only [h1, h2, ↓reduceIte, Option.some.injEq, reduceCtorEq, iff_false]
          intro h; exact hs ((mul_eq_zero.mp h.symm).resolve_right h1)
        · simp only [h1, h2, ↓reduceIte, Option.some.injEq]
          constructor
          · intro h; rw [h, mul_assoc, mul_inv_cancel₀ h1, mul_one]
          · intro h; rw [← h, mul_assoc, inv_mul_cancel₀ h1, mul_one]

omit [Fintype F] [DecidableEq F] in
private lemma onLine_neg (l : Option (Option F)) (p : F × F) :
    onLine l (-p) ↔ onLine l p := by
  cases l with
  | none => simp [onLine]
  | some o =>
    cases o with
    | none => simp [onLine]
    | some s =>
      change -p.2 = s * (-p.1) ↔ p.2 = s * p.1
      constructor <;> intro h
      · have h' : -p.2 = -(s * p.1) := by rw [h]; ring
        exact neg_inj.mp h'
      · rw [h]; ring

omit [Fintype F] [DecidableEq F] in
private lemma onLine_add {l : Option (Option F)} {u v : F × F}
    (hu : onLine l u) (hv : onLine l v) : onLine l (u + v) := by
  cases l with
  | none => change u.1 + v.1 = 0; rw [hu, hv, add_zero]
  | some o =>
    cases o with
    | none => change u.2 + v.2 = 0; rw [hu, hv, add_zero]
    | some s =>
      change u.2 + v.2 = s * (u.1 + v.1)
      rw [hu, hv]; ring

omit [Fintype F] [DecidableEq F] in
private lemma onLine_sub {l : Option (Option F)} {u v : F × F}
    (hu : onLine l u) (hv : onLine l v) : onLine l (u - v) := by
  rw [sub_eq_add_neg]; exact onLine_add hu ((onLine_neg l v).mpr hv)

/-- Set of `(q + 1)/2` line indices in the partial spread. -/
private def spreadLines (slopes : Finset F) : Finset (Option (Option F)) :=
  insert none (insert (some none) (slopes.image (fun s => some (some s))))

omit [Fintype F] in
private lemma card_spreadLines (slopes : Finset F) :
    (spreadLines slopes).card = slopes.card + 2 := by
  unfold spreadLines
  have h1 : none ∉ insert (some none) (slopes.image (fun s => some (some s))) := by simp
  have h2 : some none ∉ slopes.image (fun s => some (some s)) := by simp
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj (Option.some.inj h))]

omit [Fintype F] in
private lemma mem_spreadLines_ne_zero {slopes : Finset F} (hS0 : (0 : F) ∉ slopes)
    {l : Option (Option F)} (hl : l ∈ spreadLines slopes) :
    ∀ s, l = some (some s) → s ≠ 0 := by
  intro s hs
  subst hs
  simp only [spreadLines, Finset.mem_insert, Finset.mem_image, Option.some.injEq,
             reduceCtorEq, false_or] at hl
  rcases hl with ⟨t, ht, rfl⟩
  intro h0; subst h0; exact hS0 ht

/-- Generating set `A ⊂ (F × F) \ {0}` of the partial-spread conference graph. -/
private def spreadSet (slopes : Finset F) : Finset (F × F) :=
  Finset.univ.filter (fun p : F × F => p ≠ 0 ∧ lineOf p ∈ spreadLines slopes)

private lemma zero_notMem_spreadSet (slopes : Finset F) : (0 : F × F) ∉ spreadSet slopes := by
  simp [spreadSet]

private lemma spreadSet_reflX {slopes : Finset F} (hSsym : ∀ s, s ∈ slopes ↔ -s ∈ slopes)
    (x y : F) : (-x, y) ∈ spreadSet slopes ↔ (x, y) ∈ spreadSet slopes := by
  have hmem : ∀ a b : F, (a, b) ∈ spreadSet slopes ↔
      (a, b) ≠ 0 ∧ (a = 0 ∨ b = 0 ∨ b * a⁻¹ ∈ slopes) := by
    intro a b
    simp only [spreadSet, spreadLines, Finset.mem_filter, Finset.mem_univ, true_and,
               Finset.mem_insert, Finset.mem_image, lineOf]
    constructor
    · rintro ⟨hne, hl⟩
      refine ⟨hne, ?_⟩
      by_cases ha : a = 0
      · exact Or.inl ha
      · by_cases hb : b = 0
        · exact Or.inr (Or.inl hb)
        · simp only [ha, hb, ↓reduceIte, reduceCtorEq, Option.some.injEq, false_or] at hl
          rcases hl with ⟨s, hs, rfl⟩
          exact Or.inr (Or.inr hs)
    · rintro ⟨hne, h⟩
      refine ⟨hne, ?_⟩
      by_cases ha : a = 0
      · simp [ha]
      · by_cases hb : b = 0
        · simp [ha, hb]
        · simp only [ha, hb, ↓reduceIte, reduceCtorEq, Option.some.injEq, false_or]
          rcases h with h1 | h2 | h3
          · exact absurd h1 ha
          · exact absurd h2 hb
          · exact ⟨b * a⁻¹, h3, rfl⟩
  rw [hmem, hmem]
  have hne_iff : (-x, y) ≠ (0 : F × F) ↔ (x, y) ≠ (0 : F × F) := by
    simp [Prod.ext_iff]
  have hinv : y * (-x)⁻¹ = -(y * x⁻¹) := by rw [inv_neg, mul_neg]
  rw [hne_iff, neg_eq_zero, hinv, ← hSsym]

private lemma spreadSet_symm {slopes : Finset F} (p : F × F) :
    p ∈ spreadSet slopes ↔ -p ∈ spreadSet slopes := by
  rcases p with ⟨x, y⟩
  have hline : lineOf (-x, -y) = lineOf (x, y) := by
    unfold lineOf
    simp only [neg_eq_zero]
    by_cases hx : x = 0
    · simp [hx]
    · by_cases hy : y = 0
      · simp [hx, hy]
      · simp only [hx, hy, ↓reduceIte, Option.some.injEq]
        rw [inv_neg, mul_neg, neg_mul, neg_neg]
  simp only [spreadSet, Finset.mem_filter, Finset.mem_univ, true_and]
  change (x, y) ≠ 0 ∧ lineOf (x, y) ∈ spreadLines slopes ↔
         (-x, -y) ≠ 0 ∧ lineOf (-x, -y) ∈ spreadLines slopes
  rw [hline]
  have hne : (-x, -y) ≠ (0 : F × F) ↔ (x, y) ≠ (0 : F × F) := by simp [Prod.ext_iff]
  rw [hne]

private lemma card_line_nonzero {q : ℕ} (hq : Fintype.card F = q)
    (l : Option (Option F)) (hl : ∀ s, l = some (some s) → s ≠ 0) :
    (Finset.univ.filter (fun p : F × F => p ≠ 0 ∧ lineOf p = l)).card = q - 1 := by
  have hnz : (Finset.univ.filter (fun t : F => t ≠ 0)).card = q - 1 := by
    have hins : Finset.univ = insert (0 : F) (Finset.univ.filter (fun t : F => t ≠ 0)) := by
      ext t; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      exact eq_or_ne t 0
    have hc := congrArg Finset.card hins
    rw [Finset.card_univ, hq, Finset.card_insert_of_notMem (by simp)] at hc
    omega
  rw [← hnz]
  cases l with
  | none =>
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have h1 : p.1 = 0 := (onLine_iff_lineOf hp.1 none hl).mpr hp.2
      intro h2; exact hp.1 (Prod.ext h1 h2)
    · intro p1 hp1 p2 hp2 h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      have h1 := (onLine_iff_lineOf hp1.1 none hl).mpr hp1.2
      have h2 := (onLine_iff_lineOf hp2.1 none hl).mpr hp2.2
      exact Prod.ext (h1.trans h2.symm) h
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      refine ⟨(0, t), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hne : (0, t) ≠ (0 : F × F) := fun h => ht (congrArg Prod.snd h)
      exact ⟨hne, (onLine_iff_lineOf hne none hl).mp rfl⟩
  | some o =>
    cases o with
    | none =>
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have h2 : p.2 = 0 := (onLine_iff_lineOf hp.1 (some none) hl).mpr hp.2
        intro h1; exact hp.1 (Prod.ext h1 h2)
      · intro p1 hp1 p2 hp2 h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        have h1 := (onLine_iff_lineOf hp1.1 (some none) hl).mpr hp1.2
        have h2 := (onLine_iff_lineOf hp2.1 (some none) hl).mpr hp2.2
        exact Prod.ext h (h1.trans h2.symm)
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        refine ⟨(t, 0), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hne : (t, 0) ≠ (0 : F × F) := fun h => ht (congrArg Prod.fst h)
        exact ⟨hne, (onLine_iff_lineOf hne (some none) hl).mp rfl⟩
    | some s =>
      have hs : s ≠ 0 := hl s rfl
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have h2 : p.2 = s * p.1 := (onLine_iff_lineOf hp.1 (some (some s)) hl).mpr hp.2
        intro h1; exact hp.1 (Prod.ext h1 (by rw [h2, h1, mul_zero]; rfl))
      · intro p1 hp1 p2 hp2 h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        have h1 : p1.2 = s * p1.1 := (onLine_iff_lineOf hp1.1 (some (some s)) hl).mpr hp1.2
        have h2 : p2.2 = s * p2.1 := (onLine_iff_lineOf hp2.1 (some (some s)) hl).mpr hp2.2
        exact Prod.ext h (by rw [h1, h2, h])
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        refine ⟨(t, s * t), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hne : (t, s * t) ≠ (0 : F × F) := fun h => ht (congrArg Prod.fst h)
        exact ⟨hne, (onLine_iff_lineOf hne (some (some s)) hl).mp rfl⟩

private lemma card_spreadSet {q : ℕ} (hq : Fintype.card F = q)
    {slopes : Finset F} (hS0 : (0 : F) ∉ slopes) (hScard : 2 * slopes.card + 3 = q) :
    2 * (spreadSet slopes).card + 1 = q * q := by
  have hpart :
      (spreadSet slopes).card =
        ∑ l ∈ spreadLines slopes, (Finset.univ.filter (fun p : F × F => p ≠ 0 ∧ lineOf p = l)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext p
      simp only [spreadSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro ⟨hne, hl⟩; exact ⟨lineOf p, hl, hne, rfl⟩
      · rintro ⟨l, hl, hne, rfl⟩; exact ⟨hne, hl⟩
    · intro l1 _ l2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.2.symm.trans h2.2.2)
  have hsum :
      ∑ l ∈ spreadLines slopes, (Finset.univ.filter (fun p : F × F => p ≠ 0 ∧ lineOf p = l)).card =
        (spreadLines slopes).card * (q - 1) := by
    rw [Finset.sum_congr rfl (fun l hl => card_line_nonzero hq l (mem_spreadLines_ne_zero hS0 hl)),
        Finset.sum_const, smul_eq_mul]
  rw [hpart, hsum, card_spreadLines]
  have hq1 : 1 ≤ q := by omega
  zify [hq1]
  have hS : 2 * (slopes.card : ℤ) + 3 = (q : ℤ) := by exact_mod_cast hScard
  nlinarith

omit [Fintype F] [DecidableEq F] in
/-- Unique intersection witness `u` with `onLine l1 u ∧ onLine l2 (u + d)` for `l1 ≠ l2`. -/
private lemma existsUnique_onLine_pair {l1 l2 : Option (Option F)}
    (hl1 : ∀ s, l1 = some (some s) → s ≠ 0)
    (hl2 : ∀ s, l2 = some (some s) → s ≠ 0)
    (hne : l1 ≠ l2) (d : F × F) :
    ∃! u : F × F, onLine l1 u ∧ onLine l2 (u + d) := by
  cases l1 with
  | none =>
    cases l2 with
    | none => exact absurd rfl hne
    | some o2 =>
      cases o2 with
      | none =>
        refine ⟨(0, -d.2), ⟨rfl, by simp [onLine]⟩, ?_⟩
        rintro ⟨x, y⟩ ⟨h1, h2⟩
        change x = 0 at h1; change y + d.2 = 0 at h2
        exact Prod.ext h1 (eq_neg_of_add_eq_zero_left h2)
      | some s2 =>
        refine ⟨(0, s2 * d.1 - d.2), ⟨rfl, by simp [onLine]⟩, ?_⟩
        rintro ⟨x, y⟩ ⟨h1, h2⟩
        change x = 0 at h1; change y + d.2 = s2 * (x + d.1) at h2
        rw [h1, zero_add] at h2
        exact Prod.ext h1 (eq_sub_of_add_eq h2)
  | some o1 =>
    cases o1 with
    | none =>
      cases l2 with
      | none =>
        refine ⟨(-d.1, 0), ⟨rfl, by simp [onLine]⟩, ?_⟩
        rintro ⟨x, y⟩ ⟨h1, h2⟩
        change y = 0 at h1; change x + d.1 = 0 at h2
        exact Prod.ext (eq_neg_of_add_eq_zero_left h2) h1
      | some o2 =>
        cases o2 with
        | none => exact absurd rfl hne
        | some s2 =>
          have hs2 : s2 ≠ 0 := hl2 s2 rfl
          refine ⟨(s2⁻¹ * d.2 - d.1, 0), ⟨rfl, ?_⟩, ?_⟩
          · change 0 + d.2 = s2 * (s2⁻¹ * d.2 - d.1 + d.1)
            rw [zero_add, sub_add_cancel, ← mul_assoc, mul_inv_cancel₀ hs2, one_mul]
          · rintro ⟨x, y⟩ ⟨h1, h2⟩
            change y = 0 at h1; change y + d.2 = s2 * (x + d.1) at h2
            rw [h1, zero_add] at h2
            have hx : x + d.1 = s2⁻¹ * d.2 := by
              rw [h2, ← mul_assoc, inv_mul_cancel₀ hs2, one_mul]
            exact Prod.ext (eq_sub_of_add_eq hx) h1
    | some s1 =>
      have hs1 : s1 ≠ 0 := hl1 s1 rfl
      cases l2 with
      | none =>
        refine ⟨(-d.1, s1 * (-d.1)), ⟨rfl, by simp [onLine]⟩, ?_⟩
        rintro ⟨x, y⟩ ⟨h1, h2⟩
        change y = s1 * x at h1; change x + d.1 = 0 at h2
        have hx : x = -d.1 := eq_neg_of_add_eq_zero_left h2
        exact Prod.ext hx (by rw [h1, hx])
      | some o2 =>
        cases o2 with
        | none =>
          refine ⟨(-(s1⁻¹ * d.2), -d.2), ⟨?_, by simp [onLine]⟩, ?_⟩
          · change -d.2 = s1 * (-(s1⁻¹ * d.2))
            rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hs1, one_mul]
          · rintro ⟨x, y⟩ ⟨h1, h2⟩
            change y = s1 * x at h1; change y + d.2 = 0 at h2
            have hy : y = -d.2 := eq_neg_of_add_eq_zero_left h2
            have hx : x = -(s1⁻¹ * d.2) := by
              have hmul : s1⁻¹ * y = x := by rw [h1, ← mul_assoc, inv_mul_cancel₀ hs1, one_mul]
              rw [← hmul, hy, mul_neg]
            exact Prod.ext hx hy
        | some s2 =>
          have hs12 : s1 - s2 ≠ 0 := sub_ne_zero.mpr (fun h => hne (by rw [h]))
          let t := (s2 * d.1 - d.2) * (s1 - s2)⁻¹
          refine ⟨(t, s1 * t), ⟨rfl, ?_⟩, ?_⟩
          · change s1 * t + d.2 = s2 * (t + d.1)
            have ht : (s1 - s2) * t = s2 * d.1 - d.2 := by
              dsimp [t]; rw [mul_comm _ (s1 - s2)⁻¹, ← mul_assoc, mul_inv_cancel₀ hs12, one_mul]
            have h1 : s1 * t - s2 * t = s2 * d.1 - d.2 := by
              calc s1 * t - s2 * t = (s1 - s2) * t := by ring
                _ = s2 * d.1 - d.2 := ht
            have h2 := eq_add_of_sub_eq h1
            calc s1 * t + d.2 = (s2 * d.1 - d.2 + s2 * t) + d.2 := by rw [h2]
              _ = s2 * (t + d.1) := by ring
          · rintro ⟨x, y⟩ ⟨h1, h2⟩
            change y = s1 * x at h1; change y + d.2 = s2 * (x + d.1) at h2
            have hsub : (s1 - s2) * x = s2 * d.1 - d.2 := by
              have h3 : s1 * x + d.2 = s2 * (x + d.1) := by rw [← h1]; exact h2
              calc (s1 - s2) * x = (s1 * x + d.2) - s2 * x - d.2 := by ring
                _ = s2 * (x + d.1) - s2 * x - d.2 := by rw [h3]
                _ = s2 * d.1 - d.2 := by ring
            have hx : x = t := by
              dsimp [t]
              calc x = (s1 - s2)⁻¹ * ((s1 - s2) * x) := by rw [← mul_assoc, inv_mul_cancel₀ hs12, one_mul]
                _ = (s1 - s2)⁻¹ * (s2 * d.1 - d.2) := by rw [hsub]
                _ = (s2 * d.1 - d.2) * (s1 - s2)⁻¹ := mul_comm _ _
            exact Prod.ext hx (by rw [h1, hx])

private lemma autoCorr_spreadSet {q : ℕ} (hq : Fintype.card F = q)
    {slopes : Finset F} (hS0 : (0 : F) ∉ slopes) (hScard : 2 * slopes.card + 3 = q)
    {d : F × F} (hd : d ≠ 0) :
    4 * (autoCorr (spreadSet slopes) d : ℤ) =
      if d ∈ spreadSet slopes then (q : ℤ) * (q : ℤ) - 5 else (q : ℤ) * (q : ℤ) - 1 := by
  let L := spreadLines slopes
  have hpart :
      autoCorr (spreadSet slopes) d =
        ∑ p ∈ L ×ˢ L,
          (Finset.univ.filter (fun u : F × F =>
            u ≠ 0 ∧ u + d ≠ 0 ∧ lineOf u = p.1 ∧ lineOf (u + d) = p.2)).card := by
    unfold autoCorr
    rw [← Finset.card_biUnion]
    · congr 1; ext u
      simp only [spreadSet, Finset.mem_filter, Finset.mem_univ, true_and,
                 Finset.mem_biUnion, Finset.mem_product]
      constructor
      · intro ⟨⟨hu0, hl1⟩, ⟨hud0, hl2⟩⟩
        exact ⟨(lineOf u, lineOf (u + d)), ⟨hl1, hl2⟩, hu0, hud0, rfl, rfl⟩
      · rintro ⟨⟨l1, l2⟩, ⟨hl1, hl2⟩, hu0, hud0, rfl, rfl⟩
        exact ⟨⟨hu0, hl1⟩, ⟨hud0, hl2⟩⟩
    · intro p1 _ p2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (Prod.ext (h1.2.2.2.1.symm.trans h2.2.2.2.1) (h1.2.2.2.2.symm.trans h2.2.2.2.2))
  have hdiag : ∀ l ∈ L,
      (Finset.univ.filter (fun u : F × F =>
        u ≠ 0 ∧ u + d ≠ 0 ∧ lineOf u = l ∧ lineOf (u + d) = l)).card =
      if lineOf d = l then q - 2 else 0 := by
    intro l hl
    have hl0 := mem_spreadLines_ne_zero hS0 hl
    by_cases hdl : lineOf d = l
    · rw [if_pos hdl]
      have hsub :
          Finset.univ.filter (fun u : F × F => u ≠ 0 ∧ lineOf u = l) =
          insert (-d) (Finset.univ.filter (fun u : F × F =>
            u ≠ 0 ∧ u + d ≠ 0 ∧ lineOf u = l ∧ lineOf (u + d) = l)) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro ⟨hu0, hul⟩
          by_cases hud : u + d = 0
          · exact Or.inl (eq_neg_of_add_eq_zero_left hud)
          · refine Or.inr ⟨hu0, hud, hul, ?_⟩
            rw [← onLine_iff_lineOf hud l hl0]
            exact onLine_add ((onLine_iff_lineOf hu0 l hl0).mpr hul) ((onLine_iff_lineOf hd l hl0).mpr hdl)
        · rintro (rfl | ⟨hu0, _, hul, _⟩)
          · refine ⟨neg_ne_zero.mpr hd, ?_⟩
            rw [← onLine_iff_lineOf (neg_ne_zero.mpr hd) l hl0, onLine_neg]
            exact (onLine_iff_lineOf hd l hl0).mpr hdl
          · exact ⟨hu0, hul⟩
      have hc := congrArg Finset.card hsub
      rw [card_line_nonzero hq l hl0, Finset.card_insert_of_notMem (by simp)] at hc
      omega
    · rw [if_neg hdl]
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun u _ ⟨hu0, hud0, hul, hudl⟩ => ?_))
      have h1 := (onLine_iff_lineOf hu0 l hl0).mpr hul
      have h2 := (onLine_iff_lineOf hud0 l hl0).mpr hudl
      have h3 : onLine l d := by
        have : u + d - u = d := by abel
        rw [← this]; exact onLine_sub h2 h1
      exact hdl ((onLine_iff_lineOf hd l hl0).mp h3)
  have hoff : ∀ l1 ∈ L, ∀ l2 ∈ L, l1 ≠ l2 →
      (Finset.univ.filter (fun u : F × F =>
        u ≠ 0 ∧ u + d ≠ 0 ∧ lineOf u = l1 ∧ lineOf (u + d) = l2)).card =
      if lineOf d ≠ l1 ∧ lineOf d ≠ l2 then 1 else 0 := by
    intro l1 hl1 l2 hl2 hne
    have h10 := mem_spreadLines_ne_zero hS0 hl1
    have h20 := mem_spreadLines_ne_zero hS0 hl2
    rcases existsUnique_onLine_pair h10 h20 hne d with ⟨u₀, ⟨hu1, hu2⟩, huniq⟩
    by_cases hcond : lineOf d ≠ l1 ∧ lineOf d ≠ l2
    · rw [if_pos hcond]
      have hu0_ne : u₀ ≠ 0 := by
        intro h0; subst h0; rw [zero_add] at hu2
        exact hcond.2 ((onLine_iff_lineOf hd l2 h20).mp hu2)
      have hud_ne : u₀ + d ≠ 0 := by
        intro h0
        have heq : u₀ = -d := eq_neg_of_add_eq_zero_left h0
        rw [heq, onLine_neg] at hu1
        exact hcond.1 ((onLine_iff_lineOf hd l1 h10).mp hu1)
      have hsing :
          Finset.univ.filter (fun u : F × F =>
            u ≠ 0 ∧ u + d ≠ 0 ∧ lineOf u = l1 ∧ lineOf (u + d) = l2) = {u₀} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro ⟨hu0, hud0, hl1', hl2'⟩
          exact huniq u ⟨(onLine_iff_lineOf hu0 l1 h10).mpr hl1', (onLine_iff_lineOf hud0 l2 h20).mpr hl2'⟩
        · rintro rfl
          exact ⟨hu0_ne, hud_ne, (onLine_iff_lineOf hu0_ne l1 h10).mp hu1, (onLine_iff_lineOf hud_ne l2 h20).mp hu2⟩
      rw [hsing, Finset.card_singleton]
    · rw [if_neg hcond]
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun u _ ⟨hu0, hud0, hl1', hl2'⟩ => ?_))
      have hu1' := (onLine_iff_lineOf hu0 l1 h10).mpr hl1'
      have hu2' := (onLine_iff_lineOf hud0 l2 h20).mpr hl2'
      by_cases h1 : lineOf d = l1
      · have hd1 := (onLine_iff_lineOf hd l1 h10).mpr h1
        have hneg1 : onLine l1 (-d) := (onLine_neg l1 d).mpr hd1
        have hneg2 : onLine l2 (-d + d) := by
          rw [neg_add_cancel]; cases l2 with | none => rfl | some o => cases o <;> simp [onLine]
        have hu_eq : u = -d := (huniq u ⟨hu1', hu2'⟩).trans (huniq (-d) ⟨hneg1, hneg2⟩).symm
        exact hud0 (by rw [hu_eq, neg_add_cancel])
      · have h2 : lineOf d = l2 := by
          by_contra h2'; exact hcond ⟨h1, h2'⟩
        have hd2 := (onLine_iff_lineOf hd l2 h20).mpr h2
        have h01 : onLine l1 0 := by cases l1 with | none => rfl | some o => cases o <;> simp [onLine]
        have h02 : onLine l2 (0 + d) := by rw [zero_add]; exact hd2
        have hu_eq : u = 0 := (huniq u ⟨hu1', hu2'⟩).trans (huniq 0 ⟨h01, h02⟩).symm
        exact hu0 hu_eq
  rw [hpart, Finset.sum_product]
  have hsum_all :
      ∑ l1 ∈ L, ∑ l2 ∈ L,
        (Finset.univ.filter (fun u : F × F =>
          u ≠ 0 ∧ u + d ≠ 0 ∧ lineOf u = l1 ∧ lineOf (u + d) = l2)).card =
      ∑ l1 ∈ L, ((if lineOf d = l1 then q - 2 else 0) +
        ∑ l2 ∈ L, if l1 ≠ l2 ∧ lineOf d ≠ l1 ∧ lineOf d ≠ l2 then 1 else 0) := by
    refine Finset.sum_congr rfl (fun l1 hl1 => ?_)
    have hsplit : ∀ l2 ∈ L,
        (Finset.univ.filter (fun u : F × F =>
          u ≠ 0 ∧ u + d ≠ 0 ∧ lineOf u = l1 ∧ lineOf (u + d) = l2)).card =
        (if l2 = l1 then (if lineOf d = l1 then q - 2 else 0) else 0) +
        (if l1 ≠ l2 ∧ lineOf d ≠ l1 ∧ lineOf d ≠ l2 then 1 else 0) := by
      intro l2 hl2
      by_cases heq : l2 = l1
      · subst heq; simp [hdiag l2 hl2]
      · simp [heq, Ne.symm heq, hoff l1 hl1 l2 hl2 (Ne.symm heq)]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hl1]
  rw [hsum_all, Finset.sum_add_distrib]
  have hLcard : L.card = slopes.card + 2 := card_spreadLines slopes
  have h1 : (∑ l1 ∈ L, if lineOf d = l1 then q - 2 else 0) =
      if lineOf d ∈ L then q - 2 else 0 := by
    simp [Finset.sum_ite_eq]
  have h2 : (∑ l1 ∈ L, ∑ l2 ∈ L, if l1 ≠ l2 ∧ lineOf d ≠ l1 ∧ lineOf d ≠ l2 then 1 else 0) =
      if lineOf d ∈ L then (L.card - 1) * (L.card - 2) else L.card * (L.card - 1) := by
    by_cases hdL : lineOf d ∈ L
    · rw [if_pos hdL]
      have hinner : ∀ l1 ∈ L,
          (∑ l2 ∈ L, if l1 ≠ l2 ∧ lineOf d ≠ l1 ∧ lineOf d ≠ l2 then 1 else 0) =
          if l1 = lineOf d then 0 else L.card - 2 := by
        intro l1 hl1
        by_cases h1d : l1 = lineOf d
        · subst h1d; simp
        · rw [if_neg h1d]
          have hfilt : (L.filter (fun l2 => l1 ≠ l2 ∧ lineOf d ≠ l1 ∧ lineOf d ≠ l2)) =
              (L.erase l1).erase (lineOf d) := by
            ext l2; simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · intro ⟨hL2, h12, _, hd2⟩; exact ⟨Ne.symm hd2, Ne.symm h12, hL2⟩
            · intro ⟨h2d, h21, hL2⟩; exact ⟨hL2, Ne.symm h21, Ne.symm h1d, Ne.symm h2d⟩
          rw [← Finset.sum_filter, hfilt, Finset.sum_const, smul_eq_mul, mul_one,
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm h1d, hdL⟩),
              Finset.card_erase_of_mem hl1]
          omega
      rw [Finset.sum_congr rfl hinner]
      have hfilt2 : (L.filter (fun l1 => l1 ≠ lineOf d)) = L.erase (lineOf d) := by
        ext l1; simp [Finset.mem_filter, Finset.mem_erase, and_comm]
      have hsum2 : (∑ l1 ∈ L, if l1 = lineOf d then 0 else L.card - 2) =
          ∑ l1 ∈ L.filter (fun l1 => l1 ≠ lineOf d), (L.card - 2) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun l1 _ => ?_)
        by_cases h : l1 = lineOf d <;> simp [h]
      rw [hsum2, hfilt2, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hdL]
    · rw [if_neg hdL]
      have hinner : ∀ l1 ∈ L,
          (∑ l2 ∈ L, if l1 ≠ l2 ∧ lineOf d ≠ l1 ∧ lineOf d ≠ l2 then 1 else 0) = L.card - 1 := by
        intro l1 hl1
        have h1d : lineOf d ≠ l1 := fun h => hdL (h ▸ hl1)
        have hfilt : (L.filter (fun l2 => l1 ≠ l2 ∧ lineOf d ≠ l1 ∧ lineOf d ≠ l2)) = L.erase l1 := by
          ext l2; simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · intro ⟨hL2, h12, _, _⟩; exact ⟨Ne.symm h12, hL2⟩
          · intro ⟨h21, hL2⟩; exact ⟨hL2, Ne.symm h21, h1d, fun h => hdL (h ▸ hL2)⟩
        rw [← Finset.sum_filter, hfilt, Finset.sum_const, smul_eq_mul, mul_one,
            Finset.card_erase_of_mem hl1]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  rw [h1, h2]
  have hd_mem : d ∈ spreadSet slopes ↔ lineOf d ∈ L := by
    simp [spreadSet, L, hd]
  simp only [hd_mem]
  have hS : 2 * (slopes.card : ℤ) + 3 = (q : ℤ) := by exact_mod_cast hScard
  have hq2 : 2 ≤ q := by omega
  have hL2 : 2 ≤ L.card := by omega
  by_cases hdL : lineOf d ∈ L
  · simp only [hdL, ↓reduceIte]
    zify [hq2, hL2, show 1 ≤ L.card by omega]
    have hLZ : (L.card : ℤ) = (slopes.card : ℤ) + 2 := by exact_mod_cast hLcard
    nlinarith
  · simp only [hdL, ↓reduceIte, zero_add]
    zify [show 1 ≤ L.card by omega]
    have hLZ : (L.card : ℤ) = (slopes.card : ℤ) + 2 := by exact_mod_cast hLcard
    nlinarith

-- ============================================================================
-- Part 2: Universal Odd-k Partial-Spread Theorem (`partialSpread_oddK_bookFree`)
-- ============================================================================

/-- **Theorem 4a / Theorem 3(2) (`partialSpread_oddK_bookFree`):**
    For ANY finite field `F` of order `q`, ANY symmetric slope subset `slopes ⊂ F \ {0}`
    of size `(q - 3)/2`, ANY skew-Paley character `chi : F → ℤ`, and ANY symmetric subset
    `D ⊂ F` of size `(q - k)/2`, the explicit back-circulant partial-spread Seidel matrix
    `S = [[U, W], [W^T, -U]]` on `2 q^2` vertices satisfies
    `NoRedBook Γ r ∧ NoBlueBook Γ s` where `r + s = q^2` and `s - r = k`, proving
    `R(B_{(q^2 - k)/2}, B_{(q^2 + k)/2}) ≥ 2 q^2 + 1 = 4n - 2k + 1`. -/
theorem partialSpread_oddK_bookFree {q r s k : ℕ}
    (hq : Fintype.card F = q)
    (hrs : r + s = q * q) (hks : (s : ℤ) - (r : ℤ) = (k : ℤ))
    (slopes : Finset F)
    (hS0 : (0 : F) ∉ slopes)
    (hSsym : ∀ s, s ∈ slopes ↔ -s ∈ slopes)
    (hScard : 2 * slopes.card + 3 = q)
    (chi : F → ℤ)
    (hchi0 : chi 0 = 0)
    (hchipm1 : ∀ x : F, x ≠ 0 → chi x = -1 ∨ chi x = 1)
    (hchiskew : ∀ x : F, chi (-x) = -chi x)
    (hchisum : ∑ x : F, chi x = 0)
    (hchiortho : ∀ d : F, d ≠ 0 → ∑ x : F, chi x * chi (x - d) = -1)
    (D : Finset F)
    (hDsym : ∀ x : F, x ∈ D ↔ -x ∈ D)
    (hDcard : 2 * D.card + k = q) :
    ∃ (Γ : SimpleGraph (Fin (2 * (q * q)))) (_ : DecidableRel Γ.Adj),
      NoRedBook Γ r ∧ NoBlueBook Γ s := by
  let A := spreadSet slopes
  have hA0 : (0 : F × F) ∉ A := zero_notMem_spreadSet slopes
  have hAsym : ∀ p : F × F, p ∈ A ↔ -p ∈ A := spreadSet_symm
  have hAcard : 2 * A.card + 1 = q * q := card_spreadSet hq hS0 hScard
  have hF2card : Fintype.card (F × F) = q * q := by rw [Fintype.card_prod, hq]
  let uFn (d : F × F) : ℤ := if d = 0 then 0 else if d ∈ A then -1 else 1
  let U : (F × F) → (F × F) → ℤ := fun p1 p2 => uFn (p2 - p1)
  let aFn (d : F) : ℤ := if d ∈ D then -1 else 1
  let bFn (s : F) : ℤ := if s = 0 then 1 else -chi s
  let W : (F × F) → (F × F) → ℤ := fun p1 p2 =>
    if p1.2 = p2.2 then aFn (p2.1 - p1.1) else bFn (p1.1 + p2.1) * chi (p2.2 - p1.2)
  have huFn_neg : ∀ d : F × F, uFn (-d) = uFn d := by
    intro d; unfold uFn
    by_cases hd : d = 0
    · subst hd; simp
    · simp only [hd, neg_ne_zero.mpr hd, ↓reduceIte]
      by_cases h : d ∈ A
      · simp [h, (hAsym d).mp h]
      · have h' : -d ∉ A := fun hm => h ((hAsym d).mpr hm)
        simp [h, h']
  have huFn_reflX : ∀ x y : F, uFn (-x, y) = uFn (x, y) := by
    intro x y; unfold uFn
    have h0 : (-x, y) = (0 : F × F) ↔ (x, y) = (0 : F × F) := by simp [Prod.ext_iff]
    by_cases h : (x, y) = (0 : F × F)
    · simp [h, h0.mpr h]
    · have h' : (-x, y) ≠ (0 : F × F) := fun hm => h (h0.mp hm)
      simp only [h, h', ↓reduceIte]
      by_cases hm : (x, y) ∈ A
      · have hm2 : (-x, y) ∈ A := (spreadSet_reflX hSsym x y).mpr hm
        simp [hm, hm2]
      · have hm' : (-x, y) ∉ A := fun h1 => hm ((spreadSet_reflX hSsym x y).mp h1)
        simp [hm, hm']
  have haFn_neg : ∀ d : F, aFn (-d) = aFn d := by
    intro d; unfold aFn
    by_cases h : d ∈ D
    · simp [h, (hDsym d).mp h]
    · have h' : -d ∉ D := fun hm => h ((hDsym d).mpr hm)
      simp [h, h']
  have hUsym : ∀ p1 p2, U p2 p1 = U p1 p2 := fun p1 p2 => by
    dsimp [U]; have : p1 - p2 = -(p2 - p1) := by abel
    rw [this, huFn_neg]
  have hUdiag : ∀ p, U p p = 0 := fun p => by simp [U, uFn]
  have hUpm1 : ∀ p1 p2, p1 ≠ p2 → U p1 p2 = -1 ∨ U p1 p2 = 1 := fun p1 p2 hne => by
    dsimp [U, uFn]; rw [if_neg (sub_ne_zero.mpr hne.symm)]; split_ifs <;> simp
  have hWpm1 : ∀ p1 p2, W p1 p2 = -1 ∨ W p1 p2 = 1 := fun p1 p2 => by
    dsimp [W, aFn, bFn]
    by_cases hy : p1.2 = p2.2
    · rw [if_pos hy]; split_ifs <;> simp
    · rw [if_neg hy]
      have hdy : p2.2 - p1.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
      rcases hchipm1 (p2.2 - p1.2) hdy with hc | hc
      · by_cases hs : p1.1 + p2.1 = 0
        · simp [hs, hc]
        · rcases hchipm1 (p1.1 + p2.1) hs with hb | hb <;> simp [hs, hc, hb]
      · by_cases hs : p1.1 + p2.1 = 0
        · simp [hs, hc]
        · rcases hchipm1 (p1.1 + p2.1) hs with hb | hb <;> simp [hs, hc, hb]
  have hUrow : ∀ p1, ∑ p2 : F × F, U p1 p2 = 0 := by
    intro p1
    have hshift : ∑ p2 : F × F, uFn (p2 - p1) = ∑ d : F × F, uFn d :=
      Fintype.sum_equiv (Equiv.subRight p1) _ _ (fun _ => rfl)
    dsimp [U]; rw [hshift]
    have hpt : ∀ d : F × F,
        uFn d = 1 - 2 * (if d ∈ A then (1 : ℤ) else 0) - (if d = 0 then (1 : ℤ) else 0) := by
      intro d; unfold uFn
      by_cases h0 : d = 0
      · subst h0; simp [hA0]
      · by_cases hm : d ∈ A <;> simp [h0, hm]
    simp only [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h1 : ∑ _ : F × F, (1 : ℤ) = (q * q : ℕ) := by
      rw [Finset.sum_const, Finset.card_univ, hF2card, nsmul_eq_mul, mul_one]
    have h2 : ∑ d : F × F, (if d ∈ A then (1 : ℤ) else 0) = (A.card : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 2; ext d; simp
    rw [h1, h2]
    have hAcZ : 2 * (A.card : ℤ) + 1 = ((q * q : ℕ) : ℤ) := by exact_mod_cast hAcard
    linarith
  have hUsq : ∀ p1 p2, p1 ≠ p2 → ∑ z : F × F, U p1 z * U p2 z = -1 := by
    intro p1 p2 hne
    let d := p2 - p1
    have hd0 : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hshift : ∑ z : F × F, uFn (z - p1) * uFn (z - p2) = ∑ t : F × F, uFn t * uFn (t - d) := by
      refine Fintype.sum_equiv (Equiv.subRight p1) _ _ (fun z => ?_)
      have hs : z - p1 - d = z - p2 := by dsimp [d]; abel
      change uFn (z - p1) * uFn (z - p2) = uFn (z - p1) * uFn (z - p1 - d)
      rw [hs]
    dsimp [U]; rw [hshift]
    have hdecomp : ∀ t : F × F, uFn t = -(if t ∈ A then (1 : ℤ) else -1) - (if t = 0 then (1 : ℤ) else 0) := by
      intro t; unfold uFn
      by_cases h0 : t = 0
      · subst h0; simp [hA0]
      · by_cases hm : t ∈ A <;> simp [h0, hm]
    have hpt : ∀ t : F × F,
        uFn t * uFn (t - d) =
          (if t ∈ A then (1 : ℤ) else -1) * (if t - d ∈ A then (1 : ℤ) else -1) +
          (if t = 0 then (if t - d ∈ A then (1 : ℤ) else -1) else 0) +
          (if t = d then (if t ∈ A then (1 : ℤ) else -1) else 0) := by
      intro t
      rw [hdecomp t, hdecomp (t - d)]
      by_cases h0 : t = 0
      · subst h0; simp only [↓reduceIte, hA0, hd0.symm, zero_sub, neg_eq_zero, hd0]
        by_cases hm : -d ∈ A <;> simp [hm]
      · by_cases hd : t = d
        · subst hd; simp only [↓reduceIte, hA0, h0, sub_self]
          by_cases hm : d ∈ A <;> simp [hm]
        · have htd : t - d ≠ 0 := sub_ne_zero.mpr hd
          simp only [h0, hd, htd, ↓reduceIte]
          by_cases h1 : t ∈ A <;> by_cases h2 : t - d ∈ A <;> simp [h1, h2]
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
             sum_chi_mul_shift hF2card A d, zero_sub]
    have hnd : (if -d ∈ A then (1 : ℤ) else -1) = (if d ∈ A then (1 : ℤ) else -1) := by
      by_cases hm : d ∈ A
      · simp [hm, (hAsym d).mp hm]
      · have hm' : -d ∉ A := fun h1 => hm ((hAsym d).mpr h1)
        simp [hm, hm']
    rw [hnd]
    have hauto : 4 * (autoCorr A d : ℤ) =
        if d ∈ A then (q : ℤ) * (q : ℤ) - 5 else (q : ℤ) * (q : ℤ) - 1 :=
      autoCorr_spreadSet hq hS0 hScard hd0
    have hAcZ : 2 * (A.card : ℤ) + 1 = ((q * q : ℕ) : ℤ) := by exact_mod_cast hAcard
    by_cases hm : d ∈ A <;> simp only [hm, ↓reduceIte] at hauto ⊢
    · push_cast at hAcZ ⊢; linarith
    · push_cast at hAcZ ⊢; linarith
  have hsum_a : ∑ x : F, aFn x = (k : ℤ) := by
    have hpt : ∀ x : F, aFn x = 1 - 2 * (if x ∈ D then (1 : ℤ) else 0) := by
      intro x; unfold aFn; by_cases h : x ∈ D <;> simp [h]
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : ∑ _ : F, (1 : ℤ) = (q : ℤ) := by
      rw [Finset.sum_const, Finset.card_univ, hq, nsmul_eq_mul, mul_one]
    have h2 : ∑ x : F, (if x ∈ D then (1 : ℤ) else 0) = (D.card : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 2; ext x; simp
    rw [h1, h2]
    have hDZ : 2 * (D.card : ℤ) + (k : ℤ) = (q : ℤ) := by exact_mod_cast hDcard
    linarith
  have hW_rewrite : ∀ (x1 y1 x2 y2 : F),
      W (x1, y1) (x2, y2) =
        (if y1 = y2 then aFn (x2 - x1) else 0) + bFn (x1 + x2) * chi (y2 - y1) := by
    intro x1 y1 x2 y2; dsimp [W]
    by_cases hy : y1 = y2
    · subst hy; simp [hchi0]
    · simp [hy]
  have hWrow : ∀ p1, ∑ p2 : F × F, W p1 p2 = (k : ℤ) := by
    rintro ⟨x1, y1⟩
    rw [Fintype.sum_prod_type]
    simp_rw [hW_rewrite, Finset.sum_add_distrib]
    have h1 : ∑ x2 : F, ∑ y2 : F, (if y1 = y2 then aFn (x2 - x1) else 0) = (k : ℤ) := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hsh : ∑ x2 : F, aFn (x2 - x1) = ∑ x : F, aFn x :=
        Fintype.sum_equiv (Equiv.subRight x1) _ _ (fun _ => rfl)
      rw [hsh, hsum_a]
    have h2 : ∑ x2 : F, ∑ y2 : F, bFn (x1 + x2) * chi (y2 - y1) = 0 := by
      refine Finset.sum_eq_zero (fun x2 _ => ?_)
      rw [← Finset.mul_sum]
      have hsh : ∑ y2 : F, chi (y2 - y1) = ∑ y : F, chi y :=
        Fintype.sum_equiv (Equiv.subRight y1) _ _ (fun _ => rfl)
      rw [hsh, hchisum, mul_zero]
    rw [h1, h2, add_zero]
  have hWcol : ∀ p2, ∑ p1 : F × F, W p1 p2 = (k : ℤ) := by
    rintro ⟨x2, y2⟩
    rw [Fintype.sum_prod_type]
    simp_rw [hW_rewrite, Finset.sum_add_distrib]
    have h1 : ∑ x1 : F, ∑ y1 : F, (if y1 = y2 then aFn (x2 - x1) else 0) = (k : ℤ) := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsh : ∑ x1 : F, aFn (x2 - x1) = ∑ x : F, aFn x :=
        Fintype.sum_equiv (Equiv.subLeft x2) _ _ (fun _ => rfl)
      rw [hsh, hsum_a]
    have h2 : ∑ x1 : F, ∑ y1 : F, bFn (x1 + x2) * chi (y2 - y1) = 0 := by
      refine Finset.sum_eq_zero (fun x1 _ => ?_)
      rw [← Finset.mul_sum]
      have hsh : ∑ y1 : F, chi (y2 - y1) = ∑ y : F, chi y :=
        Fintype.sum_equiv (Equiv.subLeft y2) _ _ (fun _ => rfl)
      rw [hsh, hchisum, mul_zero]
    rw [h1, h2, add_zero]
  have hUW : ∀ p1 p2, ∑ l : F × F, U p1 l * W l p2 = ∑ l : F × F, W p1 l * U l p2 := by
    rintro ⟨x1, y1⟩ ⟨x2, y2⟩
    simp_rw [Fintype.sum_prod_type, hW_rewrite, mul_add, add_mul, Finset.sum_add_distrib]
    have hpart1 :
        (∑ x : F, ∑ y : F, U (x1, y1) (x, y) * (if y = y2 then aFn (x2 - x) else 0)) =
        (∑ x : F, ∑ y : F, (if y1 = y then aFn (x - x1) else 0) * U (x, y) (x2, y2)) := by
      have hlhs : ∀ x : F, (∑ y : F, U (x1, y1) (x, y) * (if y = y2 then aFn (x2 - x) else 0)) =
          uFn (x - x1, y2 - y1) * aFn (x2 - x) := by
        intro x
        have hpt : ∀ y : F, U (x1, y1) (x, y) * (if y = y2 then aFn (x2 - x) else 0) =
            if y = y2 then U (x1, y1) (x, y) * aFn (x2 - x) else 0 := by
          intro y; split_ifs <;> simp
        simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl
      have hrhs : ∀ x : F, (∑ y : F, (if y1 = y then aFn (x - x1) else 0) * U (x, y) (x2, y2)) =
          aFn (x - x1) * uFn (x2 - x, y2 - y1) := by
        intro x
        have hpt : ∀ y : F, (if y1 = y then aFn (x - x1) else 0) * U (x, y) (x2, y2) =
            if y1 = y then aFn (x - x1) * U (x, y) (x2, y2) else 0 := by
          intro y; split_ifs <;> simp
        simp only [hpt, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; rfl
      simp_rw [hlhs, hrhs]
      refine Fintype.sum_equiv (Equiv.subLeft (x1 + x2)) _ _ (fun x => ?_)
      have h1 : x1 + x2 - x - x1 = x2 - x := by abel
      have h2 : x2 - (x1 + x2 - x) = x - x1 := by abel
      change uFn (x - x1, y2 - y1) * aFn (x2 - x) = aFn (x1 + x2 - x - x1) * uFn (x2 - (x1 + x2 - x), y2 - y1)
      rw [h1, h2, mul_comm]
    have hpart2 :
        (∑ x : F, ∑ y : F, U (x1, y1) (x, y) * (bFn (x + x2) * chi (y2 - y))) =
        (∑ x : F, ∑ y : F, (bFn (x1 + x) * chi (y - y1)) * U (x, y) (x2, y2)) := by
      let fl : F × F → ℤ := fun p => U (x1, y1) p * (bFn (p.1 + x2) * chi (y2 - p.2))
      let fr : F × F → ℤ := fun p => (bFn (x1 + p.1) * chi (p.2 - y1)) * U p (x2, y2)
      change (∑ x : F, ∑ y : F, fl (x, y)) = ∑ x : F, ∑ y : F, fr (x, y)
      rw [← Fintype.sum_prod_type, ← Fintype.sum_prod_type]
      let e : F × F ≃ F × F := Equiv.prodCongr (Equiv.addRight (x2 - x1)) (Equiv.subLeft (y1 + y2))
      refine Fintype.sum_equiv e fl fr (fun ⟨x, y⟩ => ?_)
      have hx1 : x1 + (x + (x2 - x1)) = x + x2 := by abel
      have hx2 : x2 - (x + (x2 - x1)) = -(x - x1) := by abel
      have hy1 : (y1 + y2 - y) - y1 = y2 - y := by abel
      have hy2 : y2 - (y1 + y2 - y) = y - y1 := by abel
      change uFn (x - x1, y - y1) * (bFn (x + x2) * chi (y2 - y)) =
        (bFn (x1 + (x + (x2 - x1))) * chi ((y1 + y2 - y) - y1)) *
          uFn (x2 - (x + (x2 - x1)), y2 - (y1 + y2 - y))
      rw [hx1, hx2, hy1, hy2, huFn_reflX]; ring
    rw [hpart1, hpart2]
  have hAB_comm : ∀ x1 x2 : F,
      ∑ x : F, aFn (x - x1) * bFn (x2 + x) = ∑ x : F, bFn (x1 + x) * aFn (x - x2) := by
    intro x1 x2
    refine Fintype.sum_equiv (Equiv.addRight (x2 - x1)) _ _ (fun x => ?_)
    have h1 : x1 + (x + (x2 - x1)) = x2 + x := by abel
    have h2 : (x + (x2 - x1)) - x2 = x - x1 := by abel
    change aFn (x - x1) * bFn (x2 + x) = bFn (x1 + (x + (x2 - x1))) * aFn ((x + (x2 - x1)) - x2)
    rw [h1, h2, mul_comm]
  have hBB : ∀ x1 x2 : F, ∑ x : F, bFn (x1 + x) * bFn (x2 + x) = if x1 = x2 then (q : ℤ) else -1 := by
    intro x1 x2
    rw [Fintype.sum_equiv (Equiv.addLeft x1) _
      (fun t => bFn t * bFn (t - (x1 - x2)))
      (fun x => by
        have hs : x1 + x - (x1 - x2) = x2 + x := by abel
        change bFn (x1 + x) * bFn (x2 + x) = bFn (x1 + x) * bFn (x1 + x - (x1 - x2))
        rw [hs])]
    by_cases heq : x1 = x2
    · subst heq; rw [if_pos rfl, sub_self]
      have hpt : ∀ t : F, bFn t * bFn t = 1 := by
        intro t; unfold bFn; by_cases ht : t = 0
        · simp [ht]
        · rcases hchipm1 t ht with h | h <;> simp [ht, h]
      simp_rw [sub_zero, hpt, Finset.sum_const, Finset.card_univ, hq, nsmul_eq_mul, mul_one]
    · rw [if_neg heq]
      let d := x1 - x2
      have hd0 : d ≠ 0 := sub_ne_zero.mpr heq
      have hpt : ∀ t : F,
          bFn t * bFn (t - d) =
            chi t * chi (t - d) +
            (if t = 0 then -chi (-d) else 0) +
            (if t = d then -chi d else 0) := by
        intro t; unfold bFn
        by_cases h0 : t = 0
        · subst h0; simp [hchi0, hd0, hd0.symm]
        · by_cases hd : t = d
          · subst hd; simp [h0, hchi0]
          · have htd : t - d ≠ 0 := sub_ne_zero.mpr hd
            simp [h0, hd, htd]
      change ∑ t : F, bFn t * bFn (t - d) = -1
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hchiortho d hd0, hchiskew d]
      ring
  have hTT : ∀ y1 y2 : F, ∑ y : F, chi (y - y1) * chi (y - y2) = if y1 = y2 then (q : ℤ) - 1 else -1 := by
    intro y1 y2
    rw [Fintype.sum_equiv (Equiv.subRight y1) _
      (fun t => chi t * chi (t - (y2 - y1)))
      (fun y => by
        have hs : y - y1 - (y2 - y1) = y - y2 := by abel
        change chi (y - y1) * chi (y - y2) = chi (y - y1) * chi (y - y1 - (y2 - y1))
        rw [hs])]
    by_cases heq : y1 = y2
    · subst heq; rw [if_pos rfl, sub_self]
      have hpt : ∀ t : F, chi t * chi t = 1 - if t = 0 then (1 : ℤ) else 0 := by
        intro t; by_cases ht : t = 0
        · subst ht; simp [hchi0]
        · rcases hchipm1 t ht with h | h <;> simp [ht, h]
      simp only [sub_zero, hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
               Finset.sum_const, Finset.card_univ, hq, nsmul_eq_mul, mul_one]
    · rw [if_neg heq]
      exact hchiortho (y2 - y1) (sub_ne_zero.mpr (Ne.symm heq))
  have hAA_le : ∀ x1 x2 : F, ∑ x : F, aFn (x - x1) * aFn (x - x2) ≤ (q : ℤ) := by
    intro x1 x2
    have hle : ∑ x : F, aFn (x - x1) * aFn (x - x2) ≤ ∑ _ : F, (1 : ℤ) :=
      Finset.sum_le_sum (fun x _ => by unfold aFn; split_ifs <;> decide)
    rw [Finset.sum_const, Finset.card_univ, hq, nsmul_eq_mul, mul_one] at hle
    exact hle
  have hq_nonneg : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  have hWWt : ∀ p1 p2, p1 ≠ p2 → ∑ z : F × F, W p1 z * W p2 z ≤ 1 := by
    rintro ⟨x1, y1⟩ ⟨x2, y2⟩ hne
    rw [Fintype.sum_prod_type]
    simp_rw [hW_rewrite]
    have hpt : ∀ (x y : F),
        ((if y1 = y then aFn (x - x1) else 0) + bFn (x1 + x) * chi (y - y1)) *
        ((if y2 = y then aFn (x - x2) else 0) + bFn (x2 + x) * chi (y - y2)) =
        (if y1 = y then aFn (x - x1) else 0) * (if y2 = y then aFn (x - x2) else 0) +
        (if y1 = y then aFn (x - x1) * bFn (x2 + x) * chi (y - y2) else 0) +
        (if y2 = y then bFn (x1 + x) * aFn (x - x2) * chi (y - y1) else 0) +
        (bFn (x1 + x) * bFn (x2 + x)) * (chi (y - y1) * chi (y - y2)) := by
      intro x y; split_ifs <;> ring
    simp_rw [hpt, Finset.sum_add_distrib]
    have h1 :
        ∑ x : F, ∑ y : F, (if y1 = y then aFn (x - x1) else 0) * (if y2 = y then aFn (x - x2) else 0) =
        if y1 = y2 then ∑ x : F, aFn (x - x1) * aFn (x - x2) else 0 := by
      have hin : ∀ x : F,
          ∑ y : F, (if y1 = y then aFn (x - x1) else 0) * (if y2 = y then aFn (x - x2) else 0) =
          if y1 = y2 then aFn (x - x1) * aFn (x - x2) else 0 := by
        intro x
        have h' : ∀ y : F,
            (if y1 = y then aFn (x - x1) else 0) * (if y2 = y then aFn (x - x2) else 0) =
            if y1 = y then (if y2 = y1 then aFn (x - x1) * aFn (x - x2) else 0) else 0 := by
          intro y; by_cases h : y1 = y
          · subst h; split_ifs <;> simp
          · simp [h]
        simp only [h', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        by_cases h : y1 = y2 <;> simp [h, Ne.symm]
      simp_rw [hin]; split_ifs <;> simp
    have hcross :
        (∑ x : F, ∑ y : F, if y1 = y then aFn (x - x1) * bFn (x2 + x) * chi (y - y2) else 0) +
        (∑ x : F, ∑ y : F, if y2 = y then bFn (x1 + x) * aFn (x - x2) * chi (y - y1) else 0) = 0 := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, hAB_comm x1 x2]
      have hneg : y1 - y2 = -(y2 - y1) := by abel
      rw [hneg, hchiskew]; ring
    have h4 :
        ∑ x : F, ∑ y : F, (bFn (x1 + x) * bFn (x2 + x)) * (chi (y - y1) * chi (y - y2)) =
        (if x1 = x2 then (q : ℤ) else -1) * (if y1 = y2 then (q : ℤ) - 1 else -1) := by
      simp_rw [← Finset.mul_sum, hTT, ← Finset.sum_mul, hBB]
    rw [h1, h4]
    have hsum_eq :
        (if y1 = y2 then ∑ x : F, aFn (x - x1) * aFn (x - x2) else 0) +
        (∑ x : F, ∑ y : F, if y1 = y then aFn (x - x1) * bFn (x2 + x) * chi (y - y2) else 0) +
        (∑ x : F, ∑ y : F, if y2 = y then bFn (x1 + x) * aFn (x - x2) * chi (y - y1) else 0) +
        (if x1 = x2 then (q : ℤ) else -1) * (if y1 = y2 then (q : ℤ) - 1 else -1) =
        (if y1 = y2 then ∑ x : F, aFn (x - x1) * aFn (x - x2) else 0) +
        (if x1 = x2 then (q : ℤ) else -1) * (if y1 = y2 then (q : ℤ) - 1 else -1) := by linarith
    rw [hsum_eq]
    by_cases hx : x1 = x2
    · have hy : y1 ≠ y2 := fun hy => hne (Prod.ext hx hy)
      simp only [hx, hy, ↓reduceIte]; linarith
    · by_cases hy : y1 = y2
      · simp only [hx, hy, ↓reduceIte]
        have := hAA_le x1 x2; linarith
      · simp only [hx, hy, ↓reduceIte]; norm_num
  have hWtW : ∀ p1 p2, p1 ≠ p2 → ∑ z : F × F, W z p1 * W z p2 ≤ 1 := by
    intro p1 p2 hne
    have hWtrans : ∀ u v : F × F, W v u =
        (if u.2 = v.2 then aFn (v.1 - u.1) else 0) - bFn (u.1 + v.1) * chi (v.2 - u.2) := by
      rintro ⟨u1, u2⟩ ⟨v1, v2⟩
      rw [hW_rewrite v1 v2 u1 u2]
      have ha : aFn (u1 - v1) = aFn (v1 - u1) := by
        have : u1 - v1 = -(v1 - u1) := by abel
        rw [this, haFn_neg]
      have hb : bFn (v1 + u1) = bFn (u1 + v1) := by rw [add_comm]
      have hc : chi (u2 - v2) = -chi (v2 - u2) := by
        have : u2 - v2 = -(v2 - u2) := by abel
        rw [this, hchiskew]
      by_cases hy : u2 = v2
      · subst hy; simp [ha, hchi0]
      · have hne2 : v2 ≠ u2 := Ne.symm hy
        simp only [hy, hne2, ↓reduceIte, hb, hc]; ring
    have heq : ∑ z : F × F, W z p1 * W z p2 = ∑ z : F × F, W p1 z * W p2 z := by
      rcases p1 with ⟨x1, y1⟩; rcases p2 with ⟨x2, y2⟩
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hptL : ∀ (x y : F),
          W (x, y) (x1, y1) * W (x, y) (x2, y2) =
          (if y1 = y then aFn (x - x1) else 0) * (if y2 = y then aFn (x - x2) else 0) -
          (if y1 = y then aFn (x - x1) * bFn (x2 + x) * chi (y - y2) else 0) -
          (if y2 = y then bFn (x1 + x) * aFn (x - x2) * chi (y - y1) else 0) +
          (bFn (x1 + x) * bFn (x2 + x)) * (chi (y - y1) * chi (y - y2)) := by
        intro x y
        rw [hWtrans (x1, y1) (x, y), hWtrans (x2, y2) (x, y)]
        dsimp only; split_ifs <;> ring
      have hptR : ∀ (x y : F),
          W (x1, y1) (x, y) * W (x2, y2) (x, y) =
          (if y1 = y then aFn (x - x1) else 0) * (if y2 = y then aFn (x - x2) else 0) +
          (if y1 = y then aFn (x - x1) * bFn (x2 + x) * chi (y - y2) else 0) +
          (if y2 = y then bFn (x1 + x) * aFn (x - x2) * chi (y - y1) else 0) +
          (bFn (x1 + x) * bFn (x2 + x)) * (chi (y - y1) * chi (y - y2)) := by
        intro x y
        rw [hW_rewrite, hW_rewrite]; split_ifs <;> ring
      simp_rw [hptL, hptR, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hcross :
          (∑ x : F, ∑ y : F, if y1 = y then aFn (x - x1) * bFn (x2 + x) * chi (y - y2) else 0) +
          (∑ x : F, ∑ y : F, if y2 = y then bFn (x1 + x) * aFn (x - x2) * chi (y - y1) else 0) = 0 := by
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, hAB_comm x1 x2]
        have hneg : y1 - y2 = -(y2 - y1) := by abel
        rw [hneg, hchiskew]; ring
      linarith
    rw [heq]; exact hWWt p1 p2 hne
  have hmain := oddCB_conf_bookFree hF2card hrs hks U W hUsym hUdiag hUpm1 hWpm1
    hUrow hUsq hWrow hWcol hUW hWWt hWtW
  have hVcard : Fintype.card (Bool × (F × F)) = 2 * (q * q) := by
    rw [Fintype.card_prod, Fintype.card_bool, hF2card]
  exact transport_bookFree (Fintype.equivFinOfCardEq hVcard) _ hmain

end PartialSpreadGeneral

-- ============================================================================
-- Part 3: Concrete Pure-Kernel Certificates (q = 11 for k = 3, 5, 7 & q = 19 for k = 3)
-- ============================================================================

private def chi11 (x : ZMod 11) : ℤ :=
  if x = 0 then 0 else if getBit2 0x23a 0 x.val then 1 else -1

private def slopes11 : Finset (ZMod 11) := {1, 2, 9, 10}
private def dNeg11_k3 : Finset (ZMod 11) := {1, 2, 9, 10}
private def dNeg11_k5 : Finset (ZMod 11) := {0, 1, 10}
private def dNeg11_k7 : Finset (ZMod 11) := {1, 10}

private lemma prime11 : Fact (Nat.Prime 11) := ⟨by decide⟩
private lemma chi11_0 : chi11 0 = 0 := by decide
private lemma chi11_pm1 : ∀ x : ZMod 11, x ≠ 0 → chi11 x = -1 ∨ chi11 x = 1 := by decide
private lemma chi11_skew : ∀ x : ZMod 11, chi11 (-x) = -chi11 x := by decide
private lemma chi11_sum : ∑ x : ZMod 11, chi11 x = 0 := by decide
private lemma chi11_ortho : ∀ d : ZMod 11, d ≠ 0 → ∑ x : ZMod 11, chi11 x * chi11 (x - d) = -1 := by decide
private lemma slopes11_0 : (0 : ZMod 11) ∉ slopes11 := by decide
private lemma slopes11_symm : ∀ s : ZMod 11, s ∈ slopes11 ↔ -s ∈ slopes11 := by decide
private lemma slopes11_card : 2 * slopes11.card + 3 = 11 := by decide
private lemma dNeg11_k3_symm : ∀ x : ZMod 11, x ∈ dNeg11_k3 ↔ -x ∈ dNeg11_k3 := by decide
private lemma dNeg11_k3_card : 2 * dNeg11_k3.card + 3 = 11 := by decide
private lemma dNeg11_k5_symm : ∀ x : ZMod 11, x ∈ dNeg11_k5 ↔ -x ∈ dNeg11_k5 := by decide
private lemma dNeg11_k5_card : 2 * dNeg11_k5.card + 5 = 11 := by decide
private lemma dNeg11_k7_symm : ∀ x : ZMod 11, x ∈ dNeg11_k7 ↔ -x ∈ dNeg11_k7 := by decide
private lemma dNeg11_k7_card : 2 * dNeg11_k7.card + 7 = 11 := by decide

/-- Theorem 3(2) (`q = 11, k = 3`): exact non-square `R(B_59, B_62) ≥ 243` (`V = 242`, exact `= 243`). -/
theorem ramsey_k3_59_62_ge_243 :
    ∃ (Γ : SimpleGraph (Fin 242)) (_ : DecidableRel Γ.Adj),
      NoRedBook Γ 59 ∧ NoBlueBook Γ 62 := by
  have : Fact (Nat.Prime 11) := prime11
  exact partialSpread_oddK_bookFree (F := ZMod 11) (q := 11) (r := 59) (s := 62) (k := 3)
    (ZMod.card 11) (by decide) (by decide)
    slopes11 slopes11_0 slopes11_symm slopes11_card
    chi11 chi11_0 chi11_pm1 chi11_skew chi11_sum chi11_ortho
    dNeg11_k3 dNeg11_k3_symm dNeg11_k3_card

/-- Theorem 4a (`q = 11, k = 5`): universal odd-`k` partial-spread bound `R(B_58, B_63) ≥ 243` (`V = 242`). -/
theorem ramsey_k5_58_63_ge_243 :
    ∃ (Γ : SimpleGraph (Fin 242)) (_ : DecidableRel Γ.Adj),
      NoRedBook Γ 58 ∧ NoBlueBook Γ 63 := by
  have : Fact (Nat.Prime 11) := prime11
  exact partialSpread_oddK_bookFree (F := ZMod 11) (q := 11) (r := 58) (s := 63) (k := 5)
    (ZMod.card 11) (by decide) (by decide)
    slopes11 slopes11_0 slopes11_symm slopes11_card
    chi11 chi11_0 chi11_pm1 chi11_skew chi11_sum chi11_ortho
    dNeg11_k5 dNeg11_k5_symm dNeg11_k5_card

/-- Theorem 4a (`q = 11, k = 7`): universal odd-`k` partial-spread bound `R(B_57, B_64) ≥ 243` (`V = 242`). -/
theorem ramsey_k7_57_64_ge_243 :
    ∃ (Γ : SimpleGraph (Fin 242)) (_ : DecidableRel Γ.Adj),
      NoRedBook Γ 57 ∧ NoBlueBook Γ 64 := by
  have : Fact (Nat.Prime 11) := prime11
  exact partialSpread_oddK_bookFree (F := ZMod 11) (q := 11) (r := 57) (s := 64) (k := 7)
    (ZMod.card 11) (by decide) (by decide)
    slopes11 slopes11_0 slopes11_symm slopes11_card
    chi11 chi11_0 chi11_pm1 chi11_skew chi11_sum chi11_ortho
    dNeg11_k7 dNeg11_k7_symm dNeg11_k7_card

private def chi19 (x : ZMod 19) : ℤ :=
  if x = 0 then 0 else if getBit2 0x30af2 0 x.val then 1 else -1

private def slopes19 : Finset (ZMod 19) := {1, 2, 3, 4, 15, 16, 17, 18}

private lemma prime19 : Fact (Nat.Prime 19) := ⟨by decide⟩
private lemma chi19_0 : chi19 0 = 0 := by decide
private lemma chi19_pm1 : ∀ x : ZMod 19, x ≠ 0 → chi19 x = -1 ∨ chi19 x = 1 := by decide
private lemma chi19_skew : ∀ x : ZMod 19, chi19 (-x) = -chi19 x := by decide
private lemma chi19_sum : ∑ x : ZMod 19, chi19 x = 0 := by decide
private lemma chi19_ortho : ∀ d : ZMod 19, d ≠ 0 → ∑ x : ZMod 19, chi19 x * chi19 (x - d) = -1 := by decide
private lemma slopes19_0 : (0 : ZMod 19) ∉ slopes19 := by decide
private lemma slopes19_symm : ∀ s : ZMod 19, s ∈ slopes19 ↔ -s ∈ slopes19 := by decide
private lemma slopes19_card : 2 * slopes19.card + 3 = 19 := by decide

/-- Theorem 3(2) (`q = 19, k = 3`, Dirichlet prime family `q ≡ 19 mod 28`):
    exact non-square `R(B_179, B_182) ≥ 723` (`V = 722`, exact `= 723`). -/
theorem ramsey_k3_179_182_ge_723 :
    ∃ (Γ : SimpleGraph (Fin 722)) (_ : DecidableRel Γ.Adj),
      NoRedBook Γ 179 ∧ NoBlueBook Γ 182 := by
  have : Fact (Nat.Prime 19) := prime19
  exact partialSpread_oddK_bookFree (F := ZMod 19) (q := 19) (r := 179) (s := 182) (k := 3)
    (ZMod.card 19) (by decide) (by decide)
    slopes19 slopes19_0 slopes19_symm slopes19_card
    chi19 chi19_0 chi19_pm1 chi19_skew chi19_sum chi19_ortho
    slopes19 slopes19_symm slopes19_card

end BookRamseyOffDiag
