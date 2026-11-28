/-
  Pure-Kernel (0 sorryAx, 0 native_decide) Lean 4.33.1 Formalization of the
  2-Block Complement-Block & Even-Order PAF Reduction (`evenCB_bookFree`),
  plus Pre-Split 256-Bit 2-Limb GMP Binary-Tree Reflection Bridge.

  Proves:
    1. `compBlock_bookFree`: Unified 2-block complement Cayley theorem on `Bool × G`
       for ANY finite `AddCommGroup G` of order `m ≥ 2` and arbitrary `(r, s)`.
    2. `evenCB_bookFree`: Exact Paper #3 Theorem 5 / PAF Reduction on `V = 4q`
       (`|G| = 2q`, `|A| = |C| = q - 1`, `∀ d ≠ 0, paf A d + paf C d ≤ 0` =>
       `NoRedBook Γ (q - 1) ∧ NoBlueBook Γ (q + 1)`, proving `R(B_{q-1}, B_{q+1}) ≥ 4q + 1`).
    3. `bookRamseyCB_prod4_1chunk`: Pure-kernel GMP bitmask reflection bridge over any
       1-, 2-, 3-, or 4-factor finite Abelian product `ZMod p1 × ZMod p2 × ZMod p3 × ZMod p4`.
-/
import BookRamseyOffDiag.Core

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BookRamseyOffDiag

open Finset

-- ============================================================================
-- Part 1: 2-Block Complement Cayley Graph on `Bool × G`
-- ============================================================================

/-- 2-block complement Cayley graph on `Bool × G` for any finite `AddCommGroup G`. -/
def compBlockGraph {G : Type*} [AddCommGroup G] [DecidableEq G] (A C : Finset G)
    (hA0 : (0 : G) ∉ A) (hAsym : ∀ x : G, x ∈ A ↔ -x ∈ A) :
    SimpleGraph (Bool × G) where
  Adj u v :=
    match u, v with
    | (false, x), (false, y) => y - x ∈ A
    | (true, x),  (true, y)  => x ≠ y ∧ y - x ∉ A
    | (false, x), (true, y)  => y - x ∈ C
    | (true, y),  (false, x) => y - x ∈ C
  symm := by
    constructor
    rintro ⟨b1, x⟩ ⟨b2, y⟩ h
    cases b1 <;> cases b2 <;> simp only at h ⊢
    · have : -(y - x) = x - y := by abel
      rw [← this]; exact (hAsym _).mp h
    · exact h
    · exact h
    · refine ⟨h.1.symm, ?_⟩
      have : -(y - x) = x - y := by abel
      rw [← this]; exact fun hmem => h.2 ((hAsym _).mpr hmem)
  loopless := by
    constructor
    rintro ⟨b, x⟩ h
    cases b <;> simp only at h
    · rw [sub_self] at h; exact hA0 h
    · exact h.1 rfl

instance instDecCompBlockAdj {G : Type*} [AddCommGroup G] [DecidableEq G] (A C : Finset G)
    (hA0 : (0 : G) ∉ A) (hAsym : ∀ x : G, x ∈ A ↔ -x ∈ A) :
    DecidableRel (compBlockGraph A C hA0 hAsym).Adj := by
  intro ⟨b1, x⟩ ⟨b2, y⟩
  cases b1 <;> cases b2 <;> dsimp [compBlockGraph] <;> infer_instance

private lemma card_filter_bool_prod {α : Type*} [Fintype α] [DecidableEq α]
    (P : Bool × α → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter (fun z : α => P (false, z))).card +
      (Finset.univ.filter (fun z : α => P (true, z))).card := by
  let ef : α ↪ Bool × α := ⟨fun z => (false, z), fun _ _ h => (Prod.mk.inj h).2⟩
  let et : α ↪ Bool × α := ⟨fun z => (true, z), fun _ _ h => (Prod.mk.inj h).2⟩
  have hef : ∀ a : α, ef a = (false, a) := fun _ => rfl
  have het : ∀ a : α, et a = (true, a) := fun _ => rfl
  have hpart :
      (Finset.univ.filter P) =
        ((Finset.univ.filter (fun z : α => P (false, z))).map ef) ∪
        ((Finset.univ.filter (fun z : α => P (true, z))).map et) := by
    ext ⟨b, z⟩; cases b <;> simp [hef, het]
  rw [hpart, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
  rw [Finset.disjoint_left]
  intro ⟨b, z⟩ h1 h2
  simp only [Finset.mem_map, hef, het, Prod.mk.injEq] at h1 h2
  rcases h1 with ⟨_, _, rfl, _⟩
  rcases h2 with ⟨_, _, h, _⟩
  cases h

/-- Unified Finite-`AddCommGroup` 2-Block Complement-Block Theorem (`R(B_r, B_s) ≥ 2m + 1`). -/
theorem compBlock_bookFree {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m r s : ℕ} (_hm : 2 ≤ m) (hcard : Fintype.card G = m)
    (A C : Finset G)
    (hA0 : (0 : G) ∉ A)
    (hAsym : ∀ x : G, x ∈ A ↔ -x ∈ A)
    (hC_le_r : C.card ≤ r)
    (hCm_le_s : m ≤ C.card + s)
    (hInRed : ∀ d : G, d ≠ 0 → d ∈ A → autoCorr A d + autoCorr C d < r)
    (hInBlue : ∀ d : G, d ≠ 0 → d ∈ A → m + autoCorr A d + autoCorr C d < 2 * C.card + s)
    (hOutRed : ∀ d : G, d ≠ 0 → d ∉ A → m + autoCorr A d + autoCorr C d < 2 * A.card + r + 2)
    (hOutBlue : ∀ d : G, d ≠ 0 → d ∉ A → 2 * m + autoCorr A d + autoCorr C d < 2 * A.card + 2 * C.card + s + 2) :
    NoRedBook (compBlockGraph A C hA0 hAsym) r ∧
    NoBlueBook (compBlockGraph A C hA0 hAsym) s := by
  let Γ := compBlockGraph A C hA0 hAsym
  have hAA_shift : ∀ x y : G,
      (Finset.univ.filter (fun z : G => z - x ∈ A ∧ z - y ∈ A)).card = autoCorr A (y - x) := by
    intro x y; rw [← autoCorr_eq_sub]
    refine Finset.card_bij (fun z _ => z - x) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      have hs : z - x - (y - x) = z - y := by abel
      exact ⟨hz.1, by rw [hs]; exact hz.2⟩
    · intro _ _ _ _ h; exact sub_left_injective h
    · intro t ht
      simp only [Finset.mem_filter] at ht
      refine ⟨t + x, ?_, by abel⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hs : t + x - y = t - (y - x) := by abel
      exact ⟨by simpa [add_sub_cancel_right] using ht.1, by rw [hs]; exact ht.2⟩
  have hCC_shift_sub : ∀ x y : G,
      (Finset.univ.filter (fun z : G => z - x ∈ C ∧ z - y ∈ C)).card = autoCorr C (y - x) := by
    intro x y; rw [← autoCorr_eq_sub]
    refine Finset.card_bij (fun z _ => z - x) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      have hs : z - x - (y - x) = z - y := by abel
      exact ⟨hz.1, by rw [hs]; exact hz.2⟩
    · intro _ _ _ _ h; exact sub_left_injective h
    · intro t ht
      simp only [Finset.mem_filter] at ht
      refine ⟨t + x, ?_, by abel⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hs : t + x - y = t - (y - x) := by abel
      exact ⟨by simpa [add_sub_cancel_right] using ht.1, by rw [hs]; exact ht.2⟩
  have hCC_shift_rev : ∀ x y : G,
      (Finset.univ.filter (fun z : G => x - z ∈ C ∧ y - z ∈ C)).card = autoCorr C (y - x) := by
    intro x y
    refine Finset.card_bij (fun z _ => x - z) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      have hs : x - z + (y - x) = y - z := by abel
      exact ⟨hz.1, by rw [hs]; exact hz.2⟩
    · intro _ _ _ _ h; exact sub_right_injective h
    · intro t ht
      simp only [Finset.mem_filter] at ht
      refine ⟨x - t, ?_, by abel⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hs : y - (x - t) = t + (y - x) := by abel
      exact ⟨by simpa [sub_sub_cancel] using ht.1, by rw [hs]; exact ht.2⟩
  have hCC_compl_sub : ∀ x y : G,
      (Finset.univ.filter (fun z : G => z - x ∉ C ∧ z - y ∉ C)).card + 2 * C.card =
        m + autoCorr C (y - x) := by
    intro x y
    have hbij :
        (Finset.univ.filter (fun z : G => z - x ∉ C ∧ z - y ∉ C)).card =
        (Finset.univ.filter (fun t : G => t ∉ C ∧ t - (y - x) ∉ C)).card := by
      refine Finset.card_bij (fun z _ => z - x) ?_ ?_ ?_
      · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        have hs : z - x - (y - x) = z - y := by abel
        rw [hs]; exact hz
      · intro _ _ _ _ h; exact sub_left_injective h
      · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        refine ⟨t + x, ?_, by abel⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hs : t + x - y = t - (y - x) := by abel
        rw [hs, add_sub_cancel_right]; exact ht
    rw [hbij]; have hci := card_compl_inter_shift C (y - x); rw [hcard] at hci; exact hci
  have hCC_compl_rev : ∀ x y : G,
      (Finset.univ.filter (fun z : G => x - z ∉ C ∧ y - z ∉ C)).card + 2 * C.card =
        m + autoCorr C (y - x) := by
    intro x y
    have hbij :
        (Finset.univ.filter (fun z : G => x - z ∉ C ∧ y - z ∉ C)).card =
        (Finset.univ.filter (fun t : G => t ∉ C ∧ t - (y - x) ∉ C)).card := by
      refine Finset.card_bij (fun z _ => y - z) ?_ ?_ ?_
      · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        have hs : y - z - (y - x) = x - z := by abel
        rw [hs]; exact ⟨hz.2, hz.1⟩
      · intro _ _ _ _ h; exact sub_right_injective h
      · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        refine ⟨y - t, ?_, by abel⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hs : x - (y - t) = t - (y - x) := by abel
        rw [hs, sub_sub_cancel]; exact ⟨ht.2, ht.1⟩
    rw [hbij]; have hci := card_compl_inter_shift C (y - x); rw [hcard] at hci; exact hci
  have hAA_compl_intra : ∀ x y : G, x ≠ y → y - x ∉ A →
      (Finset.univ.filter (fun z : G => z ≠ x ∧ z ≠ y ∧ z - x ∉ A ∧ z - y ∉ A)).card + 2 * A.card + 2 =
        m + autoCorr A (y - x) := by
    intro x y hne hnotA
    let d := y - x
    have hd0 : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hbij :
        (Finset.univ.filter (fun z : G => z ≠ x ∧ z ≠ y ∧ z - x ∉ A ∧ z - y ∉ A)).card =
        (Finset.univ.filter (fun t : G => t ≠ 0 ∧ t ≠ d ∧ t ∉ A ∧ t - d ∉ A)).card := by
      refine Finset.card_bij (fun z _ => z - x) ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        have hs : z - x - d = z - y := by dsimp [d]; abel
        refine ⟨sub_ne_zero.mpr hz.1, fun h => hz.2.1 (by dsimp [d] at h; exact sub_left_injective h), hz.2.2.1, ?_⟩
        rw [hs]; exact hz.2.2.2
      · intro _ _ _ _ h; exact sub_left_injective h
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        refine ⟨t + x, ?_, by abel⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hs : t + x - y = t - d := by dsimp [d]; abel
        have htx : t + x ≠ x := fun h => ht.1 (by simpa [add_sub_cancel_right] using congrArg (· - x) h)
        refine ⟨htx,
                fun h => ht.2.1 (by dsimp [d]; rw [← h]; abel),
                by simpa [add_sub_cancel_right] using ht.2.2.1, ?_⟩
        rw [hs]; exact ht.2.2.2
    rw [hbij]
    have hsub :
        Finset.univ.filter (fun t : G => t ∉ A ∧ t - d ∉ A) =
        insert 0 (insert d (Finset.univ.filter (fun t : G => t ≠ 0 ∧ t ≠ d ∧ t ∉ A ∧ t - d ∉ A))) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro ⟨ht1, ht2⟩
        by_cases h0 : t = 0
        · exact Or.inl h0
        · by_cases hd : t = d
          · exact Or.inr (Or.inl hd)
          · exact Or.inr (Or.inr ⟨h0, hd, ht1, ht2⟩)
      · rintro (rfl | rfl | ⟨_, _, ht1, ht2⟩)
        · exact ⟨hA0, by rw [zero_sub]; exact fun h => hnotA ((hAsym d).mpr h)⟩
        · exact ⟨hnotA, by rw [sub_self]; exact hA0⟩
        · exact ⟨ht1, ht2⟩
    have hci := card_compl_inter_shift A d
    rw [hcard, hsub, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem] at hci
    · have hfeq :
          (Finset.univ.filter (fun t : G => t ≠ 0 ∧ t ≠ d ∧ t ∉ A ∧ t - d ∉ A)).card =
          (Finset.univ.filter (fun t : G => t ≠ 0 ∧ t ≠ y - x ∧ t ∉ A ∧ t - (y - x) ∉ A)).card := rfl
      rw [hfeq] at hci
      change _ + 1 + 1 + 2 * A.card = m + autoCorr A (y - x) at hci
      omega
    · simp
    · simp [Ne.symm hd0]
  have hcross_red : ∀ x y : G, y - x ∈ C →
      (Finset.univ.filter (fun z : G => z - x ∈ A ∧ y - z ∈ C)).card +
      (Finset.univ.filter (fun z : G => z - x ∈ C ∧ y ≠ z ∧ z - y ∉ A)).card + 1 = C.card := by
    intro x y hyx
    have h1 :
        (Finset.univ.filter (fun z : G => z - x ∈ A ∧ y - z ∈ C)).card =
        (Finset.univ.filter (fun t : G => t ∈ C ∧ t ≠ y - x ∧ (y - x) - t ∈ A)).card := by
      refine Finset.card_bij (fun z _ => y - z) ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        have hsub : y - x - (y - z) = z - x := by abel
        refine ⟨hz.2, fun heq => hA0 (by rw [← hsub, heq, sub_self] at hz; exact hz.1), ?_⟩
        rw [hsub]; exact hz.1
      · intro _ _ _ _ h; exact sub_right_injective h
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        refine ⟨y - t, ?_, by abel⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hsub : y - t - x = y - x - t := by abel
        rw [hsub]; exact ⟨ht.2.2, by simpa [sub_sub_cancel] using ht.1⟩
    have h2 :
        (Finset.univ.filter (fun z : G => z - x ∈ C ∧ y ≠ z ∧ z - y ∉ A)).card =
        (Finset.univ.filter (fun t : G => t ∈ C ∧ t ≠ y - x ∧ (y - x) - t ∉ A)).card := by
      refine Finset.card_bij (fun z _ => z - x) ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        refine ⟨hz.1, fun heq => hz.2.1 (sub_left_injective heq).symm, ?_⟩
        have hsub : y - x - (z - x) = -(z - y) := by abel
        rw [hsub]; exact fun hm => hz.2.2 ((hAsym _).mpr hm)
      · intro _ _ _ _ h; exact sub_left_injective h
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        refine ⟨t + x, ?_, by abel⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by simpa [add_sub_cancel_right] using ht.1,
                fun heq => ht.2.1 (by rw [heq]; abel), ?_⟩
        have hsub : t + x - y = -((y - x) - t) := by abel
        rw [hsub]; exact fun hm => ht.2.2 ((hAsym _).mpr hm)
    rw [h1, h2]
    have hdisj : Disjoint
        (Finset.univ.filter (fun t : G => t ∈ C ∧ t ≠ y - x ∧ (y - x) - t ∈ A))
        (Finset.univ.filter (fun t : G => t ∈ C ∧ t ≠ y - x ∧ (y - x) - t ∉ A)) := by
      rw [Finset.disjoint_left]; intro t ha hb
      simp only [Finset.mem_filter] at ha hb; exact hb.2.2.2 ha.2.2.2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion :
        (Finset.univ.filter (fun t : G => t ∈ C ∧ t ≠ y - x ∧ (y - x) - t ∈ A)) ∪
        (Finset.univ.filter (fun t : G => t ∈ C ∧ t ≠ y - x ∧ (y - x) - t ∉ A)) =
        C.erase (y - x) := by
      ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro (⟨hC, hne, _⟩ | ⟨hC, hne, _⟩) <;> exact ⟨hne, hC⟩
      · rintro ⟨hne, hC⟩
        by_cases hm : (y - x) - t ∈ A
        · exact Or.inl ⟨hC, hne, hm⟩
        · exact Or.inr ⟨hC, hne, hm⟩
    rw [hunion, Finset.card_erase_of_mem hyx]
    have : 1 ≤ C.card := Finset.card_pos.mpr ⟨y - x, hyx⟩
    omega
  have hcross_blue : ∀ x y : G, y - x ∉ C →
      (Finset.univ.filter (fun z : G => z ≠ x ∧ z - x ∉ A ∧ y - z ∉ C)).card +
      (Finset.univ.filter (fun z : G => z ≠ y ∧ z - x ∉ C ∧ ¬(y ≠ z ∧ z - y ∉ A))).card + C.card + 1 = m := by
    intro x y hyx
    have h1 :
        (Finset.univ.filter (fun z : G => z ≠ x ∧ z - x ∉ A ∧ y - z ∉ C)).card =
        (Finset.univ.filter (fun t : G => t ∉ C ∧ t ≠ y - x ∧ (y - x) - t ∉ A)).card := by
      refine Finset.card_bij (fun z _ => y - z) ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        have hsub : y - x - (y - z) = z - x := by abel
        exact ⟨hz.2.2, fun heq => hz.1 (sub_right_injective heq), by rw [hsub]; exact hz.2.1⟩
      · intro _ _ _ _ h; exact sub_right_injective h
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        refine ⟨y - t, ?_, by abel⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hsub : y - t - x = y - x - t := by abel
        exact ⟨fun heq => ht.2.1 (by rw [← heq]; abel), by rw [hsub]; exact ht.2.2, by simpa [sub_sub_cancel] using ht.1⟩
    have h2 :
        (Finset.univ.filter (fun z : G => z ≠ y ∧ z - x ∉ C ∧ ¬(y ≠ z ∧ z - y ∉ A))).card =
        (Finset.univ.filter (fun t : G => t ∉ C ∧ t ≠ y - x ∧ (y - x) - t ∈ A)).card := by
      refine Finset.card_bij (fun z _ => z - x) ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        have hne : y ≠ z := hz.1.symm
        have hmem : z - y ∈ A := by by_contra hn; exact hz.2.2 ⟨hne, hn⟩
        have hsub : y - x - (z - x) = -(z - y) := by abel
        exact ⟨hz.2.1, fun heq => hz.1 (sub_left_injective heq), by rw [hsub]; exact (hAsym _).mp hmem⟩
      · intro _ _ _ _ h; exact sub_left_injective h
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        refine ⟨t + x, ?_, by abel⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hsub : t + x - y = -((y - x) - t) := by abel
        have hmem : t + x - y ∈ A := by rw [hsub]; exact (hAsym _).mp ht.2.2
        exact ⟨fun heq => ht.2.1 (by rw [← heq]; abel),
               by simpa [add_sub_cancel_right] using ht.1, fun ⟨_, hn⟩ => hn hmem⟩
    rw [h1, h2]
    have hdisj : Disjoint
        (Finset.univ.filter (fun t : G => t ∉ C ∧ t ≠ y - x ∧ (y - x) - t ∉ A))
        (Finset.univ.filter (fun t : G => t ∉ C ∧ t ≠ y - x ∧ (y - x) - t ∈ A)) := by
      rw [Finset.disjoint_left]; intro t ha hb
      simp only [Finset.mem_filter] at ha hb; exact ha.2.2.2 hb.2.2.2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion :
        (Finset.univ.filter (fun t : G => t ∉ C ∧ t ≠ y - x ∧ (y - x) - t ∉ A)) ∪
        (Finset.univ.filter (fun t : G => t ∉ C ∧ t ≠ y - x ∧ (y - x) - t ∈ A)) =
        Cᶜ.erase (y - x) := by
      ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                        Finset.mem_erase, Finset.mem_compl]
      constructor
      · rintro (⟨hC, hne, _⟩ | ⟨hC, hne, _⟩) <;> exact ⟨hne, hC⟩
      · rintro ⟨hne, hC⟩
        by_cases hm : (y - x) - t ∈ A
        · exact Or.inr ⟨hC, hne, hm⟩
        · exact Or.inl ⟨hC, hne, hm⟩
    rw [hunion, Finset.card_erase_of_mem (Finset.mem_compl.mpr hyx)]
    have hcompl := Finset.card_compl_add_card C
    have hpos : 1 ≤ Cᶜ.card := Finset.card_pos.mpr ⟨y - x, Finset.mem_compl.mpr hyx⟩
    rw [hcard] at hcompl; omega
  have hcard_filter_eq : ∀ {P Q : G → Prop} [DecidablePred P] [DecidablePred Q],
      (∀ z : G, P z ↔ Q z) →
      (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
    intro P Q _ _ hiff; congr 1; ext z; simp [hiff]
  constructor
  · -- NoRedBook Γ r
    intro ⟨b1, x⟩ ⟨b2, y⟩ hadj
    rw [card_filter_bool_prod]
    cases b1 <;> cases b2
    · change y - x ∈ A at hadj
      have hd0 : y - x ≠ 0 := fun h => hA0 (h ▸ hadj)
      have hf1 : (Finset.univ.filter (fun z : G => Γ.Adj (false, x) (false, z) ∧ Γ.Adj (false, y) (false, z))).card =
          (Finset.univ.filter (fun z : G => z - x ∈ A ∧ z - y ∈ A)).card :=
        hcard_filter_eq (fun _ => Iff.rfl)
      have hf2 : (Finset.univ.filter (fun z : G => Γ.Adj (false, x) (true, z) ∧ Γ.Adj (false, y) (true, z))).card =
          (Finset.univ.filter (fun z : G => z - x ∈ C ∧ z - y ∈ C)).card :=
        hcard_filter_eq (fun _ => Iff.rfl)
      rw [hf1, hf2, hAA_shift x y, hCC_shift_sub x y]
      exact hInRed (y - x) hd0 hadj
    · change y - x ∈ C at hadj
      have hf1 : (Finset.univ.filter (fun z : G => Γ.Adj (false, x) (false, z) ∧ Γ.Adj (true, y) (false, z))).card =
          (Finset.univ.filter (fun z : G => z - x ∈ A ∧ y - z ∈ C)).card :=
        hcard_filter_eq (fun _ => Iff.rfl)
      have hf2 : (Finset.univ.filter (fun z : G => Γ.Adj (false, x) (true, z) ∧ Γ.Adj (true, y) (true, z))).card =
          (Finset.univ.filter (fun z : G => z - x ∈ C ∧ y ≠ z ∧ z - y ∉ A)).card :=
        hcard_filter_eq (fun _ => Iff.rfl)
      rw [hf1, hf2]
      have hc := hcross_red x y hadj
      omega
    · change x - y ∈ C at hadj
      have hf1 : (Finset.univ.filter (fun z : G => Γ.Adj (true, x) (false, z) ∧ Γ.Adj (false, y) (false, z))).card =
          (Finset.univ.filter (fun z : G => z - y ∈ A ∧ x - z ∈ C)).card :=
        hcard_filter_eq (fun z => by change (x - z ∈ C ∧ z - y ∈ A) ↔ (z - y ∈ A ∧ x - z ∈ C); exact and_comm)
      have hf2 : (Finset.univ.filter (fun z : G => Γ.Adj (true, x) (true, z) ∧ Γ.Adj (false, y) (true, z))).card =
          (Finset.univ.filter (fun z : G => z - y ∈ C ∧ x ≠ z ∧ z - x ∉ A)).card :=
        hcard_filter_eq (fun z => by change ((x ≠ z ∧ z - x ∉ A) ∧ z - y ∈ C) ↔ (z - y ∈ C ∧ x ≠ z ∧ z - x ∉ A); tauto)
      rw [hf1, hf2]
      have hc := hcross_red y x hadj
      omega
    · change x ≠ y ∧ y - x ∉ A at hadj
      have hd0 : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hadj.1)
      have hf1 : (Finset.univ.filter (fun z : G => Γ.Adj (true, x) (false, z) ∧ Γ.Adj (true, y) (false, z))).card =
          (Finset.univ.filter (fun z : G => x - z ∈ C ∧ y - z ∈ C)).card :=
        hcard_filter_eq (fun _ => Iff.rfl)
      have hf2 : (Finset.univ.filter (fun z : G => Γ.Adj (true, x) (true, z) ∧ Γ.Adj (true, y) (true, z))).card =
          (Finset.univ.filter (fun z : G => z ≠ x ∧ z ≠ y ∧ z - x ∉ A ∧ z - y ∉ A)).card :=
        hcard_filter_eq (fun z => by
          change ((x ≠ z ∧ z - x ∉ A) ∧ (y ≠ z ∧ z - y ∉ A)) ↔ (z ≠ x ∧ z ≠ y ∧ z - x ∉ A ∧ z - y ∉ A)
          exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨Ne.symm h1, Ne.symm h3, h2, h4⟩,
                 fun ⟨h1, h2, h3, h4⟩ => ⟨⟨Ne.symm h1, h3⟩, ⟨Ne.symm h2, h4⟩⟩⟩)
      rw [hf1, hf2, hCC_shift_rev x y]
      have haa := hAA_compl_intra x y hadj.1 hadj.2
      have ho := hOutRed (y - x) hd0 hadj.2
      omega
  · -- NoBlueBook Γ s
    intro ⟨b1, x⟩ ⟨b2, y⟩ hne hnot
    rw [card_filter_bool_prod]
    cases b1 <;> cases b2
    · change y - x ∉ A at hnot
      have hxy : x ≠ y := fun h => hne (by subst h; rfl)
      have hd0 : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
      have hf1 :
          (Finset.univ.filter (fun z : G => (false, z) ≠ (false, x) ∧ (false, z) ≠ (false, y) ∧
            ¬Γ.Adj (false, x) (false, z) ∧ ¬Γ.Adj (false, y) (false, z))).card =
          (Finset.univ.filter (fun z : G => z ≠ x ∧ z ≠ y ∧ z - x ∉ A ∧ z - y ∉ A)).card :=
        hcard_filter_eq (fun z => by change ((false, z) ≠ (false, x) ∧ (false, z) ≠ (false, y) ∧ z - x ∉ A ∧ z - y ∉ A) ↔ _; simp)
      have hf2 :
          (Finset.univ.filter (fun z : G => (true, z) ≠ (false, x) ∧ (true, z) ≠ (false, y) ∧
            ¬Γ.Adj (false, x) (true, z) ∧ ¬Γ.Adj (false, y) (true, z))).card =
          (Finset.univ.filter (fun z : G => z - x ∉ C ∧ z - y ∉ C)).card :=
        hcard_filter_eq (fun z => by change ((true, z) ≠ (false, x) ∧ (true, z) ≠ (false, y) ∧ z - x ∉ C ∧ z - y ∉ C) ↔ _; simp)
      rw [hf1, hf2]
      have haa := hAA_compl_intra x y hxy hnot
      have hcc := hCC_compl_sub x y
      have ho := hOutBlue (y - x) hd0 hnot
      omega
    · change y - x ∉ C at hnot
      have hf1 :
          (Finset.univ.filter (fun z : G => (false, z) ≠ (false, x) ∧ (false, z) ≠ (true, y) ∧
            ¬Γ.Adj (false, x) (false, z) ∧ ¬Γ.Adj (true, y) (false, z))).card =
          (Finset.univ.filter (fun z : G => z ≠ x ∧ z - x ∉ A ∧ y - z ∉ C)).card :=
        hcard_filter_eq (fun z => by change ((false, z) ≠ (false, x) ∧ (false, z) ≠ (true, y) ∧ z - x ∉ A ∧ y - z ∉ C) ↔ _; simp)
      have hf2 :
          (Finset.univ.filter (fun z : G => (true, z) ≠ (false, x) ∧ (true, z) ≠ (true, y) ∧
            ¬Γ.Adj (false, x) (true, z) ∧ ¬Γ.Adj (true, y) (true, z))).card =
          (Finset.univ.filter (fun z : G => z ≠ y ∧ z - x ∉ C ∧ ¬(y ≠ z ∧ z - y ∉ A))).card :=
        hcard_filter_eq (fun z => by change ((true, z) ≠ (false, x) ∧ (true, z) ≠ (true, y) ∧ z - x ∉ C ∧ ¬(y ≠ z ∧ z - y ∉ A)) ↔ _; simp)
      rw [hf1, hf2]
      have hc := hcross_blue x y hnot
      omega
    · change x - y ∉ C at hnot
      have hf1 :
          (Finset.univ.filter (fun z : G => (false, z) ≠ (true, x) ∧ (false, z) ≠ (false, y) ∧
            ¬Γ.Adj (true, x) (false, z) ∧ ¬Γ.Adj (false, y) (false, z))).card =
          (Finset.univ.filter (fun z : G => z ≠ y ∧ z - y ∉ A ∧ x - z ∉ C)).card :=
        hcard_filter_eq (fun z => by change ((false, z) ≠ (true, x) ∧ (false, z) ≠ (false, y) ∧ x - z ∉ C ∧ z - y ∉ A) ↔ _; simp [and_comm])
      have hf2 :
          (Finset.univ.filter (fun z : G => (true, z) ≠ (true, x) ∧ (true, z) ≠ (false, y) ∧
            ¬Γ.Adj (true, x) (true, z) ∧ ¬Γ.Adj (false, y) (true, z))).card =
          (Finset.univ.filter (fun z : G => z ≠ x ∧ z - y ∉ C ∧ ¬(x ≠ z ∧ z - x ∉ A))).card :=
        hcard_filter_eq (fun z => by change ((true, z) ≠ (true, x) ∧ (true, z) ≠ (false, y) ∧ ¬(x ≠ z ∧ z - x ∉ A) ∧ z - y ∉ C) ↔ _; simp [and_comm])
      rw [hf1, hf2]
      have hc := hcross_blue y x hnot
      omega
    · change ¬(x ≠ y ∧ y - x ∉ A) at hnot
      have hxy : x ≠ y := fun h => hne (by subst h; rfl)
      have hd0 : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
      have hyxA : y - x ∈ A := by by_contra hn; exact hnot ⟨hxy, hn⟩
      have hf1 :
          (Finset.univ.filter (fun z : G => (false, z) ≠ (true, x) ∧ (false, z) ≠ (true, y) ∧
            ¬Γ.Adj (true, x) (false, z) ∧ ¬Γ.Adj (true, y) (false, z))).card =
          (Finset.univ.filter (fun z : G => x - z ∉ C ∧ y - z ∉ C)).card :=
        hcard_filter_eq (fun z => by change ((false, z) ≠ (true, x) ∧ (false, z) ≠ (true, y) ∧ x - z ∉ C ∧ y - z ∉ C) ↔ _; simp)
      have hf2 :
          (Finset.univ.filter (fun z : G => (true, z) ≠ (true, x) ∧ (true, z) ≠ (true, y) ∧
            ¬Γ.Adj (true, x) (true, z) ∧ ¬Γ.Adj (true, y) (true, z))).card =
          (Finset.univ.filter (fun z : G => z - x ∈ A ∧ z - y ∈ A)).card :=
        hcard_filter_eq (fun z => by
          change ((true, z) ≠ (true, x) ∧ (true, z) ≠ (true, y) ∧ ¬(x ≠ z ∧ z - x ∉ A) ∧ ¬(y ≠ z ∧ z - y ∉ A)) ↔
                 (z - x ∈ A ∧ z - y ∈ A)
          simp only [ne_eq, Prod.mk.injEq, true_and]
          constructor
          · rintro ⟨hzx, hzy, h1, h2⟩
            exact ⟨by by_contra hn; exact h1 ⟨Ne.symm hzx, hn⟩, by by_contra hn; exact h2 ⟨Ne.symm hzy, hn⟩⟩
          · rintro ⟨h1, h2⟩
            exact ⟨fun heq => hA0 (by rw [heq, sub_self] at h1; exact h1),
                   fun heq => hA0 (by rw [heq, sub_self] at h2; exact h2),
                   fun ⟨_, hn⟩ => hn h1, fun ⟨_, hn⟩ => hn h2⟩)
      rw [hf1, hf2, hAA_shift x y]
      have hcc := hCC_compl_rev x y
      have hi := hInBlue (y - x) hd0 hyxA
      omega

-- ============================================================================
-- Part 2: Theorem 5 PAF Reduction (`evenCB_bookFree` on `V = 4q` for Even-n k = 2)
-- ============================================================================

/-- **Even-Order 2-Block Complement-Block / PAF Reduction (`evenCB_bookFree`):**
    Over ANY finite `AddCommGroup G` of order `2q` (`q ≥ 3`), if `A ⊂ G \ {0}` is symmetric
    with `|A| = q - 1`, `C ⊂ G` has `|C| = q - 1`, and `PAF_A(d) + PAF_C(d) ≤ 0` for every
    `d ≠ 0`, then `compBlockGraph A C` on `4q` vertices has no red `B_{q-1}` and no blue `B_{q+1}`,
    proving `R(B_{q-1}, B_{q+1}) ≥ 4q + 1` (i.e. `R(B_{n-2}, B_n) ≥ 4n - 3` for even `n = q + 1`). -/
theorem evenCB_bookFree {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {q : ℕ} (hq : 3 ≤ q) (hcard : Fintype.card G = 2 * q)
    (A C : Finset G)
    (hA0 : (0 : G) ∉ A)
    (hAsym : ∀ x : G, x ∈ A ↔ -x ∈ A)
    (hAcard : A.card = q - 1)
    (hCcard : C.card = q - 1)
    (hPAF : ∀ d : G, d ≠ 0 → paf A d + paf C d ≤ 0) :
    NoRedBook (compBlockGraph A C hA0 hAsym) (q - 1) ∧
    NoBlueBook (compBlockGraph A C hA0 hAsym) (q + 1) := by
  have hauto : ∀ d : G, d ≠ 0 → autoCorr A d + autoCorr C d ≤ q - 2 := by
    intro d hd0
    have hp := hPAF d hd0
    rw [paf_eq_autoCorr hcard A d, paf_eq_autoCorr hcard C d, hAcard, hCcard] at hp
    have hq1 : 1 ≤ q := by omega
    have hq2 : 2 ≤ q := by omega
    have hcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by rw [Nat.cast_sub hq1]; simp
    rw [hcast] at hp
    push_cast at hp
    have hZ : (autoCorr A d : ℤ) + (autoCorr C d : ℤ) ≤ (q : ℤ) - 2 := by linarith
    omega
  refine compBlock_bookFree (m := 2 * q) (r := q - 1) (s := q + 1) (by omega) hcard A C hA0 hAsym
    (by omega) (by omega) ?_ ?_ ?_ ?_
  · intro d hd0 _; have := hauto d hd0; omega
  · intro d hd0 _; have := hauto d hd0; omega
  · intro d hd0 _; have := hauto d hd0; omega
  · intro d hd0 _; have := hauto d hd0; omega

-- ============================================================================
-- Part 3: Pure-Kernel GMP Bitmask Reflection Bridge over `ZMod p1 × ... × ZMod p4`
-- ============================================================================

def checkOneDiffCB (mPow p1 p2 p3 p4 m r s k c : ℕ) (a0 a1 c0 c1 d : ℕ) : Bool :=
  if Nat.ble (negProd4 p1 p2 p3 p4 d + 1) d then true
  else
    let aa := countTree mPow 0 m (fun i => getBit2 a0 a1 i && getBit2 a0 a1 (addProd4 p1 p2 p3 p4 i d))
    let cc := countTree mPow 0 m (fun i => getBit2 c0 c1 i && getBit2 c0 c1 (addProd4 p1 p2 p3 p4 i d))
    if getBit2 a0 a1 d then
      Nat.ble (aa + cc + 1) r && Nat.ble (m + aa + cc + 1) (2 * c + s)
    else
      Nat.ble (m + aa + cc + 1) (2 * k + r + 2) && Nat.ble (2 * m + aa + cc + 1) (2 * k + 2 * c + s + 2)

def checkCBHeader (mPow p1 p2 p3 p4 m r s k c : ℕ) (a0 a1 c0 c1 : ℕ) : Bool :=
  Nat.ble 1 p1 &&
  Nat.ble 1 p2 &&
  Nat.ble 1 p3 &&
  Nat.ble 1 p4 &&
  Nat.ble 2 m &&
  Nat.beq m (p1 * p2 * p3 * p4) &&
  Nat.ble m (2 ^ mPow) &&
  Nat.ble c r &&
  Nat.ble m (c + s) &&
  !(getBit2 a0 a1 0) &&
  allTree mPow 1 m (fun d =>
    if Nat.ble (negProd4 p1 p2 p3 p4 d + 1) d then true
    else (getBit2 a0 a1 d == getBit2 a0 a1 (negProd4 p1 p2 p3 p4 d))) &&
  Nat.beq (countTree mPow 0 m (fun i => getBit2 a0 a1 i)) k &&
  Nat.beq (countTree mPow 0 m (fun i => getBit2 c0 c1 i)) c

def checkCBDiffRange (rPow mPow p1 p2 p3 p4 m r s k c lo hi : ℕ) (a0 a1 c0 c1 : ℕ) : Bool :=
  allTree rPow lo hi (fun d => checkOneDiffCB mPow p1 p2 p3 p4 m r s k c a0 a1 c0 c1 d)

theorem bookRamseyCB_prod4_of_forall {mPow p1 p2 p3 p4 m r s k c : ℕ} (a0 a1 c0 c1 : ℕ)
    (hhdr : checkCBHeader mPow p1 p2 p3 p4 m r s k c a0 a1 c0 c1 = true)
    (hdiffs : ∀ d : ℕ, 1 ≤ d → d < m →
      checkOneDiffCB mPow p1 p2 p3 p4 m r s k c a0 a1 c0 c1 d = true) :
    ∃ (Γ : SimpleGraph (Fin (2 * m))) (_ : DecidableRel Γ.Adj),
      NoRedBook Γ r ∧ NoBlueBook Γ s := by
  simp only [checkCBHeader, Bool.and_eq_true, Bool.not_eq_true'] at hhdr
  rcases hhdr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp1_d, hp2_d⟩, hp3_d⟩, hp4_d⟩, hm2_d⟩, hm_prod_d⟩, hmp_d⟩, hcr_d⟩, hcms_d⟩, ha0⟩, hsym_all⟩, hk_d⟩, hc_d⟩
  have hp1 : 1 ≤ p1 := Nat.ble_eq.mp hp1_d
  have hp2 : 1 ≤ p2 := Nat.ble_eq.mp hp2_d
  have hp3 : 1 ≤ p3 := Nat.ble_eq.mp hp3_d
  have hp4 : 1 ≤ p4 := Nat.ble_eq.mp hp4_d
  have hm2 : 2 ≤ m := Nat.ble_eq.mp hm2_d
  have hm_prod : m = p1 * p2 * p3 * p4 := Nat.beq_eq.mp hm_prod_d
  have hmp : m ≤ 2 ^ mPow := Nat.ble_eq.mp hmp_d
  have hcr : c ≤ r := Nat.ble_eq.mp hcr_d
  have hcms : m ≤ c + s := Nat.ble_eq.mp hcms_d
  have hk_cnt : countTree mPow 0 m (fun i => getBit2 a0 a1 i) = k := Nat.beq_eq.mp hk_d
  have hc_cnt : countTree mPow 0 m (fun i => getBit2 c0 c1 i) = c := Nat.beq_eq.mp hc_d
  have : NeZero p1 := ⟨by omega⟩
  have : NeZero p2 := ⟨by omega⟩
  have : NeZero p3 := ⟨by omega⟩
  have : NeZero p4 := ⟨by omega⟩
  let G := ZMod p1 × ZMod p2 × ZMod p3 × ZMod p4
  have hGcard : Fintype.card G = m := by
    simp only [G, Fintype.card_prod, ZMod.card]; rw [hm_prod]; simp only [Nat.mul_assoc]
  let enc (x : G) : ℕ := ((x.1.val * p2 + x.2.1.val) * p3 + x.2.2.1.val) * p4 + x.2.2.2.val
  have henc_lt : ∀ x : G, enc x < m := fun x => by
    rw [hm_prod]; exact mixedRadix_lt (ZMod.val_lt x.1) (ZMod.val_lt x.2.1) (ZMod.val_lt x.2.2.1) (ZMod.val_lt x.2.2.2)
  have henc_dec : ∀ x : G,
      enc x / (p2 * (p3 * p4)) = x.1.val ∧
      (enc x % (p2 * (p3 * p4))) / (p3 * p4) = x.2.1.val ∧
      ((enc x % (p2 * (p3 * p4))) % (p3 * p4)) / p4 = x.2.2.1.val ∧
      ((enc x % (p2 * (p3 * p4))) % (p3 * p4)) % p4 = x.2.2.2.val := fun x =>
    mixedRadix_decode (ZMod.val_lt x.1) (ZMod.val_lt x.2.1) (ZMod.val_lt x.2.2.1) (ZMod.val_lt x.2.2.2)
  have henc_inj : Function.Injective enc := by
    intro x y hxy
    have hx := henc_dec x; have hy := henc_dec y; rw [hxy] at hx
    exact Prod.ext (ZMod.val_injective p1 (hx.1.symm.trans hy.1))
      (Prod.ext (ZMod.val_injective p2 (hx.2.1.symm.trans hy.2.1))
        (Prod.ext (ZMod.val_injective p3 (hx.2.2.1.symm.trans hy.2.2.1))
          (ZMod.val_injective p4 (hx.2.2.2.symm.trans hy.2.2.2))))
  have henc_surj : ∀ i : ℕ, i < m → ∃ x : G, enc x = i := by
    intro i hi
    let p34 := p3 * p4; let p234 := p2 * p34
    have hp4_pos : 0 < p4 := by omega
    have hp34_pos : 0 < p34 := Nat.mul_pos (by omega) hp4_pos
    have hp234_pos : 0 < p234 := Nat.mul_pos (by omega) hp34_pos
    have hi_prod : i < p1 * p234 := by
      have : p1 * p234 = m := by rw [hm_prod]; simp only [p234, p34, Nat.mul_assoc]
      omega
    let i1 := i / p234; let r1 := i % p234
    let i2 := r1 / p34; let r2 := r1 % p34
    let i3 := r2 / p4; let i4 := r2 % p4
    have hi1 : i1 < p1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hi_prod)
    have hr1 : r1 < p2 * p34 := Nat.mod_lt i hp234_pos
    have hi2 : i2 < p2 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hr1)
    have hr2 : r2 < p3 * p4 := Nat.mod_lt r1 hp34_pos
    have hi3 : i3 < p3 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hr2)
    have hi4 : i4 < p4 := Nat.mod_lt r2 hp4_pos
    refine ⟨((i1 : ZMod p1), (i2 : ZMod p2), (i3 : ZMod p3), (i4 : ZMod p4)), ?_⟩
    simp only [enc, ZMod.val_natCast, Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hi2,
               Nat.mod_eq_of_lt hi3, Nat.mod_eq_of_lt hi4]
    have h_r2 : i3 * p4 + i4 = r2 := by have := Nat.div_add_mod r2 p4; rw [Nat.mul_comm] at this; exact this
    have h_r1 : i2 * p34 + r2 = r1 := by have := Nat.div_add_mod r1 p34; rw [Nat.mul_comm] at this; exact this
    have h_i : i1 * p234 + r1 = i := by have := Nat.div_add_mod i p234; rw [Nat.mul_comm] at this; exact this
    calc ((i1 * p2 + i2) * p3 + i3) * p4 + i4
        = i1 * p234 + (i2 * p34 + (i3 * p4 + i4)) := by simp only [p234, p34, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
      _ = i := by rw [h_r2, h_r1, h_i]
  have henc_zero : enc (0 : G) = 0 := by simp [enc]
  have henc_add : ∀ x d : G, enc (x + d) = addProd4 p1 p2 p3 p4 (enc x) (enc d) := by
    intro ⟨x1, x2, x3, x4⟩ ⟨d1, d2, d3, d4⟩
    have hx := henc_dec (x1, x2, x3, x4)
    have hd := henc_dec (d1, d2, d3, d4)
    dsimp [addProd4, enc] at hx hd ⊢
    rw [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]
    change (((x1 + d1).val * p2 + (x2 + d2).val) * p3 + (x3 + d3).val) * p4 + (x4 + d4).val = _
    simp only [ZMod.val_add]
  have henc_neg : ∀ d : G, enc (-d) = negProd4 p1 p2 p3 p4 (enc d) := by
    intro ⟨d1, d2, d3, d4⟩
    have hd := henc_dec (d1, d2, d3, d4)
    dsimp [negProd4, enc] at hd ⊢
    rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]
    have hneg_val : ∀ {q : ℕ} [NeZero q] (z : ZMod q), (-z).val = (q - z.val) % q := by
      intro q _ z
      by_cases hz : z = 0
      · subst hz; simp
      · have hpos : 0 < z.val := Nat.pos_of_ne_zero (fun h => hz ((ZMod.val_eq_zero z).mp h))
        have hlt : z.val < q := ZMod.val_lt z
        rw [ZMod.neg_val, if_neg hz, Nat.mod_eq_of_lt (by omega)]
    change (((-d1).val * p2 + (-d2).val) * p3 + (-d3).val) * p4 + (-d4).val = _
    simp only [hneg_val]
  let A : Finset G := Finset.univ.filter (fun x : G => getBit2 a0 a1 (enc x) = true)
  let C : Finset G := Finset.univ.filter (fun x : G => getBit2 c0 c1 (enc x) = true)
  have hcard_eq : ∀ (f : ℕ → Bool),
      (Finset.univ.filter (fun x : G => f (enc x) = true)).card = countTree mPow 0 m f := by
    intro f; rw [countTree_full m mPow hmp f]
    refine Finset.card_bij (fun x _ => ⟨enc x, henc_lt x⟩) ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx
    · intro _ _ _ _ h; exact henc_inj (congrArg Fin.val h)
    · intro ⟨i, hi⟩ hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rcases henc_surj i hi with ⟨x, rfl⟩
      exact ⟨x, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hf, rfl⟩
  have hAcard : A.card = k := (hcard_eq (fun i => getBit2 a0 a1 i)).trans hk_cnt
  have hCcard : C.card = c := (hcard_eq (fun i => getBit2 c0 c1 i)).trans hc_cnt
  have hA0 : (0 : G) ∉ A := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, henc_zero, ha0, Bool.false_eq_true, not_false_eq_true]
  have hAsym_one : ∀ d : G, d ≠ 0 → enc d ≤ negProd4 p1 p2 p3 p4 (enc d) →
      getBit2 a0 a1 (enc d) = getBit2 a0 a1 (enc (-d)) := by
    intro d hd0 hle
    have hd_pos : 1 ≤ enc d := Nat.pos_of_ne_zero (fun h => hd0 (henc_inj (h.trans henc_zero.symm)))
    have hstep := allTree_sound _ mPow 1 m hsym_all (enc d) hd_pos (henc_lt d) (by have := henc_lt d; omega)
    have hnot : Nat.ble (negProd4 p1 p2 p3 p4 (enc d) + 1) (enc d) = false := by
      cases hb : Nat.ble (negProd4 p1 p2 p3 p4 (enc d) + 1) (enc d) with
      | false => rfl
      | true => have := Nat.ble_eq.mp hb; omega
    simp only [hnot, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hstep
    rw [henc_neg]; exact hstep
  have hAsym : ∀ x : G, x ∈ A ↔ -x ∈ A := by
    intro x
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hx0 : x = 0
    · subst hx0; simp
    · by_cases hle : enc x ≤ enc (-x)
      · rw [hAsym_one x hx0 (by rw [← henc_neg]; exact hle)]
      · have hle' : enc (-x) ≤ negProd4 p1 p2 p3 p4 (enc (-x)) := by
          rw [← henc_neg, neg_neg]; omega
        have heq := hAsym_one (-x) (neg_ne_zero.mpr hx0) hle'
        rw [neg_neg] at heq; rw [heq]
  have hauto_eq : ∀ (m0 m1 : ℕ) (S : Finset G) (hS : S = Finset.univ.filter (fun x : G => getBit2 m0 m1 (enc x) = true))
      (d : G),
      autoCorr S d = countTree mPow 0 m (fun i => getBit2 m0 m1 i && getBit2 m0 m1 (addProd4 p1 p2 p3 p4 i (enc d))) := by
    intro m0 m1 S hS d
    rw [← hcard_eq]
    unfold autoCorr; subst hS; congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, henc_add]
  have hcheck_le : ∀ d : G, d ≠ 0 → enc d ≤ enc (-d) →
      (d ∈ A → autoCorr A d + autoCorr C d < r ∧ m + autoCorr A d + autoCorr C d < 2 * C.card + s) ∧
      (d ∉ A → m + autoCorr A d + autoCorr C d < 2 * A.card + r + 2 ∧
               2 * m + autoCorr A d + autoCorr C d < 2 * A.card + 2 * C.card + s + 2) := by
    intro d hd0 hle
    have hd_pos : 1 ≤ enc d := Nat.pos_of_ne_zero (fun h => hd0 (henc_inj (h.trans henc_zero.symm)))
    have hstep := hdiffs (enc d) hd_pos (henc_lt d)
    have hnot : Nat.ble (negProd4 p1 p2 p3 p4 (enc d) + 1) (enc d) = false := by
      cases hb : Nat.ble (negProd4 p1 p2 p3 p4 (enc d) + 1) (enc d) with
      | false => rfl
      | true => have := Nat.ble_eq.mp hb; rw [← henc_neg] at this; omega
    simp only [checkOneDiffCB, hnot, Bool.false_eq_true, ↓reduceIte] at hstep
    rw [← hauto_eq a0 a1 A rfl d, ← hauto_eq c0 c1 C rfl d] at hstep
    constructor
    · intro hdA
      have hbit : getBit2 a0 a1 (enc d) = true := by simpa [A] using hdA
      simp only [hbit, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hstep
      rw [hCcard]; omega
    · intro hdnotA
      have hbit : getBit2 a0 a1 (enc d) = false := Bool.eq_false_iff.mpr (by simpa [A] using hdnotA)
      simp only [hbit, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hstep
      rw [hAcard, hCcard]; omega
  have hcheck_all : ∀ d : G, d ≠ 0 →
      (d ∈ A → autoCorr A d + autoCorr C d < r ∧ m + autoCorr A d + autoCorr C d < 2 * C.card + s) ∧
      (d ∉ A → m + autoCorr A d + autoCorr C d < 2 * A.card + r + 2 ∧
               2 * m + autoCorr A d + autoCorr C d < 2 * A.card + 2 * C.card + s + 2) := by
    intro d hd0
    by_cases hle : enc d ≤ enc (-d)
    · exact hcheck_le d hd0 hle
    · have hnd := hcheck_le (-d) (neg_ne_zero.mpr hd0) (by rw [neg_neg]; omega)
      rw [autoCorr_neg A d, autoCorr_neg C d] at hnd
      exact ⟨fun h => hnd.1 ((hAsym d).mp h), fun h => hnd.2 (fun h' => h ((hAsym d).mpr h'))⟩
  have hmain := compBlock_bookFree hm2 hGcard A C hA0 hAsym (by omega) (by omega)
    (fun d hd0 h => (hcheck_all d hd0).1 h |>.1)
    (fun d hd0 h => (hcheck_all d hd0).1 h |>.2)
    (fun d hd0 h => (hcheck_all d hd0).2 h |>.1)
    (fun d hd0 h => (hcheck_all d hd0).2 h |>.2)
  have hcard_V : Fintype.card (Bool × G) = 2 * m := by
    rw [Fintype.card_prod, Fintype.card_bool, hGcard]
  exact transport_bookFree (Fintype.equivFinOfCardEq hcard_V) _ hmain

/-- Single-chunk reflection bridge (`rfl` in 1 call). -/
theorem bookRamseyCB_prod4_1chunk {mPow p1 p2 p3 p4 m r s k c : ℕ} (a0 a1 c0 c1 : ℕ)
    (hhdr : checkCBHeader mPow p1 p2 p3 p4 m r s k c a0 a1 c0 c1 = true)
    (hd : checkCBDiffRange mPow mPow p1 p2 p3 p4 m r s k c 1 m a0 a1 c0 c1 = true) :
    ∃ (Γ : SimpleGraph (Fin (2 * m))) (_ : DecidableRel Γ.Adj),
      NoRedBook Γ r ∧ NoBlueBook Γ s := by
  have hmp : m ≤ 2 ^ mPow := by
    simp only [checkCBHeader, Bool.and_eq_true] at hhdr
    exact Nat.ble_eq.mp hhdr.1.1.1.1.1.1.2
  exact bookRamseyCB_prod4_of_forall a0 a1 c0 c1 hhdr (fun d hd1 hdm =>
    allTree_sound _ mPow 1 m hd d hd1 hdm (by omega))

end BookRamseyOffDiag
