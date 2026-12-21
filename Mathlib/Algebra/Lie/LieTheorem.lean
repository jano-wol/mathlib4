/-
Copyright (c) 2024 Lucas Whitfield. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Whitfield, Johan Commelin
-/
module

public import Mathlib.Algebra.Lie.Rank
public import Mathlib.Algebra.Lie.Weights.Basic

import Mathlib.LinearAlgebra.Basis.Flag
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.Finiteness.Nilpotent

/-!
# Lie's theorem for Solvable Lie algebras.

Lie's theorem asserts that Lie modules of solvable Lie algebras over fields of characteristic 0
have a common eigenvector for the action of all elements of the Lie algebra.
This result is named `LieModule.exists_forall_lie_eq_smul_of_isSolvable`.
-/

@[expose] public section

namespace LieModule

section

/-
The following variables generalize the setting where:

- `R` is a principal ideal domain of characteristic zero,
- `L` is a Lie algebra over `R`,
- `V` is a Lie algebra module over `L`
- `A` is a Lie ideal of `L`.

Besides generalizing, it also make the proof of `lie_stable` syntactically smoother.
-/
variable {R L A V : Type*} [CommRing R]
variable [IsPrincipalIdealRing R] [IsDomain R] [CharZero R]
variable [LieRing L] [LieAlgebra R L]
variable [LieRing A] [LieAlgebra R A]
variable [Bracket L A] [Bracket A L]
variable [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
variable [LieRingModule L V] [LieModule R L V]
variable [LieRingModule A V] [LieModule R A V]
variable [IsLieTower L A V] [IsLieTower A L V]

variable (χ : A → R)

open Module (finrank)
open LieModule

local notation "π" => LieModule.toEnd R _ V

private abbrev T (w : A) : Module.End R V := (π w) - χ w • 1

set_option backward.isDefEq.respectTransparency.types false in
/-- An auxiliary lemma used only in the definition `LieModule.weightSpaceOfIsLieTower` below. -/
private lemma weightSpaceOfIsLieTower_aux (z : L) (v : V) (hv : v ∈ weightSpace V χ) :
    ⁅z, v⁆ ∈ weightSpace V χ := by
  rw [mem_weightSpace] at hv ⊢
  intro a
  rcases eq_or_ne v 0 with (rfl | hv')
  · simp only [lie_zero, smul_zero]
  suffices χ ⁅z, a⁆ = 0 by
    rw [leibniz_lie, hv a, lie_smul, lie_swap_lie, hv, this, zero_smul, neg_zero, zero_add]
  let U' : ℕ →o Submodule R V :=
  { toFun n := Submodule.span R {((π z)^i) v | i < n},
    monotone' i j h := Submodule.span_mono (fun _ ⟨c, hc, hw⟩ ↦ ⟨c, lt_of_lt_of_le hc h, hw⟩) }
  have map_U'_le (n : ℕ) : Submodule.map (π z) (U' n) ≤ U' (n + 1) := by
    simp only [OrderHom.coe_mk, Submodule.map_span, toEnd_apply_apply, U']
    apply Submodule.span_mono
    suffices ∀ a < n, ∃ b < n + 1, ((π z) ^ b) v = ((π z) ^ (a + 1)) v by simpa [pow_succ']
    aesop
  have T_apply_succ (w : A) (n : ℕ) :
      Submodule.map (T χ w) (U' (n + 1)) ≤ U' n := by
    simp only [OrderHom.coe_mk, U', Submodule.map_span, Submodule.span_le, Set.image_subset_iff]
    simp only [Set.subset_def, Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    induction n generalizing w
    · simp only [zero_add, Nat.lt_one_iff, LinearMap.sub_apply, LieModule.toEnd_apply_apply,
        LinearMap.smul_apply, one_apply_eq_self, forall_eq, pow_zero, hv w, sub_self, zero_mem]
    · next n hn =>
      intro m hm
      obtain (hm | rfl) : m < n + 1 ∨ m = n + 1 := by lia
      · exact U'.mono (Nat.le_succ n) (hn w m hm)
      have H : ∀ w, ⁅w, (π z ^ n) v⁆ = (T χ w) ((π z ^ n) v) + χ w • ((π z ^ n) v) := by simp
      rw [T, LinearMap.sub_apply, pow_succ', mul_apply_eq_comp, LieModule.toEnd_apply_apply,
        LieModule.toEnd_apply_apply, LinearMap.smul_apply, one_apply_eq_self, leibniz_lie,
        lie_swap_lie w z, H, H, lie_add, lie_smul, add_sub_assoc, add_sub_assoc, sub_self, add_zero]
      refine add_mem (neg_mem <| add_mem ?_ ?_) ?_
      · exact U'.mono n.le_succ (hn _ n n.lt_succ_self)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, n.lt_succ_self, rfl⟩)
      · exact map_U'_le _ <| Submodule.mem_map_of_mem <| hn w n n.lt_succ_self
  set U : LieSubmodule R A V :=
  { toSubmodule := ⨆ k : ℕ, U' k
    lie_mem {w} x hx := by
      rw [show ⁅w, x⁆ = (T χ w) x + χ w • x by simp]
      apply add_mem _ (Submodule.smul_mem _ _ hx)
      set U := ⨆ k : ℕ, U' k
      suffices Submodule.map (T χ w) U ≤ U from this <| Submodule.mem_map_of_mem hx
      rw [Submodule.map_iSup, iSup_le_iff]
      rintro (_ | i)
      · simp [U']
      · exact (T_apply_succ w i).trans (le_iSup _ _) }
  have hzU (x : V) (hx : x ∈ U) : (π z) x ∈ U := by
    suffices Submodule.map (π z) U ≤ U from this <| Submodule.mem_map_of_mem hx
    simp only [U, Submodule.map_iSup, iSup_le_iff]
    exact fun i ↦ (map_U'_le i).trans (le_iSup _ _)
  have trace_za_zero : (LieModule.toEnd R A _ ⁅z, a⁆).trace R U = 0 := by
    have hres : LieModule.toEnd R A U ⁅z, a⁆ = ⁅(π z).restrict hzU, LieModule.toEnd R A U a⁆ := by
      ext ⟨x, hx⟩
      change ⁅⁅z, a⁆, x⁆ = ⁅z, ⁅a, x⁆⁆ - ⁅a, ⁅z, x⁆⁆
      simp only [leibniz_lie z a, add_sub_cancel_right]
    rw [hres, LinearMap.trace_lie]
  have trace_T_U_zero (w : A) : (T χ w).trace R U = 0 := by
    have key (i : ℕ) (hi : i ≠ 0) : ∃ j < i, Submodule.map (T χ w) (U' i) ≤ U' j := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      exact ⟨j, j.lt_succ_self, T_apply_succ w j⟩
    apply IsNilpotent.eq_zero
    apply LinearMap.isNilpotent_trace_of_isNilpotent
    rw [Module.End.isNilpotent_iff_of_finite]
    suffices ⨆ i, U' i ≤ Module.End.maxGenEigenspace (T χ w) 0 by
      intro x
      specialize this x.property
      simp only [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero] at this
      gconvert this with n hn
      ext
      simp only [ZeroMemClass.coe_zero, ← hn]; clear hn
      induction n <;> simp_all [pow_succ']
    apply iSup_le
    intro i x hx
    simp only [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero]
    induction i using Nat.strong_induction_on generalizing x with | ind i ih
    obtain rfl | hi := eq_or_ne i 0
    · simp_all [U']
    obtain ⟨j, hj, hj'⟩ := key i hi
    obtain ⟨k, hk⟩ := ih j hj (hj' <| Submodule.mem_map_of_mem hx)
    use k + 1
    rw [pow_succ, mul_apply_eq_comp, hk]
  have trace_za : (toEnd R A _ ⁅z, a⁆).trace R U = χ ⁅z, a⁆ • (finrank R U) := by
    simpa [T, sub_eq_zero] using trace_T_U_zero ⁅z, a⁆
  suffices finrank R U ≠ 0 by simp_all
  suffices Nontrivial U from Module.finrank_pos.ne'
  have hvU : v ∈ U := by
    apply Submodule.mem_iSup_of_mem 1
    apply Submodule.subset_span
    use 0, zero_lt_one
    rw [pow_zero, one_apply_eq_self]
  exact nontrivial_of_ne ⟨v, hvU⟩ 0 <| by simp [hv']

variable (R V) in
/-- The weight space of `V` with respect to `χ : A → R`, a priori a Lie submodule for `A`, is also a
Lie submodule for `L`. -/
def weightSpaceOfIsLieTower (χ : A → R) : LieSubmodule R L V :=
  { toSubmodule := weightSpace V χ
    lie_mem {z v} hv := private weightSpaceOfIsLieTower_aux χ z v hv }

end

section

variable {k : Type*} [Field k]
variable {L : Type*} [LieRing L] [LieAlgebra k L]
variable {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule L V] [LieModule k L V]

variable [CharZero k] [Module.Finite k V]

set_option linter.style.whitespace false in -- manual alignment is not recognised
open Submodule in
theorem exists_nontrivial_weightSpace_of_lieIdeal [LieModule.IsTriangularizable k L V]
    (A : LieIdeal k L) (hA : IsCoatom A.toSubmodule)
    (χ₀ : Module.Dual k A) [Nontrivial (weightSpace V χ₀)] :
    ∃ (χ : Module.Dual k L), Nontrivial (weightSpace V χ) := by
  obtain ⟨z, -, hz⟩ := exists_mem_notMem_of_lt (hA.lt_top)
  let e : (k ∙ z) ≃ₗ[k] k := (LinearEquiv.toSpanNonzeroSingleton k L z <| by aesop).symm
  have he : ∀ x, e x • z = x := by simp [e]
  have hA : IsCompl A.toSubmodule (k ∙ z) := isCompl_span_singleton_of_isCoatom_of_notMem hA hz
  let π₁ : L →ₗ[k] A       := A.toSubmodule.projectionOnto (k ∙ z) hA
  let π₂ : L →ₗ[k] (k ∙ z) := (k ∙ z).projectionOnto ↑A hA.symm
  set W : LieSubmodule k L V := weightSpaceOfIsLieTower k V χ₀
  obtain ⟨c, hc⟩ : ∃ c, (toEnd k _ W z).HasEigenvalue c := by
    have : Nontrivial W := inferInstanceAs (Nontrivial (weightSpace V χ₀))
    apply Module.End.exists_hasEigenvalue_of_genEigenspace_eq_top
    exact LieModule.IsTriangularizable.maxGenEigenspace_eq_top z
  obtain ⟨⟨v, hv⟩, hvc⟩ := hc.exists_hasEigenvector
  have hv' : ∀ (x : ↥A), ⁅x, v⁆ = χ₀ x • v := by
    simpa [W, weightSpaceOfIsLieTower, mem_weightSpace] using hv
  use (χ₀.comp π₁) + c • (e.comp π₂)
  refine nontrivial_of_ne ⟨v, ?_⟩ 0 ?_
  · rw [mem_weightSpace]
    intro x
    have hπ : (π₁ x : L) + π₂ x = x := projection_add_projection_eq_self hA x
    suffices ⁅projection _ _ hA.symm x, v⁆ = (c • e (π₂ x)) • v by
      calc ⁅x, v⁆
          = ⁅π₁ x, v⁆ + ⁅projection _ _ hA.symm x, v⁆ := congr(⁅$hπ.symm, v⁆) ▸ add_lie _ _ _
        _ = χ₀ (π₁ x) • v + (c • e (π₂ x)) • v    := by rw [hv' (π₁ x), this]
        _ = _ := by simp [add_smul]
    calc ⁅projection _ _ hA.symm x, v⁆
        = e (π₂ x) • ↑(c • ⟨v, hv⟩ : W) := by
          rw [projection_apply, ← he, smul_lie, ← hvc.apply_eq_smul]; rfl
      _ = (c • e (π₂ x)) • v            := by rw [smul_assoc, smul_comm]; rfl
  · simpa [ne_eq, LieSubmodule.mk_eq_zero] using hvc.right

variable (k L V)
variable [Nontrivial V]

open LieAlgebra

-- This lemma is the central inductive argument in the proof of Lie's theorem below.
-- The statement is identical to `LieModule.exists_forall_lie_eq_smul_of_isSolvable`
-- except that it additionally assumes a finiteness hypothesis.
private lemma exists_forall_lie_eq_smul_of_isSolvable_of_finite
    (L : Type*) [LieRing L] [LieAlgebra k L] [LieRingModule L V] [LieModule k L V]
    [IsSolvable L] [LieModule.IsTriangularizable k L V] [Module.Finite k L] :
    ∃ χ : Module.Dual k L, Nontrivial (weightSpace V χ) := by
  obtain H | ⟨A, hA, hAL⟩ := eq_top_or_exists_le_coatom (derivedSeries k L 1).toSubmodule
  · obtain _ | _ := subsingleton_or_nontrivial L
    · use 0
      simpa [trivial_lie_zero, mem_weightSpace, nontrivial_iff] using exists_pair_ne V
    · rw [LieSubmodule.toSubmodule_eq_top] at H
      exact ((derivedSeries_lt_top_of_solvable k L).ne H).elim
  lift A to LieIdeal k L
  · intros
    exact hAL <| LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  obtain ⟨χ', _⟩ := exists_forall_lie_eq_smul_of_isSolvable_of_finite A
  exact exists_nontrivial_weightSpace_of_lieIdeal A hA χ'
termination_by Module.finrank k L
decreasing_by
  rw [← finrank_top k L]
  apply Submodule.finrank_lt_finrank_of_lt
  exact hA.lt_top

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Lie's theorem**: Lie modules of solvable Lie algebras over fields of characteristic 0
have a common eigenvector for the action of all elements of the Lie algebra.

See `LieModule.exists_nontrivial_weightSpace_of_isNilpotent` for the variant that
assumes that `L` is nilpotent and drops the condition that `k` is of characteristic zero. -/
theorem exists_nontrivial_weightSpace_of_isSolvable
    [IsSolvable L] [LieModule.IsTriangularizable k L V] :
    ∃ χ : Module.Dual k L, Nontrivial (weightSpace V χ) := by
  let imL := (toEnd k L V).range
  let toEndo : L →ₗ[k] imL := LinearMap.codRestrict imL.toSubmodule (toEnd k L V)
      (fun x ↦ LinearMap.mem_range.mpr ⟨x, rfl⟩ : ∀ x : L, (toEnd k L V) x ∈ imL)
  have ⟨χ, h⟩ := exists_forall_lie_eq_smul_of_isSolvable_of_finite k V imL
  use χ.comp toEndo
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : weightSpace V χ)
  refine nontrivial_of_ne ⟨v, ?_⟩ 0 ?_
  · rw [mem_weightSpace] at hv ⊢
    intro x
    apply hv (toEndo x)
  · simpa using hv0

omit [CharZero k] in
/-- It suffices to have a common eigenvector in each nonzero quotient of `V`. -/
theorem my_proof_this
    (h : ∀ N : LieSubmodule k L V, Nontrivial (V ⧸ N) →
      ∃ χ : Module.Dual k L, Nontrivial (weightSpace (V ⧸ N) χ)) :
    ∃ f : Fin (Module.finrank k V + 1) → LieSubmodule k L V,
      (∀ i, Module.finrank k (f i) = i.val) ∧ StrictMono f := by
  induction hn : Module.finrank k V generalizing V with
  | zero =>
  · let f : Fin 1 → LieSubmodule k L V
    | 0 => ⊥
    have m : f 0 = ⊥ := by
      exact (LieSubmodule.toSubmodule_eq_bot (f 0)).mp rfl
    use f
    constructor
    · intro n
      let qq := Set.range f
      have mm2 (s : Fin 1) : s = 0 := by exact Fin.fin_one_eq_zero s
      have mm1 (s : Fin 1) : f s = ⊥ := by
        have := mm2 s
        rw [this]
      rw [mm1]
      have tt : Module.finrank k (⊥ : LieSubmodule k L V) = 0 := by
        exact Module.finrank_eq_zero_of_subsingleton k (⊥ : LieSubmodule k L V)
      rw [tt]
      rw [mm2 n]
      exact Nat.eq_of_beq_eq_true rfl
    intro p q
    have p0 := Fin.fin_one_eq_zero p
    have q0 := Fin.fin_one_eq_zero q
    intro c
    rw [p0, q0] at c
    have := Nat.not_succ_le_zero 0 c
    contradiction
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h | hpos
    · rw [h]
      let f : Fin 2 → LieSubmodule k L V
      | 0 => ⊥
      | 1 => ⊤
      use f
      constructor
      · intro i
        have mm : i = 0 ∨ i = 1 := by
          grind
        rcases mm with hz | hz1
        · rw [hz]
          apply finrank_bot
        rw [hz1]
        simp only [Fin.isValue, Nat.reduceAdd, Fin.coe_ofNat_eq_mod, Nat.mod_succ]
        dsimp [f]
        rw [h] at hn
        simp only [zero_add] at hn
        have := finrank_top k V
        rw [hn] at this
        exact this
      intro p q hpq
      have : p = 0 ∧ q = 1 := by
        grind
      rw [this.1, this.2]
      simp_all only [Nat.reduceAdd, Fin.isValue, zero_add, zero_lt_one, bot_lt_top, f]
    -- Apply the quotient hypothesis to the kernel of a surjection, using V / ker q ≃ W.
    have weightSpaceOfSurjective {W : Type _} [AddCommGroup W] [Module k W]
        [LieRingModule L W] [LieModule k L W] [Nontrivial W]
        (q : V →ₗ⁅k,L⁆ W) (hq : Function.Surjective q) :
        ∃ χ : Module.Dual k L, Nontrivial (weightSpace W χ) := by
      let e : (V ⧸ q.ker) ≃ₗ[k] W := q.toLinearMap.quotKerEquivOfSurjective hq
      obtain ⟨χ, hχ⟩ := h q.ker e.symm.injective.nontrivial
      obtain ⟨⟨v, hv⟩, hv₀⟩ := exists_ne (0 : weightSpace (V ⧸ q.ker) χ)
      refine ⟨χ, nontrivial_of_ne ⟨e v, ?_⟩ 0 ?_⟩
      · rw [mem_weightSpace] at hv ⊢
        intro x
        rw [← map_smul, ← hv]
        obtain ⟨w, rfl⟩ := LieSubmodule.Quotient.surjective_mk' q.ker v
        exact (q.map_lie x w).symm
      · simpa using hv₀
    obtain ⟨r, hr⟩ := weightSpaceOfSurjective
      (LieModuleHom.id : V →ₗ⁅k,L⁆ V) Function.surjective_id
    obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : weightSpace V r)
    have : v ≠ 0 := by
      simp_all only [ne_eq, LieSubmodule.mk_eq_zero, not_false_eq_true]
    let g : LieSubmodule k L V := {
      carrier := {s • v | s : k}
      add_mem' := by
        intro x y c d
        simp only [Set.mem_ofPred_eq] at c
        simp only [Set.mem_ofPred_eq] at d
        simp only [Set.mem_ofPred_eq]
        obtain ⟨p, pp⟩ := c
        obtain ⟨q, qq⟩ := d
        use p + q
        rw [add_smul, pp, qq]
      zero_mem' := by
        simp
      smul_mem' := by
        intro x y c
        simp only [Set.mem_ofPred_eq] at c
        simp only [Set.mem_ofPred_eq]
        obtain ⟨p, pp⟩ := c
        use p • x
        rw [← pp, smul_comm]
        exact smul_assoc p x v
      lie_mem := by
        intro x y hx
        simp only [Set.mem_ofPred_eq] at hx
        simp only [Set.mem_ofPred_eq]
        obtain ⟨p, pp⟩ := hx
        rw [← pp]
        simp only [lie_smul]
        have : ⁅x, v⁆ = (r x) • v := by
          exact (mem_weightSpace r v).1 hv x
        rw [this]
        use p • r x
        exact smul_assoc p (r x) v
    }
    have tt : Module.finrank k g.toSubmodule = 1 := by
      refine Module.rank_eq_one_iff_finrank_eq_one.mp ?_
      refine rank_eq_one_iff.mpr ?_
      let vg : g := {
        val := by
          exact v
        property := by
          use 1
          exact one_smul k v
      }
      use vg
      constructor
      · exact Subtype.coe_ne_coe.mp this
      intro w
      obtain ⟨h1, ⟨h2, h3⟩⟩ := w
      use h2
      exact SetLike.coe_eq_coe.mp h3
    let f : V →ₗ⁅k,L⁆ V ⧸ g := by
      exact LieSubmodule.Quotient.mk' g
    have hqf : Function.Surjective f := LieSubmodule.Quotient.surjective_mk' g
    --have cc : f.ker = g := by
    --  exact LieSubmodule.Quotient.mk'_ker g
    --have cc2 := LieSubmodule.Quotient.range_mk' g
    have := Submodule.finrank_quotient_add_finrank g.toSubmodule
    rw [hn] at this
    rw [tt] at this
    simp only [Nat.add_right_cancel_iff] at this
    have goal : Module.finrank k (V ⧸ g) = n := this
    have _i : Nontrivial (V ⧸ g) := by
      have k : Module.finrank k (V ⧸ g) > 0 := by
        rw [goal]
        exact hpos
      exact Module.nontrivial_of_finrank_pos k
    have ihh := ih (V ⧸ g) (by
      intro N hN
      exact weightSpaceOfSurjective ((LieSubmodule.Quotient.mk' N).comp f)
        ((LieSubmodule.Quotient.surjective_mk' N).comp hqf)) goal
    clear weightSpaceOfSurjective h ih
    obtain ⟨E, ⟨a1, a2⟩⟩ := ihh
    let F : Fin (n + 1) → LieSubmodule k L V := by
      intro a
      exact LieSubmodule.comap f (E a)
    have Fh0 (m : Fin (n + 1)) : Module.finrank k (F m) = m + 1 := by
      have help : LieSubmodule.map f (F m) = E m := by
        exact LieSubmodule.map_comap_eq (E m) f fun ⦃x⦄ a ↦ hqf x
      let fr := LinearMap.domRestrict f.toLinearMap (F m)
      have pt := LinearMap.finrank_range_add_finrank_ker fr
      have pt1 : Module.finrank k fr.range = m := by
        have : fr.range = E m := by
          rw [← help]
          dsimp [fr]
          aesop
        rw [this]
        have tt := a1 m
        exact tt
      have pt2 : Module.finrank k fr.ker = 1 := by
        have mke : g ≤ f.ker := by
          aesop
        have tttv : f.ker = g := by
          exact LieSubmodule.Quotient.mk'_ker g
        have mkee : g ≤ F m := by
          dsimp [F]
          have ttt : f.ker = g := by
            exact LieSubmodule.Quotient.mk'_ker g
          have mm := ttt.symm
          have mmmm : f.ker ≤ LieSubmodule.comap f ⊥ := by
            exact
              (LieSubmodule.toSubmodule_le_toSubmodule f.ker (LieSubmodule.comap f ⊥)).mp
                fun ⦃x⦄ a ↦ a
          have mmmm2 : LieSubmodule.comap f ⊥ ≤ LieSubmodule.comap f (E m) := by
            have mmmm3 : (LieSubmodule.comap f ⊥).toSubmodule ≤
                (LieSubmodule.comap f (E m)).toSubmodule := by
              aesop
            exact
              (LieSubmodule.toSubmodule_le_toSubmodule (LieSubmodule.comap f ⊥)
                    (LieSubmodule.comap f (E m))).mp
                mmmm3
          exact
            (LieSubmodule.toSubmodule_le_toSubmodule g (LieSubmodule.comap f (E m))).mp fun ⦃x⦄ a ↦
              mmmm2 (mke a)
        dsimp only [fr]
        rw [LinearMap.ker_domRestrict, ← LieModuleHom.ker_toSubmodule, tttv]
        exact (Submodule.comapSubtypeEquivOfLe
          (show g.toSubmodule ≤ (F m).toSubmodule from mkee)).finrank_eq.trans tt
      rw [pt1, pt2] at pt
      exact pt.symm
    have Fh1 : StrictMono F := by
      intro x y hxy
      have k : E x ≤ E y := by
        have := a2 hxy
        exact Std.le_of_lt (a2 hxy)
      have := Submodule.comap_mono (f := f.toLinearMap) k
      dsimp [F]
      have s1 : LieSubmodule.comap f (E x) ≤ LieSubmodule.comap f (E y) := by
        exact
          (LieSubmodule.toSubmodule_le_toSubmodule (LieSubmodule.comap f (E x))
                (LieSubmodule.comap f (E y))).mp
            this
      have s15 : F x ≠ F y := by
        intro hc
        have s1 := Fh0 x
        have s2 := Fh0 y
        rw [hc] at s1
        rw [s1] at s2
        grind
      have s2 : LieSubmodule.comap f (E x) ≠ LieSubmodule.comap f (E y) := by
        apply s15
      exact Std.lt_of_le_of_ne this s2
    let ff : Fin (n + 2) → LieSubmodule k L V := Fin.cons ⊥ F
    have ff0 : ff 0 = ⊥ := by
          exact (LieSubmodule.toSubmodule_eq_bot (ff 0)).mp rfl
    have ffpos (m : Fin (n + 2)) (h1 : m ≠ 0) : ∃(p : Fin (n + 1)), ff m = F p ∧ m = p.succ := by
      have keyvvv : ∃(i : Fin (n + 1)), i.succ = m := by
        exact Fin.exists_succ_eq_of_ne_zero h1
      obtain ⟨p, q⟩ := keyvvv
      use p
      constructor
      · rw [← q]
        dsimp [ff]
        simp only [Fin.cons_succ]
      exact q.symm
    use ff
    constructor
    · intro nn
      have mr1 : nn = 0 ∨ nn ≠ 0 := by exact Decidable.eq_or_ne nn 0
      rcases mr1 with hz | hnz
      · rw [hz]
        apply finrank_bot
      obtain ⟨d1, ⟨d2, d3⟩⟩ := ffpos nn hnz
      rw [d2]
      rw [d3]
      exact Nat.succ_inj.mp (congrArg Nat.succ (Fh0 d1))
    intro x y hxy
    have pmp : x = 0 ∨ 0 < x := by exact eq_zero_or_pos x
    rcases pmp with pmp1 | pmp2
    · rw [pmp1]
      rw [ff0]
      have t1 : Nontrivial (ff y) := by
        have hny : y ≠ 0 := by exact Fin.ne_zero_of_lt hxy
        obtain ⟨d1, ⟨d2, d3⟩⟩ := ffpos y hny
        rw [d2]
        have help := Fh0 d1
        have help2 : Module.finrank k (F d1) > 0 := by
          rw [help]
          exact Nat.zero_lt_succ ↑d1
        have help3 := Module.finrank_pos_iff (R := k) (M := F d1)
        apply help3.1
        exact help2
      have t2 : ff y ≠ ⊥ := by
        exact (LieSubmodule.nontrivial_iff_ne_bot k L V).mp t1
      exact bot_lt_iff_ne_bot.mpr t2
    have in1 : x ≠ 0 := by
      exact Fin.pos_iff_ne_zero.mp pmp2
    have in2 : y ≠ 0 := by
      have tr: 0 < y := by
        calc
         0 < x := by exact pmp2
         _ < y := by exact hxy
      exact Fin.pos_iff_ne_zero.mp tr
    obtain ⟨d1, ⟨d2, d3⟩⟩ := ffpos x in1
    obtain ⟨e1, ⟨e2, e3⟩⟩ := ffpos y in2
    rw [d2, e2]
    have in3 : d1 < e1 := by
      grind
    exact Fh1 in3

omit [CharZero k] [Nontrivial V] in
open Module Submodule Set in
/-- A complete invariant flag gives a common upper triangular basis. -/
theorem exists_basis_isUpperTriangular_of_flag
    {ι : Type*} [Fintype ι] [LinearOrder ι] (hι : Fintype.card ι = finrank k V)
    (hf : ∃ f : Fin (finrank k V + 1) → LieSubmodule k L V,
      (∀ i, finrank k (f i) = i.val) ∧ StrictMono f) :
    ∃ B : Basis ι k V, ∀ x : L, (LinearMap.toMatrix B B (toEnd k L V x)).IsUpperTriangular := by
  obtain ⟨F, hdim, hmono⟩ := hf
  let n := finrank k V
  have hd (i) : finrank k (F i).toSubmodule = i.val := hdim i
  have hlt (i : Fin n) : (F i.castSucc).toSubmodule < (F i.succ).toSubmodule :=
    hmono i.castSucc_lt_succ
  -- Choose one new vector at each step of the invariant flag.
  choose v hv hv' using fun i ↦ exists_mem_notMem_of_lt (hlt i)
  have hspan (i : Fin (n + 1)) : span k (v '' {j | j.castSucc < i}) = (F i).toSubmodule := by
    induction i using Fin.induction with
    | zero => simp [Submodule.finrank_eq_zero.mp (hd 0)]
    | succ i ih =>
      have he : {j : Fin n | j.castSucc < i.succ} = insert i {j | j.castSucc < i.castSucc} := by
        ext
        simp [le_iff_eq_or_lt]
      rw [he, image_insert_eq, span_insert, ih, sup_comm]
      apply Submodule.eq_of_le_of_finrank_eq
        (sup_le (hlt i).le ((span_singleton_le_iff_mem _ _).mpr (hv i)))
      rw [finrank_sup_span_singleton (hv' i), hd, hd]
      rfl
  have htop : span k (Set.range v) = ⊤ := by
    simpa [Submodule.eq_top_of_finrank_eq (hd (Fin.last n))] using hspan (Fin.last n)
  let B := basisOfTopLeSpanOfCardEqFinrank v htop.ge (Fintype.card_fin n)
  have hB (i) : B.flag i = (F i).toSubmodule := by simpa [B, Basis.flag] using hspan i
  -- The image of the j-th basis vector lies in the span of the first j + 1 vectors.
  have htri (x : L) : (LinearMap.toMatrix B B (toEnd k L V x)).IsUpperTriangular := by
    intro i j hij
    rw [LinearMap.toMatrix_apply]
    apply B.mem_flag_iff_repr_eq_zero.mp _ i (Fin.succ_le_castSucc_iff.mpr hij)
    rw [hB]
    exact (F j.succ).lie_mem (by simpa [B] using hv j)
  let e := Fintype.orderIsoFinOfCardEq ι hι
  refine ⟨B.reindex e.toEquiv, fun x i j hij ↦ ?_⟩
  simpa [LinearMap.toMatrix_apply] using htri x (e.symm.strictMono hij)

open Module in
/-- Lie's theorem in matrix form, with a basis indexed by any finite linear order
of the correct cardinality. -/
theorem lie_class_of_card_eq_finrank {ι : Type*} [Fintype ι] [LinearOrder ι]
    [IsSolvable L] [LieModule.IsTriangularizable k L V] (hι : Fintype.card ι = finrank k V) :
    ∃ B : Basis ι k V, ∀ x : L, (LinearMap.toMatrix B B (toEnd k L V x)).IsUpperTriangular := by
  apply exists_basis_isUpperTriangular_of_flag k L V hι
  apply my_proof_this k L V
  intro N hN
  have : IsTriangularizable k L (V ⧸ N) := by
    let q := (LieSubmodule.Quotient.mk' N).toLinearMap
    have hq : Function.Surjective q := LieSubmodule.Quotient.surjective_mk' N
    refine ⟨fun x ↦ top_unique ?_⟩
    calc
      ⊤ = Submodule.map q ⊤ := by rw [Submodule.map_top, LinearMap.range_eq_top_of_surjective q hq]
      _ = Submodule.map q (⨆ μ, (toEnd k L V x).maxGenEigenspace μ) := by
        rw [IsTriangularizable.maxGenEigenspace_eq_top]
      _ ≤ ⨆ μ, (toEnd k L (V ⧸ N) x).maxGenEigenspace μ := by
        rw [Submodule.map_iSup]
        exact iSup_mono fun μ ↦ Module.End.map_genEigenspace_le q
          (LieSubmodule.Quotient.toEnd_comp_mk' N x) μ ⊤
  exact exists_nontrivial_weightSpace_of_isSolvable k L (V ⧸ N)

open Module in
/-- **Lie's theorem** in matrix form. All elements of `L` act by upper triangular matrices
in a common basis of `V`. -/
theorem lie_class [IsSolvable L] [LieModule.IsTriangularizable k L V] :
    ∃ B : Basis (Fin (finrank k V)) k V, ∀ x : L,
      (LinearMap.toMatrix B B (toEnd k L V x)).IsUpperTriangular :=
  lie_class_of_card_eq_finrank k L V (Fintype.card_fin _)

omit [CharZero k] in
open Module in
/-- Engel's theorem in matrix form, with a basis indexed by any finite linear order
of the correct cardinality. -/
theorem engel_class_of_card_eq_finrank {ι : Type*} [Fintype ι] [LinearOrder ι]
    (h : ∀ x, _root_.IsNilpotent (toEnd k L V x)) (hι : Fintype.card ι = finrank k V) :
    ∃ B : Basis ι k V, ∀ x : L,
      (LinearMap.toMatrix B B (toEnd k L V x)).IsStrictlyUpperTriangular := by
  have : IsNilpotent L V := (isNilpotent_iff_forall' (R := k)).mpr h
  obtain ⟨B, hB⟩ := exists_basis_isUpperTriangular_of_flag k L V hι (by
    apply my_proof_this k L V
    intro N hN
    have : IsNilpotent L (V ⧸ N) := by
      obtain ⟨n, hn⟩ := IsNilpotent.nilpotent k L V
      exact (isNilpotent_quotient_iff k L V N).mpr ⟨n, hn.le.trans bot_le⟩
    use 0
    have hzero : weightSpace (V ⧸ N) (0 : Module.Dual k L) = maxTrivSubmodule k L (V ⧸ N) := by
      ext v
      simp [mem_weightSpace, mem_maxTrivSubmodule]
    rw [hzero]
    exact nontrivial_max_triv_of_isNilpotent k L (V ⧸ N))
  refine ⟨B, fun x ↦ ?_⟩
  let A := LinearMap.toMatrix B B (toEnd k L V x)
  have hpow (n : ℕ) : (A ^ n).diag = A.diag ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Matrix.IsUpperTriangular.diag_mul ((hB x).pow n) (hB x), ih, pow_succ]
  obtain ⟨n, hn⟩ := (LinearMap.isNilpotent_toMatrix_iff B _).mpr (h x)
  refine Matrix.strictBlockTriangular_iff_blockTriangular_and_eq_zero.mpr ⟨hB x, ?_⟩
  rintro i j rfl
  apply eq_zero_of_pow_eq_zero (n := n)
  simpa [A, hn] using congrFun (hpow n).symm i

omit [CharZero k] in
open Module in
/-- **Engel's theorem** in matrix form. If every element of `L` acts nilpotently, all act
by strictly upper triangular matrices in a common basis of `V`. -/
theorem engel_class (h : ∀ x, _root_.IsNilpotent (toEnd k L V x)) :
    ∃ B : Basis (Fin (finrank k V)) k V, ∀ x : L,
      (LinearMap.toMatrix B B (toEnd k L V x)).IsStrictlyUpperTriangular :=
  engel_class_of_card_eq_finrank k L V h (Fintype.card_fin _)

def StrictTriangular {ι : Type*} [LE ι] (M : Matrix ι ι k) : Prop :=
  ∀ ⦃i j⦄, j <= i → M i j = 0

omit [CharZero k] in
theorem tracce {ι : Type*} [Fintype ι] [LinearOrder ι] {M : Matrix ι ι k}
    {N : Matrix ι ι k} (h1 : M.IsUpperTriangular) (h2 : StrictTriangular k N) :
    (M * N).trace = 0 := by
  dsimp [Matrix.trace]
  rw [Finset.sum_eq_zero]
  intro x hx
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_zero]
  intro i hi
  have : x <= i ∨ i <= x := by
    exact LinearOrder.le_total x i
  rcases this with h | h
  · have := h2 h
    rw [this]
    simp only [mul_zero]
  have : x = i ∨ i < x := by
    exact Or.symm (Decidable.lt_or_eq_of_le' h)
  rcases this with h | h
  · rw [h]
    have m : i <= i := by
      (expose_names; exact le_of_le_of_eq h_1 h)
    rw [h2 m]
    exact mul_zero (M i i)
  have := h1 h
  rw [this]
  simp only [zero_mul]

omit [CharZero k] in
theorem mulUp {ι : Type*} [Fintype ι] [LinearOrder ι] {M : Matrix ι ι k}
    {N : Matrix ι ι k} (h1 : M.IsUpperTriangular) (h2 : N.IsUpperTriangular) :
    (M * N).IsUpperTriangular := by
  intro i j hij
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_zero]
  intro x hx
  have : x < i ∨ i <= x := by
    exact lt_or_ge x i
  rcases this with h | h
  · rw[h1 h]
    simp only [zero_mul]
  have mm : j < x := by
    exact Std.lt_of_lt_of_le hij h
  rw[h2 mm]
  simp only [mul_zero]

omit [CharZero k] in
theorem mulUpDiag {ι : Type*} [Fintype ι] [LinearOrder ι] {M : Matrix ι ι k}
    {N : Matrix ι ι k} (h1 : M.IsUpperTriangular) (h2 : N.IsUpperTriangular) (i : ι) :
    (M * N) i i = M i i * N i i := by
  rw [Matrix.mul_apply]
  let I : Finset ι := {r : ι | true}
  let J : Finset ι := {r : ι | r = i}
  have mm : ∑ s ∈ I, M i s * N s i = ∑ j, M i j * N j i := by
    exact Finset.sum_filter (fun a ↦ true = true) fun a ↦ M i a * N a i
  rw [← mm]
  have split₁ := Finset.sum_filter_add_sum_filter_not I
    (fun j ↦ i = j)
    (fun j ↦ M i j * N j i)
  rw [← split₁]
  have p1 : ∑ x ∈ I with i = x, M i x * N x i = M i i * N i i := by
    refine Finset.sum_eq_single_of_mem i ?_ ?_
    · simp only [Finset.mem_filter, and_true]
      exact (Finset.mem_filter_univ i).mpr rfl
    simp only [Finset.mem_filter, ne_eq, mul_eq_zero, and_imp]
    exact fun b a a_1 a_2 ↦ (fun {a b} ↦ or_iff_not_and_not.mpr) fun a ↦ a_2 (id (Eq.symm a_1))
  have p2 : ∑ x ∈ I with i ≠ x, M i x * N x i = 0 := by
    rw [Finset.sum_eq_zero]
    simp only [ne_eq, Finset.mem_filter, and_imp]
    intro j hj himp
    have : j < i ∨ i <= j := by
      exact lt_or_ge j i
    rcases this with h | h
    · have := h1 h
      rw [this]
      simp only [zero_mul]
    have : j = i ∨ i < j := by
      exact Or.symm (Decidable.lt_or_eq_of_le' h)
    rcases this with h | h
    · have := himp h.symm
      contradiction
    rw [h2 h]
    simp
  rw [p1, p2]
  simp only [add_zero]

omit [CharZero k] in
theorem mulBrac {ι : Type*} [Fintype ι] [LinearOrder ι] {M : Matrix ι ι k}
    {N : Matrix ι ι k} (h1 : M.IsUpperTriangular) (h2 : N.IsUpperTriangular) :
    StrictTriangular k (M * N - N * M) := by
  have m1 := mulUp k h1 h2
  have m2 := mulUp k h2 h1
  intro i j hij
  have : i = j ∨ i ≠ j := by
      exact Decidable.eq_or_ne i j
  rcases this with h | h
  · simp only [Matrix.sub_apply]
    rw [h]
    have p1 := mulUpDiag k h1 h2 j
    have p2 := mulUpDiag k h2 h1 j
    rw [p1, p2]
    ring
  have himp : j < i := by
    exact Std.lt_of_le_of_ne hij (id (Ne.symm h))
  have p1 := m1 himp
  have p2 := m2 himp
  have : (M * N - N * M) i j  = (M * N) i j - (N * M) i j := by
    exact Matrix.sub_apply (M * N) (N * M) i j
  rw [this, p1, p2]
  simp only [sub_self]

omit [CharZero k] in
theorem addStri {ι : Type*} [LinearOrder ι] {M : Matrix ι ι k}
    {N : Matrix ι ι k} (h1 : StrictTriangular k M) (h2 : StrictTriangular k N) :
    StrictTriangular k (M + N) := by
  intro i j hij
  simp only [Matrix.add_apply]
  rw [h1 hij, h2 hij]
  simp only [add_zero]

omit [CharZero k] in
theorem smulStri {ι : Type*} [LinearOrder ι] {M : Matrix ι ι k}
    (h1 : StrictTriangular k M) (u : k) :
    StrictTriangular k (u • M) := by
  intro i j hij
  simp only [Matrix.smul_apply]
  rw [h1 hij]
  simp only [smul_eq_mul, mul_zero]

omit [Nontrivial V] [Module.Finite k V] [CharZero k] in
theorem lie_class2 {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [IsSolvable L]
    [LieModule.IsTriangularizable k L V]
    (B : Module.Basis ι k V)
    (h : ∀ (x : L), (LinearMap.toMatrix B B (toEnd k L V x)).IsUpperTriangular)
    :
    ∀ (y : derivedSeries k L 1), StrictTriangular k (LinearMap.toMatrix B B (toEnd k L V y)) := by
  rintro ⟨y, hy⟩
  simp only
  replace hx : y ∈ Submodule.span k {⁅u, v⁆ | (u : L) (v : L)} := by
    rw [← LieAlgebra.coe_derivedSeries_one_eq]
    exact
      (LieSubalgebra.mem_toSubmodule (LieIdeal.toLieSubalgebra k L (derivedSeries k L 1))).mpr hy
  induction hx using Submodule.span_induction with
  | mem u h =>
    simp only [Set.mem_ofPred_eq] at h
    obtain ⟨r, ⟨s,  hr⟩⟩ := h
    rw [← hr]
    rw [LieHom.map_lie (toEnd k L V) r s]
    have help : ⁅(toEnd k L V) r, (toEnd k L V) s⁆ = (toEnd k L V) r * (toEnd k L V) s -
      (toEnd k L V) s * (toEnd k L V) r := by
      exact Ring.lie_def ((toEnd k L V) r) ((toEnd k L V) s)
    rw [help]
    have h11 := h r
    have h12 := h s
    have pen := mulBrac k h11 h12
    have rr : ((LinearMap.toMatrix B B) ((toEnd k L V) r * (toEnd k L V) s -
        (toEnd k L V) s * (toEnd k L V) r)) =
        (LinearMap.toMatrix B B) ((toEnd k L V) r * (toEnd k L V) s) - (LinearMap.toMatrix B B)
        ((toEnd k L V) s * (toEnd k L V) r) := by
      exact
        map_sub (LinearMap.toMatrix B B) ((toEnd k L V) r * (toEnd k L V) s)
          ((toEnd k L V) s * (toEnd k L V) r)
    rw [rr]
    have ss : (LinearMap.toMatrix B B) ((toEnd k L V) r * (toEnd k L V) s) =
        (LinearMap.toMatrix B B) ((toEnd k L V) r) *
        (LinearMap.toMatrix B B) ((toEnd k L V) s) := by
      exact LinearMap.toMatrix_mul B ((toEnd k L V) r) ((toEnd k L V) s)
    rw [ss]
    rw [LinearMap.toMatrix_mul B ((toEnd k L V) s) ((toEnd k L V) r)]
    exact pen
  | zero => simp only [map_zero]
            intro i j h
            exact Matrix.zero_apply i j
  | add u v p s hu hv =>
    have w1 : u ∈ derivedSeries k L 1 := by
       have : derivedSeries k L 1 = Submodule.span k {⁅x, y⁆ | (x : L) (y : L)} := by
         exact coe_derivedSeries_one_eq k L
       simp only [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero] at this
       simp only [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
       rw [← this] at p
       exact (LieSubmodule.mem_toSubmodule ⁅⊤, ⊤⁆).mp p
    have w2 : v ∈ derivedSeries k L 1 := by
       have : derivedSeries k L 1 = Submodule.span k {⁅x, y⁆ | (x : L) (y : L)} := by
         exact coe_derivedSeries_one_eq k L
       simp only [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero] at this
       simp only [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
       rw [← this] at s
       exact (LieSubmodule.mem_toSubmodule ⁅⊤, ⊤⁆).mp s
    have w3 := hu w1
    have w4 := hv w2
    have pen := addStri k w3 w4
    simp only [map_add]
    exact pen
  | smul t u v hu =>
    have w1 : u ∈ derivedSeries k L 1 := by
     have : derivedSeries k L 1 = Submodule.span k {⁅x, y⁆ | (x : L) (y : L)} := by
       exact coe_derivedSeries_one_eq k L
     simp only [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero] at this
     simp only [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
     rw [← this] at v
     exact (LieSubmodule.mem_toSubmodule ⁅⊤, ⊤⁆).mp v
    have w3 := hu w1
    have pen := smulStri k w3 t
    simp only [map_smul]
    exact pen
end

end LieModule
