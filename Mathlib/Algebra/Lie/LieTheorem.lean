/-
Copyright (c) 2024 Lucas Whitfield. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Whitfield, Johan Commelin
-/
module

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

omit [CharZero k] [Nontrivial V] in
open Module in
theorem exists_complete_invariant_flag
    (h : ∀ N : LieSubmodule k L V, Nontrivial (V ⧸ N) →
      ∃ χ : Module.Dual k L, Nontrivial (weightSpace (V ⧸ N) χ)) :
    ∃ f : Fin (finrank k V + 1) → LieSubmodule k L V,
      (∀ i, finrank k (f i) = i.val) ∧ StrictMono f := by
  suffices ∃ F : Fin (finrank k V + 1) → LieSubmodule k L V, StrictMono F by
    obtain ⟨F, hF⟩ := this
    refine ⟨F, ?_, hF⟩
    let d : Fin (finrank k V + 1) → Fin (finrank k V + 1) :=
      fun i ↦ ⟨finrank k (F i), Nat.lt_succ_of_le (F i).toSubmodule.finrank_le⟩
    have hd : StrictMono d := fun i j hij ↦ Submodule.finrank_lt_finrank_of_lt
      (show (F i).toSubmodule < (F j).toSubmodule from hF hij)
    exact fun i ↦ congrArg Fin.val (congrFun hd.eq_id i)
  induction hn : finrank k V generalizing V with
  | zero =>
    rw [zero_add]
    exact ⟨fun _ ↦ ⊥, Subsingleton.strictMono _⟩
  | succ n ih =>
    have : Nontrivial V := nontrivial_of_finrank_pos (R := k) (hn.symm ▸ Nat.succ_pos n)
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
    obtain ⟨W, _, hW⟩ := exists_le_weightSpace_finrank_eq_one V r
    have hdim : finrank k (V ⧸ W) = n := by
      have hdim : finrank k (V ⧸ W) + finrank k W = finrank k V :=
        W.toSubmodule.finrank_quotient_add_finrank
      omega
    let q := LieSubmodule.Quotient.mk' W
    have hq : Function.Surjective q := LieSubmodule.Quotient.surjective_mk' W
    obtain ⟨F, hF⟩ := ih (V ⧸ W) (by
      intro N hN
      exact weightSpaceOfSurjective ((LieSubmodule.Quotient.mk' N).comp q)
        ((LieSubmodule.Quotient.surjective_mk' N).comp hq)) hdim
    have hpos : ⊥ < W := bot_lt_iff_ne_bot.mpr <|
      (LieSubmodule.nontrivial_iff_ne_bot k L V).mp (nontrivial_of_finrank_pos (R := k) hW.ge)
    refine ⟨Fin.cons ⊥ (LieSubmodule.comap q ∘ F), Fin.strictMono_cons.mpr ⟨?_, ?_⟩⟩
    · exact fun i ↦ hpos.trans_le (W.toSubmodule.le_comap_mkQ (F i).toSubmodule)
    · exact (LieSubmodule.comap_strictMono_of_surjective hq).comp hF

omit [CharZero k] [Nontrivial V] in
open Module Submodule Set in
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
  have htri (x : L) : (LinearMap.toMatrix B B (toEnd k L V x)).IsUpperTriangular := by
    intro i j hij
    rw [LinearMap.toMatrix_apply]
    apply B.mem_flag_iff_repr_eq_zero.mp _ i (Fin.succ_le_castSucc_iff.mpr hij)
    rw [hB]
    exact (F j.succ).lie_mem (by simpa [B] using hv j)
  let e := Fintype.orderIsoFinOfCardEq ι hι
  refine ⟨B.reindex e.toEquiv, fun x i j hij ↦ ?_⟩
  simpa [LinearMap.toMatrix_apply] using htri x (e.symm.strictMono hij)

omit [Nontrivial V] in
open Module in
theorem lie_class_of_card_eq_finrank {ι : Type*} [Fintype ι] [LinearOrder ι]
    [IsSolvable L] [LieModule.IsTriangularizable k L V] (hι : Fintype.card ι = finrank k V) :
    ∃ B : Basis ι k V, ∀ x : L, (LinearMap.toMatrix B B (toEnd k L V x)).IsUpperTriangular := by
  apply exists_basis_isUpperTriangular_of_flag k L V hι
  apply exists_complete_invariant_flag k L V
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

omit [Nontrivial V] in
open Module in
theorem lie_class [IsSolvable L] [LieModule.IsTriangularizable k L V] :
    ∃ B : Basis (Fin (finrank k V)) k V, ∀ x : L,
      (LinearMap.toMatrix B B (toEnd k L V x)).IsUpperTriangular :=
  lie_class_of_card_eq_finrank k L V (Fintype.card_fin _)

omit [CharZero k] [Nontrivial V] in
open Module in
theorem engel_class_of_card_eq_finrank {ι : Type*} [Fintype ι] [LinearOrder ι]
    (h : ∀ x, _root_.IsNilpotent (toEnd k L V x)) (hι : Fintype.card ι = finrank k V) :
    ∃ B : Basis ι k V, ∀ x : L,
      (LinearMap.toMatrix B B (toEnd k L V x)).IsStrictlyUpperTriangular := by
  have : IsNilpotent L V := (isNilpotent_iff_forall' (R := k)).mpr h
  obtain ⟨B, hB⟩ := exists_basis_isUpperTriangular_of_flag k L V hι (by
    apply exists_complete_invariant_flag k L V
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

omit [CharZero k] [Nontrivial V] in
open Module in
theorem engel_class (h : ∀ x, _root_.IsNilpotent (toEnd k L V x)) :
    ∃ B : Basis (Fin (finrank k V)) k V, ∀ x : L,
      (LinearMap.toMatrix B B (toEnd k L V x)).IsStrictlyUpperTriangular :=
  engel_class_of_card_eq_finrank k L V h (Fintype.card_fin _)

end

end LieModule
