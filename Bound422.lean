import Mathlib

/- Layers (1) and (2): abstract statement and algebra, both compiled.
   No sorry and no added axiom.

Official sources consulted before writing this file:
  * Lean documentation, Learn page: https://lean-lang.org/documentation/
  * Theorem Proving in Lean 4: https://lean-lang.org/theorem_proving_in_lean4/
  * Mathematics in Lean: https://leanprover-community.github.io/mathematics_in_lean/
  * Mathlib 4 API index: https://leanprover-community.github.io/mathlib4_docs/

The concrete instance supplies the matrix a, vector b and prices p. The two
minimum hypotheses are the only facts the proof needs about the 23 million
subsets; their machine-checked proof is a separate layer.

This file is the ABSTRACT statement. It says 422 about the particular assigned
instance only after a separate, not-yet-done step: the generated 52 by 52 data
and the certificate prices must be given as a Problem and proved to satisfy
PriceFacts. That concrete instance step is parked and is NOT claimed here.
-/

namespace AssignCertificate

abbrev Item := Fin 52
abbrev Slot := Fin 10

def scale : Int := 1048576
def claimed5 : Int := 40207670
def claimed6 : Int := 60412859

structure Problem where
  a : Item → Item → Int
  b : Item → Int
  p : Item → Int

def slotSize (k : Slot) : Nat := if k.val < 8 then 5 else 6

def assigned (x : Item → Slot → Bool) (i : Item) : Finset Slot :=
  Finset.univ.filter (fun k => x i k)

def group (x : Item → Slot → Bool) (k : Slot) : Finset Item :=
  Finset.univ.filter (fun i => x i k)

def Feasible (d : Problem) (x : Item → Slot → Bool) (y : Item → ℝ) : Prop :=
  (∀ i : Item, (assigned x i).card = 1) ∧
  (∀ k : Slot, (group x k).card = slotSize k) ∧
  (∀ r : Item, ∀ k : Slot,
    (d.b r : ℝ) ≤ y r + ∑ j ∈ group x k, (d.a r j : ℝ))

def objective (y : Item → ℝ) : ℝ := ∑ r : Item, y r

def groupCost (d : Problem) (S : Finset Item) : Int :=
  ∑ r ∈ S, (d.b r - ∑ j ∈ S, d.a r j)

def reduced (d : Problem) (S : Finset Item) : Int :=
  scale * groupCost d S - ∑ i ∈ S, d.p i

def PriceFacts (d : Problem) : Prop :=
  (∑ i : Item, d.p i = -24) ∧
  (∀ S : Finset Item, S.card = 5 → claimed5 ≤ reduced d S) ∧
  (∀ S : Finset Item, S.card = 6 → claimed6 ≤ reduced d S)


lemma sum_group_eq_sum {α : Type*} [AddCommMonoid α]
    (x : Item → Slot → Bool) (f : Item → α)
    (hpart : ∀ i : Item, (assigned x i).card = 1) :
    (∑ k : Slot, ∑ r ∈ group x k, f r) = ∑ r : Item, f r := by
  calc
    (∑ k : Slot, ∑ r ∈ group x k, f r)
        = ∑ k : Slot, ∑ r : Item, if x r k then f r else 0 := by
            apply Finset.sum_congr rfl
            intro k hk
            simp [group, Finset.sum_filter]
    _ = ∑ r : Item, ∑ k : Slot, if x r k then f r else 0 := by
            rw [Finset.sum_comm]
    _ = ∑ r : Item, f r := by
            apply Finset.sum_congr rfl
            intro r hr
            calc
              (∑ k : Slot, if x r k then f r else 0)
                  = ∑ k ∈ Finset.univ.filter (fun k => x r k), f r := by
                      rw [← Finset.sum_filter]
              _ = f r := by
                      have hcard : (Finset.univ.filter (fun k => x r k)).card = 1 := by
                        simpa [assigned] using hpart r
                      rw [Finset.sum_const]
                      rw [hcard]
                      simp


lemma step1 (d : Problem) (x : Item → Slot → Bool) (y : Item → ℝ)
    (hf : Feasible d x y) :
    ((∑ k : Slot, groupCost d (group x k) : Int) : ℝ) ≤ objective y := by
  have hrows := hf.2.2
  calc
    ((∑ k : Slot, groupCost d (group x k) : Int) : ℝ)
        = ∑ k : Slot, (groupCost d (group x k) : ℝ) := by simp
    _ ≤ ∑ k : Slot, ∑ r ∈ group x k, y r := by
        apply Finset.sum_le_sum
        intro k hk
        have hpoint : ∀ r ∈ group x k,
            ((d.b r - ∑ j ∈ group x k, d.a r j : Int) : ℝ) ≤ y r := by
          intro r hr
          have h := hrows r k
          have hs : ((∑ j ∈ group x k, d.a r j : Int) : ℝ) =
              ∑ j ∈ group x k, (d.a r j : ℝ) := by simp
          push_cast
          exact sub_le_iff_le_add.mpr h
        simpa [groupCost] using (Finset.sum_le_sum hpoint)
    _ = objective y := by
        simpa [objective] using (sum_group_eq_sum x y hf.1)


lemma pricing_identity (d : Problem) (x : Item → Slot → Bool)
    (hpart : ∀ i : Item, (assigned x i).card = 1) :
    scale * (∑ k : Slot, groupCost d (group x k)) =
      (∑ i : Item, d.p i) + ∑ k : Slot, reduced d (group x k) := by
  calc
    scale * (∑ k : Slot, groupCost d (group x k))
        = ∑ k : Slot, scale * groupCost d (group x k) := by
            rw [Finset.mul_sum]
    _ = ∑ k : Slot, ((∑ i ∈ group x k, d.p i) + reduced d (group x k)) := by
            apply Finset.sum_congr rfl
            intro k hk
            simp [reduced]
    _ = (∑ k : Slot, ∑ i ∈ group x k, d.p i) + ∑ k : Slot, reduced d (group x k) := by
            rw [Finset.sum_add_distrib]
    _ = (∑ i : Item, d.p i) + ∑ k : Slot, reduced d (group x k) := by
            rw [sum_group_eq_sum x d.p hpart]


lemma slotSize_cases (k : Slot) : slotSize k = 5 ∨ slotSize k = 6 := by
  unfold slotSize
  by_cases h : k.val < 8 <;> simp [h]

lemma const_sum :
    (∑ k : Slot, if slotSize k = 5 then claimed5 else claimed6) =
      8 * claimed5 + 2 * claimed6 := by
  norm_num [Fin.sum_univ_succ, slotSize, claimed5, claimed6]

lemma price_lower (d : Problem) (x : Item → Slot → Bool)
    (hpart : ∀ i : Item, (assigned x i).card = 1)
    (hslot : ∀ k : Slot, (group x k).card = slotSize k)
    (hp : PriceFacts d) :
    442487054 ≤ scale * (∑ k : Slot, groupCost d (group x k)) := by
  have hredk : ∀ k : Slot,
      (if slotSize k = 5 then claimed5 else claimed6) ≤ reduced d (group x k) := by
    intro k
    by_cases h5 : slotSize k = 5
    · simp [h5]
      exact hp.2.1 (group x k) (by simpa [h5] using hslot k)
    · have h6 : slotSize k = 6 := by
        rcases slotSize_cases k with h | h
        · exact False.elim (h5 h)
        · exact h
      simp [h5]
      exact hp.2.2 (group x k) (by simpa [h6] using hslot k)
  have hredsum : (∑ k : Slot, if slotSize k = 5 then claimed5 else claimed6) ≤
      ∑ k : Slot, reduced d (group x k) := Finset.sum_le_sum (fun k hk => hredk k)
  calc
    442487054 = (∑ i : Item, d.p i) + (8 * claimed5 + 2 * claimed6) := by
        rw [hp.1]
        norm_num [claimed5, claimed6]
    _ ≤ (∑ i : Item, d.p i) + ∑ k : Slot, reduced d (group x k) := by
        linarith [hredsum, const_sum]
    _ = scale * (∑ k : Slot, groupCost d (group x k)) := by
        rw [pricing_identity d x hpart]


theorem bound_422 (d : Problem) (x : Item → Slot → Bool) (y : Item → ℝ)
    (hf : Feasible d x y) (hp : PriceFacts d) : (422 : ℝ) ≤ objective y := by
  let C : Int := ∑ k : Slot, groupCost d (group x k)
  have hlow : 442487054 ≤ scale * C := by
    simpa [C] using price_lower d x hf.1 hf.2.1 hp
  have h421 : (421 : Int) * scale < 442487054 := by
    norm_num [scale]
  have hpos : (0 : Int) < scale := by
    norm_num [scale]
  have hC : (422 : Int) ≤ C := by
    nlinarith
  have hs1 : (C : ℝ) ≤ objective y := by
    simpa [C] using step1 d x y hf
  have hcr : (422 : ℝ) ≤ (C : ℝ) := by
    exact_mod_cast hC
  exact le_trans hcr hs1

#print axioms bound_422

end AssignCertificate
