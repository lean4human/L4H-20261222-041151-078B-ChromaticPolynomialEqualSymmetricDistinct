import Target
import Mathlib

def ChromaticDistinction.path : SimpleGraph (Fin 4) where
  Adj v w := v.val + 1 = w.val ∨ w.val + 1 = v.val
  symm.symm _ _ h := h.symm
  loopless.irrefl v h := by omega

def ChromaticDistinction.star : SimpleGraph (Fin 4) where
  Adj v w := (v = 1 ∧ w ≠ 1) ∨ (w = 1 ∧ v ≠ 1)
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := by aesop

def ChromaticDistinction.Proper {k : ℕ} (G : SimpleGraph (Fin 4))
    (f : Fin 4 → Fin k) : Prop :=
  ∀ v w, G.Adj v w → f v ≠ f w

theorem ChromaticDistinction.path_iff {k : ℕ} (f : Fin 4 → Fin k) :
    Proper path f ↔ f 0 ≠ f 1 ∧ f 1 ≠ f 2 ∧ f 2 ≠ f 3 := by
  constructor
  · intro h
    exact ⟨h 0 1 (Or.inl rfl), h 1 2 (Or.inl rfl), h 2 3 (Or.inl rfl)⟩
  · rintro ⟨e01, e12, e23⟩ v w edge
    fin_cases v <;> fin_cases w <;> norm_num [path] at edge <;>
      first | exact e01 | exact e01.symm | exact e12 | exact e12.symm |
        exact e23 | exact e23.symm

theorem ChromaticDistinction.star_iff {k : ℕ} (f : Fin 4 → Fin k) :
    Proper star f ↔ f 0 ≠ f 1 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3 := by
  constructor
  · intro h
    exact ⟨h 0 1 (Or.inr ⟨rfl, by decide⟩), h 1 2 (Or.inl ⟨rfl, by decide⟩),
      h 1 3 (Or.inl ⟨rfl, by decide⟩)⟩
  · rintro ⟨e01, e12, e13⟩ v w edge
    fin_cases v <;> fin_cases w <;> norm_num [star] at edge <;>
      first | exact e01 | exact e01.symm | exact e12 | exact e12.symm |
        exact e13 | exact e13.symm

def ChromaticDistinction.switchLast {k : ℕ} (f : Fin 4 → Fin k) (v : Fin 4) : Fin k :=
  if v = 3 then Equiv.swap (f 1) (f 2) (f 3) else f v

theorem ChromaticDistinction.switch_twice {k : ℕ} (f : Fin 4 → Fin k) :
    switchLast (switchLast f) = f := by
  funext v
  by_cases h : v = 3
  · subst v
    simp [switchLast, Equiv.swap_apply_self]
  · simp [switchLast, h]

def ChromaticDistinction.colorEquiv (k : ℕ) :
    {f : Fin 4 → Fin k // Proper path f} ≃ {f : Fin 4 → Fin k // Proper star f} where
  toFun f := ⟨switchLast f.val, by
    obtain ⟨h01, h12, h23⟩ := (path_iff f.val).mp f.property
    apply (star_iff _).mpr
    refine ⟨by simpa [switchLast] using h01, by simpa [switchLast] using h12, ?_⟩
    simpa [switchLast, Equiv.swap_apply_right] using
      (Equiv.swap (f.val 1) (f.val 2)).injective.ne h23⟩
  invFun f := ⟨switchLast f.val, by
    obtain ⟨h01, h12, h13⟩ := (star_iff f.val).mp f.property
    apply (path_iff _).mpr
    refine ⟨by simpa [switchLast] using h01, by simpa [switchLast] using h12, ?_⟩
    simpa [switchLast, Equiv.swap_apply_left] using
      (Equiv.swap (f.val 1) (f.val 2)).injective.ne h13⟩
  left_inv f := Subtype.ext (switch_twice f.val)
  right_inv f := Subtype.ext (switch_twice f.val)

theorem ChromaticDistinction.fiber_card (f : Fin 4 → Fin 2) (i : Fin 2) :
    Nat.card {v : Fin 4 // f v = i} =
      (Finset.univ.filter fun v => f v = i).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

def ChromaticDistinction.profile (i : Fin 2) : ℕ := if i = 0 then 3 else 1

def ChromaticDistinction.starColoring (v : Fin 4) : Fin 2 := if v = 1 then 1 else 0

theorem ChromaticDistinction.path_profile_empty :
    IsEmpty {f : Fin 4 → Fin 2 // Proper path f ∧
      ∀ i, Nat.card {v : Fin 4 // f v = i} = profile i} := by
  constructor
  intro ⟨f, proper, counts⟩
  have impossible : ∀ f : Fin 4 → Fin 2,
      f 0 ≠ f 1 → f 1 ≠ f 2 → f 2 ≠ f 3 →
      (Finset.univ.filter fun v => f v = 0).card ≠ 3 := by decide +kernel
  obtain ⟨h01, h12, h23⟩ := (path_iff f).mp proper
  have count := counts 0
  rw [fiber_card] at count
  exact impossible f h01 h12 h23 count

theorem ChromaticDistinction.star_profile_positive :
    0 < Nat.card {f : Fin 4 → Fin 2 // Proper star f ∧
      ∀ i, Nat.card {v : Fin 4 // f v = i} = profile i} := by
  have proper : Proper star starColoring := (star_iff _).mpr (by decide +kernel)
  have sizes : ∀ i, (Finset.univ.filter fun v => starColoring v = i).card = profile i := by
    decide +kernel
  have inhabitant : Nonempty {f : Fin 4 → Fin 2 // Proper star f ∧
      ∀ i, Nat.card {v : Fin 4 // f v = i} = profile i} :=
    ⟨⟨starColoring, proper, fun i => (fiber_card _ _).trans (sizes i)⟩⟩
  exact @Nat.card_pos _ inhabitant inferInstance

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨4, 4, ChromaticDistinction.path, ChromaticDistinction.star, ?_, ?_⟩
  · intro k
    exact Nat.card_congr (ChromaticDistinction.colorEquiv k)
  · refine ⟨2, ChromaticDistinction.profile, ?_⟩
    change Nat.card {f : Fin 4 → Fin 2 // ChromaticDistinction.Proper ChromaticDistinction.path f ∧
      ∀ i, Nat.card {v : Fin 4 // f v = i} = ChromaticDistinction.profile i} ≠
      Nat.card {f : Fin 4 → Fin 2 // ChromaticDistinction.Proper ChromaticDistinction.star f ∧
        ∀ i, Nat.card {v : Fin 4 // f v = i} = ChromaticDistinction.profile i}
    have empty := Nat.card_eq_zero.mpr (Or.inl ChromaticDistinction.path_profile_empty)
    rw [empty]
    exact ChromaticDistinction.star_profile_positive.ne
