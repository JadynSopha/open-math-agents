import Aggregate

/- Explicit statement using just Fin, inverse maps and exact rational arithmetic.
   No Sun-defined predicates occur in the conclusion. -/
theorem reciprocalSquarePermutation :
    ∀ n : Nat, 7 < n →
      ∃ f g : Fin n → Fin n,
        (∀ i, g (f i) = i) ∧ (∀ j, f (g j) = j) ∧
        let v := fun i : Nat => if h : i < n then (f ⟨i,h⟩).val + 1 else 0
        v 0 < v (n-1) ∧
        ((List.range (n-1)).map fun i =>
          (1 : Rat) / ((v i : Rat)^2 - (v (i+1) : Rat)^2)).sum = 0 := by
  intro n hn
  obtain ⟨f,inj,surj,ord,hz⟩ := allIndexed n hn
  let g := fun j => Classical.choose (surj j)
  have right (j : Fin n) : f (g j) = j := Classical.choose_spec (surj j)
  exact ⟨f, g, fun i => inj _ _ (right (f i)), right, ord, hz⟩
#print axioms reciprocalSquarePermutation
