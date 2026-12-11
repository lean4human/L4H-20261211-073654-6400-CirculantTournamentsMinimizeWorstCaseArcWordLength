import Mathlib

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 3 ≤ n → Odd n →
    let isStrongTournament := fun (T : Fin n → Fin n → Prop) =>
      (∀ u, ¬ T u u) ∧
      (∀ u v, u ≠ v →
        (T u v ∧ ¬ T v u) ∨ (T v u ∧ ¬ T u v)) ∧
      (∀ u v, Relation.ReflTransGen T u v)
    let circulant := fun (u v : Fin n) =>
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ n / 2 ∧ v.val = (u.val + j) % n
    let isWord := fun (T : Fin n → Fin n → Prop) (w : List (Fin n × Fin n)) =>
      w ≠ [] ∧ ∀ e ∈ w, T e.1 e.2
    let evalWord := fun (w : List (Fin n × Fin n)) =>
      w.foldl
        (fun (f : Fin n → Fin n) (e : Fin n × Fin n) (x : Fin n) =>
          if f x = e.1 then e.2 else f x)
        (fun x : Fin n => x)
    let wordBound := fun (T : Fin n → Fin n → Prop) (r k : ℕ) =>
      ∀ f : Fin n → Fin n, (Finset.univ.image f).card = r →
        (∃ w, isWord T w ∧ evalWord w = f) →
        ∃ w, isWord T w ∧ evalWord w = f ∧ w.length ≤ k
    let hasTournamentMinimum := fun (r k : ℕ) =>
      let attainable := fun b : ℕ =>
        ∃ T : Fin n → Fin n → Prop, isStrongTournament T ∧ wordBound T r b
      attainable k ∧ ∀ b : ℕ, attainable b → k ≤ b
    (∀ r : ℕ, 1 ≤ r → r < n →
      ∃ k : ℕ, hasTournamentMinimum r k ∧ wordBound circulant r k ∧
        (∀ b : ℕ, wordBound circulant r b → k ≤ b)) ∧
    hasTournamentMinimum 2 (n + 1) ∧
    (∀ r : ℕ, 3 ≤ r → r ≤ (n + 1) / 2 → hasTournamentMinimum r (n + r))
