import Mathlib

-- note.tex, Sections 1 and 4. Two terminals and the interior vertices of three paths.
abbrev ThetaVertex (lengths : Fin 3 → ℕ) :=
  Fin 2 ⊕ (Σ i : Fin 3, Fin (lengths i - 1))

-- note.tex, Section 4. Adjacency consists precisely of the edges along the three paths.
def thetaGraph (lengths : Fin 3 → ℕ) : SimpleGraph (ThetaVertex lengths) :=
  SimpleGraph.fromRel fun x y =>
    match x, y with
    | .inl u, .inl v => u = 0 ∧ v = 1 ∧ ∃ i, lengths i = 1
    | .inl u, .inr ⟨_, j⟩ => u = 0 ∧ j.val = 0
    | .inr ⟨i, j⟩, .inl v => v = 1 ∧ j.val + 1 = lengths i - 1
    | .inr ⟨i, j⟩, .inr ⟨i', j'⟩ => i = i' ∧ j.val + 1 = j'.val

-- note.tex, Section 4. The three path lengths in order.
abbrev thetaLengths (a b c : ℕ) : Fin 3 → ℕ :=
  ![a, b, c]

-- note.tex, Sections 1 and 3. M_e = D - e A.
noncomputable def spectralMatrix {V : Type} [Fintype V]
    (G : SimpleGraph V) (e : ℝ) : Matrix V V ℝ := by
  classical
  exact G.degMatrix ℝ - e • G.adjMatrix ℝ

-- note.tex, Section 3. Algebraic eigenvalue multiplicity for the real symmetric matrices.
noncomputable def eigenMultiplicity {V : Type} [Fintype V]
    (G : SimpleGraph V) (e eigenvalue : ℝ) : ℕ := by
  classical
  exact (spectralMatrix G e).charpoly.rootMultiplicity eigenvalue

def wishpool_target_prop : Prop :=
  ∀ a b c : ℕ, 1 ≤ a → a ≤ b → b ≤ c → 2 ≤ b →
    ∀ e : ℝ, (e = 1 ∨ e = -1) →
      ∀ eigenvalue : ℝ, eigenMultiplicity (thetaGraph (thetaLengths a b c)) e eigenvalue ≤ 2
