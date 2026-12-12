import Target

theorem theta_spectral_bound {V : Type} [Fintype V] (G : SimpleGraph V) (e μ : ℝ)
    (a b : V) (h : ∀ x : V → ℝ, (spectralMatrix G e).mulVec x = μ • x →
      x a = 0 → x b = 0 → x = 0) : eigenMultiplicity G e μ ≤ 2 := by
  classical
  let A := spectralMatrix G e
  let T := A.toEuclideanLin
  have hA : A.IsHermitian := by
    unfold A spectralMatrix
    exact (G.isHermitian_degMatrix ℝ).sub ((G.isHermitian_adjMatrix ℝ).smul (show IsSelfAdjoint e from rfl))
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hc : T.charpoly = A.charpoly := by
    unfold T
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin]
  change A.charpoly.rootMultiplicity μ ≤ 2
  rw [← hc, ← LinearMap.finrank_maxGenEigenspace_eq, hT.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace]
  let F : (Module.End.eigenspace T μ) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun x => (x.val a, x.val b)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hinj : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro x hx
    have heig := Module.End.mem_eigenspace_iff.mp x.property
    have hx0 := h x.val (congrArg WithLp.ofLp heig) (congrArg Prod.fst hx) (congrArg Prod.snd hx)
    exact Subtype.ext (WithLp.ofLp_injective 2 hx0)
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

-- Position zero is the left terminal. The path reaches the right one at its length.
def thetaPos (d : Fin 3 → ℕ) (i : Fin 3) : ℕ → ThetaVertex d
  | 0 => .inl 0
  | n + 1 => if h : n < d i - 1 then .inr ⟨i, ⟨n,h⟩⟩ else .inl 1

theorem thetaPos_left {d : Fin 3 → ℕ} {i : Fin 3} {n : ℕ} :
    thetaPos d i n = .inl 0 ↔ n = 0 := by
  cases n with
  | zero => simp [thetaPos]
  | succ n => simp [thetaPos]; split <;> simp

theorem thetaPos_right {d : Fin 3 → ℕ} {i : Fin 3} {n : ℕ} (hi : 1 ≤ d i) :
    thetaPos d i n = .inl 1 ↔ d i ≤ n := by
  cases n with
  | zero => simp [thetaPos]; omega
  | succ n => rw [thetaPos]; split <;> simp <;> omega

theorem thetaPos_mid {d : Fin 3 → ℕ} {i k : Fin 3} {n : ℕ} {j : Fin (d k - 1)} :
    thetaPos d i n = .inr ⟨k,j⟩ ↔ i = k ∧ n = j.val + 1 := by
  cases n with
  | zero => simp [thetaPos]
  | succ n =>
    rw [thetaPos]
    split
    · constructor
      · intro h
        obtain ⟨rfl, hj⟩ := Sigma.mk.inj (Sum.inr.inj h)
        exact ⟨rfl, congrArg Nat.succ (congrArg Fin.val (eq_of_heq hj))⟩
      · rintro ⟨rfl, h⟩
        have := Nat.succ.inj h
        subst n
        rfl
    · simp only [reduceCtorEq, false_iff, not_and]
      rintro rfl
      omega

theorem theta_adj_left {d : Fin 3 → ℕ} (hd : ∀ i, 1 ≤ d i) (w : ThetaVertex d) :
    (thetaGraph d).Adj (.inl 0) w ↔ ∃ i, thetaPos d i 1 = w := by
  rcases w with v | ⟨k,j⟩
  · fin_cases v
    · simp [thetaPos_left]
    · simp [thetaGraph, thetaPos_right (hd _)]
      exact exists_congr fun i => by have := hd i; omega
  · simp [thetaGraph, thetaPos_mid]

theorem theta_adj_right {d : Fin 3 → ℕ} (hd : ∀ i, 1 ≤ d i) (w : ThetaVertex d) :
    (thetaGraph d).Adj (.inl 1) w ↔ ∃ i, thetaPos d i (d i - 1) = w := by
  rcases w with v | ⟨k,j⟩
  · fin_cases v
    · simp [thetaGraph, thetaPos_left]
      exact exists_congr fun i => by have := hd i; omega
    · simp [thetaPos_right (hd _)]
      intro i
      have := hd i
      omega
  · simp [thetaGraph, thetaPos_mid, eq_comm]

theorem theta_adj_mid {d : Fin 3 → ℕ} (i : Fin 3) (j : Fin (d i - 1)) (w : ThetaVertex d) :
    (thetaGraph d).Adj (.inr ⟨i,j⟩) w ↔
      thetaPos d i j.val = w ∨ thetaPos d i (j.val + 2) = w := by
  have hi : 1 ≤ d i := by have := j.isLt; omega
  rcases w with v | ⟨k,m⟩
  · fin_cases v
    · simp [thetaGraph, thetaPos_left]
    · simp [thetaGraph, thetaPos_right hi]
      omega
  · rw [thetaGraph, SimpleGraph.fromRel_adj, thetaPos_mid, thetaPos_mid]
    by_cases hik : i = k
    · subst k
      simp [Fin.ext_iff]
      omega
    · simp [hik, Ne.symm hik]

theorem thetaPos_pair {d : Fin 3 → ℕ} (i : Fin 3) (j : Fin (d i - 1)) :
    thetaPos d i j.val ≠ thetaPos d i (j.val + 2) := by
  intro h
  have hi : 1 ≤ d i := by have := j.isLt; omega
  cases hw : thetaPos d i j.val with
  | inl v =>
    have hw' := h.symm.trans hw
    fin_cases v
    · simp [thetaPos_left] at hw'
    · simp [thetaPos_right hi] at hw
      omega
  | inr v =>
    obtain ⟨k,m⟩ := v
    have hw' := h.symm.trans hw
    rw [thetaPos_mid] at hw hw'
    omega

theorem theta_neighbor_inj {d : Fin 3 → ℕ} (hd : ∀ i, 1 ≤ d i)
    (hu : ∀ i, d i = 1 → i = 0) (p : Fin 3 → ℕ)
    (hp : ∀ i, p i = 1 ∨ p i = d i - 1) :
    Function.Injective (fun i => thetaPos d i (p i)) := by
  intro i k h
  change thetaPos d i (p i) = thetaPos d k (p k) at h
  have hi := hd i
  have hk := hd k
  have pi := hp i
  have pk := hp k
  cases hw : thetaPos d i (p i) with
  | inl v =>
    have hw' := h.symm.trans hw
    fin_cases v
    · simp [thetaPos_left] at hw hw'
      exact (hu i (by omega)).trans (hu k (by omega)).symm
    · simp [thetaPos_right hi] at hw
      simp [thetaPos_right hk] at hw'
      exact (hu i (by omega)).trans (hu k (by omega)).symm
  | inr v =>
    obtain ⟨r,j⟩ := v
    have hw' := h.symm.trans hw
    rw [thetaPos_mid] at hw hw'
    exact hw.1.trans hw'.1.symm

theorem theta_row {V : Type} [Fintype V] {G : SimpleGraph V} {e μ : ℝ}
    (he : e = 1 ∨ e = -1) {x : V → ℝ} (hx : (spectralMatrix G e).mulVec x = μ • x)
    (v : V) (N : Finset V) (hN : ∀ w, G.Adj v w ↔ w ∈ N) :
    ∑ w ∈ N, x w = e * ((N.card : ℝ) - μ) * x v := by
  classical
  have hn : G.neighborFinset v = N := by
    ext w
    exact (G.mem_neighborFinset v w).trans (hN w)
  have hv := congrFun hx v
  rw [spectralMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, SimpleGraph.degMatrix_mulVec_apply,
    SimpleGraph.adjMatrix_mulVec_apply, ← G.card_neighborFinset_eq_degree, hn] at hv
  rcases he with rfl | rfl <;> linarith

theorem theta_terminal {V : Type} [Fintype V] {G : SimpleGraph V} {e μ : ℝ}
    (he : e = 1 ∨ e = -1) {x : V → ℝ} (hx : (spectralMatrix G e).mulVec x = μ • x)
    (v : V) (f : Fin 3 → V) (hf : Function.Injective f)
    (hadj : ∀ w, G.Adj v w ↔ ∃ i, f i = w) :
    ∑ i, x (f i) = (e * (2 - μ) + e) * x v := by
  classical
  have h := theta_row he hx v (Finset.univ.image f) (by simpa using hadj)
  rw [Finset.card_image_of_injective _ hf, Finset.sum_image hf.injOn, Finset.card_univ,
    Fintype.card_fin] at h
  rw [h]
  push_cast
  ring

theorem theta_recur {d : Fin 3 → ℕ} {e μ : ℝ} (he : e = 1 ∨ e = -1)
    {x : ThetaVertex d → ℝ} (hx : (spectralMatrix (thetaGraph d) e).mulVec x = μ • x)
    (i : Fin 3) (n : ℕ) (hn : n < d i - 1) :
    x (thetaPos d i (n+2)) =
      e * (2 - μ) * x (thetaPos d i (n+1)) - x (thetaPos d i n) := by
  classical
  let j : Fin (d i - 1) := ⟨n,hn⟩
  have hp : thetaPos d i (n+1) = .inr ⟨i,j⟩ := thetaPos_mid.mpr ⟨rfl,rfl⟩
  have h := theta_row he hx (.inr ⟨i,j⟩) {thetaPos d i n, thetaPos d i (n+2)}
    (fun w => by rw [theta_adj_mid]; simp [eq_comm, j])
  have hne : thetaPos d i n ≠ thetaPos d i (n+2) := thetaPos_pair i j
  rw [Finset.sum_pair hne, Finset.card_pair hne, ← hp] at h
  push_cast at h
  exact eq_sub_of_add_eq' h

noncomputable def thetaQ (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => t * thetaQ t (n+1) - thetaQ t n

theorem thetaQ_step (t : ℝ) (n : ℕ) :
    thetaQ t (n+2) = t * thetaQ t (n+1) - thetaQ t n := by rw [thetaQ]

theorem theta_transfer {d : Fin 3 → ℕ} {e μ : ℝ} (he : e = 1 ∨ e = -1)
    {x : ThetaVertex d → ℝ} (hx : (spectralMatrix (thetaGraph d) e).mulVec x = μ • x)
    (i : Fin 3) (n : ℕ) (hn : n < d i) :
    let t := e * (2 - μ)
    let U := x (.inl 0)
    let s := x (thetaPos d i 1)
    x (thetaPos d i n) = thetaQ t (n+1) * U + thetaQ t n * (s - t * U) ∧
    x (thetaPos d i (n+1)) = thetaQ t (n+1) * s - thetaQ t n * U := by
  dsimp only
  induction n with
  | zero => simp [thetaQ, thetaPos]
  | succ n ih =>
    obtain ⟨h₀,h₁⟩ := ih (by omega)
    constructor
    · rw [h₁, thetaQ_step]
      ring
    · rw [theta_recur he hx i n (by omega), h₁, h₀, thetaQ_step]
      ring

theorem thetaQ_prev {t : ℝ} (n : ℕ) (h : thetaQ t (n+1) = 0) : thetaQ t n ≠ 0 := by
  induction n with
  | zero => simp [thetaQ] at h
  | succ n ih =>
    intro hn
    rw [thetaQ, hn, mul_zero, zero_sub, neg_eq_zero] at h
    exact ih hn h

theorem thetaQ_boundary {e : ℝ} (he : e = 1 ∨ e = -1) (n : ℕ) :
    thetaQ (2*e) (n+1) = (n+1 : ℝ) * e^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [thetaQ]
  | one => norm_num [thetaQ]
  | more n h₀ h₁ =>
    rw [thetaQ_step _ (n+1), h₁, h₀, pow_succ e (n+1), pow_succ e n]
    push_cast
    rcases he with rfl | rfl <;> ring

-- If all paths are singular, a nonzero left value makes their preceding
-- coefficients agree. Both terminal equations would then force t = 2e.
theorem theta_all_singular {t e U V : ℝ} {r s : Fin 3 → ℝ} (ht : t ≠ 2*e)
    (hr : r 0 ≠ 0) (hv : ∀ i, V = -(r i * U)) (hl : ∑ i, s i = (t+e) * U)
    (hw : ∑ i, r i * (s i - t*U) = (t+e) * V) : U = 0 := by
  by_contra hu
  have hc (i : Fin 3) : r i = r 0 :=
    mul_right_cancel₀ hu (neg_injective ((hv i).symm.trans (hv 0)))
  rw [Fin.sum_univ_three] at hl hw
  rw [hc 1, hc 2, hv 0] at hw
  have hh : r 0 * U * (t - 2*e) = 0 := by
    linear_combination r 0 * hl - hw
  exact (mul_ne_zero (mul_ne_zero hr hu) (sub_ne_zero.mpr ht)) hh

theorem thetaQ_exclude {t e : ℝ} (he : e = 1 ∨ e = -1) (n : ℕ)
    (h : thetaQ t (n+1) = 0) : t ≠ 2*e := by
  rintro rfl
  rw [thetaQ_boundary he] at h
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have he' : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  exact mul_ne_zero hn (pow_ne_zero n he') h

theorem theta_eq_zero {d : Fin 3 → ℕ} {e μ : ℝ} (he : e = 1 ∨ e = -1)
    {x : ThetaVertex d → ℝ} (hx : (spectralMatrix (thetaGraph d) e).mulVec x = μ • x)
    (hu : x (.inl 0) = 0) (hv : x (.inl 1) = 0)
    (hs : ∀ i, x (thetaPos d i 1) = 0) : x = 0 := by
  funext w
  rcases w with v | ⟨i,j⟩
  · fin_cases v
    · exact hu
    · exact hv
  · have h := (theta_transfer he hx i j.val (by omega)).2
    rw [thetaPos_mid.mpr (show i = i ∧ j.val + 1 = j.val + 1 from ⟨rfl,rfl⟩), hs, hu] at h
    simpa using h

theorem theta_two_zeros (s : Fin 3 → ℝ) (i : Fin 3)
    (hi : s i = 0) (hj : s (if i = 0 then 1 else 0) = 0)
    (hs : ∑ k, s k = 0) : ∀ k, s k = 0 := by
  rw [Fin.sum_univ_three] at hs
  intro k
  fin_cases i <;> fin_cases k <;> norm_num at hi hj ⊢ <;> linarith

-- Pick two coordinates whose simultaneous vanishing forces all initial data to vanish.
theorem theta_coordinates {W : Type} (u v : W) (f : Fin 3 → W) (p r : Fin 3 → ℝ) (t e : ℝ)
    (hr : p 0 = 0 → r 0 ≠ 0) (ht : p 0 = 0 → t ≠ 2*e) :
    ∃ a b : W, ∀ x : W → ℝ,
      (∀ i, x v = p i * x (f i) - r i * x u) →
      (∑ i, x (f i) = (t+e) * x u) →
      (∑ i, (p i * x u + r i * (x (f i) - t*x u)) = (t+e) * x v) →
      x a = 0 → x b = 0 → x u = 0 ∧ x v = 0 ∧ ∀ i, x (f i) = 0 := by
  by_cases h : ∃ k, p k = 0
  · obtain ⟨k,hk⟩ := h
    by_cases hall : ∀ i, p i = 0
    · refine ⟨f 0, f 1, ?_⟩
      intro x hv hl hw h₀ h₁
      simp only [hall, zero_mul, zero_sub, zero_add] at hv hw
      have hu := theta_all_singular (s := fun i => x (f i)) (ht (hall 0)) (hr (hall 0)) hv hl hw
      refine ⟨hu, by simpa [hu] using hv 0, ?_⟩
      exact theta_two_zeros (fun i => x (f i)) 0 h₀ h₁ (by simpa [hu] using hl)
    · obtain ⟨i,hi⟩ := not_forall.mp hall
      refine ⟨u, f (if i = 0 then 1 else 0), ?_⟩
      intro x hv hl _ hu hj
      have hv0 : x v = 0 := by simpa [hk, hu] using hv k
      have hi0 : x (f i) = 0 := by
        have hm : p i * x (f i) = 0 := by simpa [hv0, hu] using (hv i).symm
        exact (mul_eq_zero.mp hm).resolve_left hi
      exact ⟨hu, hv0, theta_two_zeros (fun j => x (f j)) i hi0 hj (by simpa [hu] using hl)⟩
  · refine ⟨u, v, ?_⟩
    intro x hv _ _ hu hv0
    refine ⟨hu, hv0, fun i => ?_⟩
    have hm : p i * x (f i) = 0 := by simpa [hv0, hu] using (hv i).symm
    exact (mul_eq_zero.mp hm).resolve_left (fun hi => h ⟨i,hi⟩)

theorem theta_bound {d : Fin 3 → ℕ} (hd : ∀ i, 1 ≤ d i) (hu : ∀ i, d i = 1 → i = 0)
    {e : ℝ} (he : e = 1 ∨ e = -1) (μ : ℝ) :
    eigenMultiplicity (thetaGraph d) e μ ≤ 2 := by
  let t := e * (2 - μ)
  let p := fun i => thetaQ t (d i - 1 + 1)
  let r := fun i => thetaQ t (d i - 1)
  let f := fun i => thetaPos d i 1
  let g := fun i => thetaPos d i (d i - 1)
  obtain ⟨a,b,hab⟩ := theta_coordinates (.inl 0) (.inl 1) f p r t e
    (thetaQ_prev _) (thetaQ_exclude he _)
  apply theta_spectral_bound _ _ _ a b
  intro x hx ha hb
  have hL : ∑ i, x (f i) = (t+e) * x (.inl 0) :=
    theta_terminal he hx _ f (theta_neighbor_inj hd hu (fun _ => 1) (fun _ => .inl rfl))
      (theta_adj_left hd)
  have hR : ∑ i, x (g i) = (t+e) * x (.inl 1) :=
    theta_terminal he hx _ g (theta_neighbor_inj hd hu (fun i => d i - 1) (fun _ => .inr rfl))
      (theta_adj_right hd)
  have hpath (i : Fin 3) :
      x (g i) = p i * x (.inl 0) + r i * (x (f i) - t*x (.inl 0)) ∧
      x (.inl 1) = p i * x (f i) - r i * x (.inl 0) := by
    have hi := hd i
    have h := theta_transfer he hx i (d i - 1) (by omega)
    have hv : thetaPos d i (d i - 1 + 1) = .inl 1 := (thetaPos_right hi).mpr (by omega)
    dsimp only at h
    rw [hv] at h
    exact h
  simp_rw [fun i => (hpath i).1] at hR
  obtain ⟨h₀,h₁,hs⟩ := hab x (fun i => (hpath i).2) hL hR ha hb
  exact theta_eq_zero he hx h₀ h₁ hs

theorem wishpool_solution : wishpool_target_prop := by
  intro a b c ha _ hbc hb e he μ
  apply theta_bound _ _ he μ
  · intro i
    fin_cases i <;> simp [thetaLengths] <;> omega
  · intro i
    fin_cases i <;> simp [thetaLengths] <;> omega
