module

public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Nat.Factorial.Basic
public import VplRecognisable.Defs

/-!
# Core Lemmas and Deterministic VPA Collapse (Theorem 1, Converse, Word Problem, Calibration)
-/

@[expose] public section

namespace VplRecognisable

/-! ## Section 1: Basic `evalWord` and `DVPA.run` Identities -/

lemma foldl_mul_eq {G Alph : Type} [Group G] (π : Alph → G) (x : G) (w : List Alph) :
    w.foldl (fun acc a => acc * π a) x = x * evalWord π w := by
  induction w generalizing x with
  | nil => simp [evalWord]
  | cons a w ih =>
    simp only [List.foldl_cons, evalWord]
    rw [ih (x * π a), ih (1 * π a), one_mul, mul_assoc]

lemma evalWord_nil {G Alph : Type} [Group G] (π : Alph → G) :
    evalWord π [] = 1 := rfl

lemma evalWord_singleton {G Alph : Type} [Group G] (π : Alph → G) (a : Alph) :
    evalWord π [a] = π a := by
  simp [evalWord]

lemma evalWord_append {G Alph : Type} [Group G] (π : Alph → G) (u v : List Alph) :
    evalWord π (u ++ v) = evalWord π u * evalWord π v := by
  change (u ++ v).foldl (fun acc a => acc * π a) 1 =
    u.foldl (fun acc a => acc * π a) 1 * evalWord π v
  rw [List.foldl_append, foldl_mul_eq]

lemma evalWord_replicate {G Alph : Type} [Group G] (π : Alph → G) (k : ℕ) (a : Alph) :
    evalWord π (List.replicate k a) = (π a) ^ k := by
  induction k with
  | zero => simp [evalWord]
  | succ k ih =>
    rw [List.replicate_succ, show a :: List.replicate k a = [a] ++ List.replicate k a from rfl,
      evalWord_append, evalWord_singleton, ih, pow_succ']

lemma dvpa_run_nil {Alph Q Γ : Type} {α : PushdownAlphabet Alph} (D : DVPA α Q Γ)
    (cfg : Q × List Γ) : D.run cfg [] = cfg := rfl

lemma dvpa_run_cons {Alph Q Γ : Type} {α : PushdownAlphabet Alph} (D : DVPA α Q Γ)
    (cfg : Q × List Γ) (a : Alph) (w : List Alph) :
    D.run cfg (a :: w) = D.run (D.step cfg a) w := rfl

lemma dvpa_run_append {Alph Q Γ : Type} {α : PushdownAlphabet Alph} (D : DVPA α Q Γ)
    (cfg : Q × List Γ) (u v : List Alph) :
    D.run cfg (u ++ v) = D.run (D.run cfg u) v := by
  unfold DVPA.run
  exact List.foldl_append

/-! ## Section 2: Lemma 3.1 (Universal Eventual Periodicity on Finite Sets) -/

lemma iterate_add_mul {Q : Type} (f : Q → Q) {q : Q} {a d : ℕ}
    (h : f^[a + d] q = f^[a] q) (j : ℕ) :
    f^[a + j * d] q = f^[a] q := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      f^[a + (j + 1) * d] q = f^[d + (a + j * d)] q := by
        congr 1
        rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, Nat.add_comm (a + j * d) d]
      _ = f^[d] (f^[a + j * d] q) := Function.iterate_add_apply f d (a + j * d) q
      _ = f^[d] (f^[a] q) := by rw [ih]
      _ = f^[a + d] q := by
        rw [← Function.iterate_add_apply, Nat.add_comm]
      _ = f^[a] q := h

lemma finite_endomap_eventually_periodic {Q : Type} [Fintype Q] (f : Q → Q) (q : Q) :
    f^[Fintype.card Q + (Fintype.card Q).factorial] q = f^[Fintype.card Q] q := by
  set N := Fintype.card Q
  have hlt : Fintype.card Q < Fintype.card (Fin (N + 1)) := by
    simp [N]
  obtain ⟨i, j, hij, hval⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (N + 1) => f^[k.val] q) hlt
  have horder : ∃ a b : ℕ, a < b ∧ b ≤ N ∧ f^[a] q = f^[b] q := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt' | hgt'
    · exact ⟨i.val, j.val, hlt', Nat.le_of_lt_succ j.isLt, hval⟩
    · exact ⟨j.val, i.val, hgt', Nat.le_of_lt_succ i.isLt, hval.symm⟩
  rcases horder with ⟨a, b, hab, hbN, heq⟩
  set d := b - a
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hab
  have hd_le : d ≤ N := Nat.le_trans (Nat.sub_le b a) hbN
  have had : a + d = b := Nat.add_sub_of_le (Nat.le_of_lt hab)
  have hstep : f^[a + d] q = f^[a] q := by
    rw [had]; exact heq.symm
  have hdvd : d ∣ N.factorial := Nat.dvd_factorial hd_pos hd_le
  rcases hdvd with ⟨k, hk⟩
  have hper : f^[a + N.factorial] q = f^[a] q := by
    rw [hk, Nat.mul_comm]
    exact iterate_add_mul f hstep k
  have haN : a ≤ N := Nat.le_trans (Nat.le_of_lt hab) hbN
  calc
    f^[N + N.factorial] q = f^[(N - a) + (a + N.factorial)] q := by
      congr 1; omega
    _ = f^[N - a] (f^[a + N.factorial] q) := Function.iterate_add_apply f _ _ q
    _ = f^[N - a] (f^[a] q) := by rw [hper]
    _ = f^[(N - a) + a] q := (Function.iterate_add_apply f _ _ q).symm
    _ = f^[N] q := by congr 1; omega

/-! ## Section 3: Lemma 3.2 (Stack-Height Bound & Flushing by Returns) -/

lemma dvpa_stack_len_le {Alph Q Γ : Type} {α : PushdownAlphabet Alph} (D : DVPA α Q Γ)
    (cfg : Q × List Γ) (u : List Alph) :
    (D.run cfg u).2.length ≤ cfg.2.length + u.length := by
  induction u generalizing cfg with
  | nil => simp [dvpa_run_nil]
  | cons a u ih =>
    rw [dvpa_run_cons]
    have h1 := ih (D.step cfg a)
    have hstep : (D.step cfg a).2.length ≤ cfg.2.length + 1 := by
      rcases cfg with ⟨q, σ⟩
      dsimp only [DVPA.step]
      cases hka : α.kind a with
      | internal => simp
      | call => simp
      | ret =>
        cases σ with
        | nil => simp
        | cons γ σ' => simp; omega
    simp only [List.length_cons]
    omega

lemma dvpa_flush_returns {Alph Q Γ : Type} {α : PushdownAlphabet Alph} (D : DVPA α Q Γ)
    {r : Alph} (hkr : α.kind r = .ret) :
    ∀ (k : ℕ) (cfg : Q × List Γ), cfg.2.length ≤ k →
      (D.run cfg (List.replicate k r)).2 = [] := by
  intro k
  induction k with
  | zero =>
    intro cfg hle
    exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
  | succ k ih =>
    intro cfg hle
    rw [List.replicate_succ, dvpa_run_cons]
    apply ih
    rcases cfg with ⟨q, σ⟩
    dsimp only [DVPA.step]
    rw [hkr]
    cases σ with
    | nil => simp
    | cons γ σ' =>
      simp only [List.length_cons] at hle
      simp only []
      omega

lemma dvpa_run_returns_empty {Alph Q Γ : Type} {α : PushdownAlphabet Alph} (D : DVPA α Q Γ)
    {r : Alph} (hkr : α.kind r = .ret) (m : ℕ) (q : Q) :
    D.run (q, []) (List.replicate m r) = ((fun p => D.stepRetBot p r)^[m] q, []) := by
  induction m generalizing q with
  | zero => simp [dvpa_run_nil]
  | succ m ih =>
    rw [List.replicate_succ, dvpa_run_cons]
    have hstep : D.step (q, []) r = (D.stepRetBot q r, []) := by
      simp [DVPA.step, hkr]
    rw [hstep, ih, Function.iterate_succ_apply]

lemma dvpa_no_ret_state_indep {Alph Q Γ : Type} {α : PushdownAlphabet Alph} (D : DVPA α Q Γ)
    (hnoret : ∀ a : Alph, α.kind a ≠ .ret) (v : List Alph) (q : Q) (σ₁ σ₂ : List Γ) :
    (D.run (q, σ₁) v).1 = (D.run (q, σ₂) v).1 := by
  induction v generalizing q σ₁ σ₂ with
  | nil => rfl
  | cons a v ih =>
    rw [dvpa_run_cons, dvpa_run_cons]
    dsimp only [DVPA.step]
    cases hka : α.kind a with
    | internal => exact ih (D.stepInt q a) σ₁ σ₂
    | call => exact ih (D.stepCall q a).1 ((D.stepCall q a).2 :: σ₁) ((D.stepCall q a).2 :: σ₂)
    | ret => exact (hnoret a hka).elim

lemma dvpa_no_ret_stack_mono {Alph Q Γ : Type} {α : PushdownAlphabet Alph} (D : DVPA α Q Γ)
    (hnoret : ∀ a : Alph, α.kind a ≠ .ret) (v : List Alph) (cfg : Q × List Γ) :
    cfg.2.length ≤ (D.run cfg v).2.length := by
  induction v generalizing cfg with
  | nil => exact le_rfl
  | cons a v ih =>
    rw [dvpa_run_cons]
    have hstep : cfg.2.length ≤ (D.step cfg a).2.length := by
      rcases cfg with ⟨q, σ⟩
      dsimp only [DVPA.step]
      cases hka : α.kind a with
      | internal => exact le_rfl
      | call => exact Nat.le_succ _
      | ret => exact (hnoret a hka).elim
    exact Nat.le_trans hstep (ih (D.step cfg a))

lemma dvpa_only_int_stack_empty {Alph Q Γ : Type} {α : PushdownAlphabet Alph} (D : DVPA α Q Γ)
    (honly : ∀ a : Alph, α.kind a = .internal) (v : List Alph) (q : Q) :
    (D.run (q, []) v).2 = [] := by
  induction v generalizing q with
  | nil => rfl
  | cons a v ih =>
    rw [dvpa_run_cons]
    have hstep : D.step (q, []) a = (D.stepInt q a, []) := by
      simp [DVPA.step, honly a]
    rw [hstep]
    exact ih (D.stepInt q a)

/-! ## Section 4: Lemma 3.3 (Finiteness of Left Translates → Recognisability & `|X|`-State DFA) -/

lemma mul_leftTranslate {G : Type} [Group G] (h g : G) (S : Set G) :
    (fun x => h * x) '' leftTranslate g S = leftTranslate (g * h⁻¹) S := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    change g * h⁻¹ * (h * z) ∈ S
    simpa [leftTranslate, mul_assoc] using hz
  · intro hw
    refine ⟨h⁻¹ * w, ?_, by simp⟩
    change g * (h⁻¹ * w) ∈ S
    simpa [leftTranslate, mul_assoc] using hw

lemma leftTranslate_mul {G : Type} [Group G] (g h : G) (S : Set G) :
    leftTranslate h (leftTranslate g S) = leftTranslate (g * h) S := by
  ext z
  simp [leftTranslate, mul_assoc]

lemma mem_leftTranslates_image {G : Type} [Group G] {S : Set G} (h : G)
    (A : leftTranslates S) :
    (fun x => h * x) '' A.1 ∈ leftTranslates S := by
  rcases A.2 with ⟨g, hg⟩
  refine ⟨g * h⁻¹, ?_⟩
  rw [hg, mul_leftTranslate]

/-- Left action homomorphism `G →* Equiv.Perm (leftTranslates S)`. -/
def leftTranslateAction {G : Type} [Group G] (S : Set G) :
    G →* Equiv.Perm (leftTranslates S) where
  toFun h :=
    { toFun := fun A => ⟨(fun x => h * x) '' A.1, mem_leftTranslates_image h A⟩
      invFun := fun A => ⟨(fun x => h⁻¹ * x) '' A.1, mem_leftTranslates_image h⁻¹ A⟩
      left_inv := fun A => by
        apply Subtype.ext
        ext z
        simp only [Set.mem_image]
        constructor
        · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
          simpa using hx
        · intro hz
          exact ⟨h * z, ⟨z, hz, rfl⟩, by simp⟩
      right_inv := fun A => by
        apply Subtype.ext
        ext z
        simp only [Set.mem_image]
        constructor
        · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
          simpa using hx
        · intro hz
          exact ⟨h⁻¹ * z, ⟨z, hz, rfl⟩, by simp⟩ }
  map_one' := by
    ext A z
    simp
  map_mul' h₁ h₂ := by
    ext A z
    simp only [Equiv.Perm.mul_apply, Equiv.coe_fn_mk, Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨h₂ * x, ⟨x, hx, rfl⟩, by simp [mul_assoc]⟩
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by simp [mul_assoc]⟩

lemma recognisable_of_finite_leftTranslates {G : Type} [Group G] {S : Set G}
    (hfin : (leftTranslates S).Finite) :
    IsRecognisable S := by
  classical
  let : Fintype (leftTranslates S) := hfin.fintype
  refine ⟨Equiv.Perm (leftTranslates S), inferInstance, inferInstance,
    leftTranslateAction S, leftTranslateAction S '' S, ?_⟩
  ext g₂
  simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · intro hg₂
    exact ⟨g₂, hg₂, rfl⟩
  · rintro ⟨g₁, hg₁, hφ⟩
    let A₁ : leftTranslates S := ⟨leftTranslate g₁ S, ⟨g₁, rfl⟩⟩
    have hA : (leftTranslateAction S g₁ A₁).1 = (leftTranslateAction S g₂ A₁).1 :=
      congrArg Subtype.val (congrArg (fun p : Equiv.Perm (leftTranslates S) => p A₁) hφ)
    have hS1 : (leftTranslateAction S g₁ A₁).1 = S := by
      change (fun x => g₁ * x) '' leftTranslate g₁ S = S
      rw [mul_leftTranslate, mul_inv_cancel]
      ext z; simp [leftTranslate]
    have h1 : (1 : G) ∈ A₁.1 := by
      change g₁ * 1 ∈ S
      simpa using hg₁
    have hg2_in : g₂ ∈ (leftTranslateAction S g₂ A₁).1 := ⟨1, h1, by simp⟩
    rw [← hA, hS1] at hg2_in
    exact hg2_in

lemma dfa_of_finite_leftTranslates {G Alph : Type} [Group G] (π : Alph → G) {S : Set G}
    (hfin : (leftTranslates S).Finite) :
    ∃ (Q' : Type) (_ : Fintype Q') (A : DFA Alph Q'),
      Fintype.card Q' = Nat.card (leftTranslates S) ∧
      ∀ w, A.Accepts w ↔ evalWord π w ∈ S := by
  classical
  let : Fintype (leftTranslates S) := hfin.fintype
  let q0 : leftTranslates S := ⟨leftTranslate 1 S, ⟨1, rfl⟩⟩
  let stepFn : leftTranslates S → Alph → leftTranslates S :=
    fun X a => ⟨leftTranslate (π a) X.1, by
      rcases X.2 with ⟨g, hg⟩
      refine ⟨g * π a, ?_⟩
      rw [hg, leftTranslate_mul]⟩
  let A : DFA Alph (leftTranslates S) :=
    { start := q0
      accept := fun X => (1 : G) ∈ X.1
      step := stepFn }
  refine ⟨leftTranslates S, inferInstance, A, (Nat.card_eq_fintype_card).symm, ?_⟩
  have hfold : ∀ (w : List Alph) (g : G) (hg : leftTranslate g S ∈ leftTranslates S),
      (w.foldl A.step ⟨leftTranslate g S, hg⟩).1 = leftTranslate (g * evalWord π w) S := by
    intro w
    induction w with
    | nil =>
      intro g hg
      simp [evalWord]
    | cons a w ih =>
      intro g hg
      simp only [List.foldl_cons]
      have hstep : A.step ⟨leftTranslate g S, hg⟩ a =
          ⟨leftTranslate (g * π a) S, ⟨g * π a, rfl⟩⟩ := by
        apply Subtype.ext
        exact leftTranslate_mul g (π a) S
      rw [hstep, ih (g * π a) ⟨g * π a, rfl⟩]
      congr 1
      rw [show a :: w = [a] ++ w from rfl, evalWord_append, evalWord_singleton, mul_assoc]
  intro w
  change (1 : G) ∈ (w.foldl A.step q0).1 ↔ evalWord π w ∈ S
  rw [hfold w 1 ⟨1, rfl⟩, one_mul]
  simp [leftTranslate]

/-! ## Section 5: Theorem 1 (Deterministic VPA Collapse) -/

lemma leftTranslates_card_le_of_map {G Q : Type} [Group G] [Fintype Q] {S : Set G}
    (φ : G → Q) (hdet : ∀ g₁ g₂ : G, φ g₁ = φ g₂ → leftTranslate g₁ S = leftTranslate g₂ S) :
    (leftTranslates S).Finite ∧ Nat.card (leftTranslates S) ≤ Fintype.card Q := by
  classical
  let pick : leftTranslates S → G := fun A => Classical.choose A.2
  have hpick : ∀ A : leftTranslates S, A.1 = leftTranslate (pick A) S :=
    fun A => Classical.choose_spec A.2
  have hinj : Function.Injective (fun A : leftTranslates S => φ (pick A)) := by
    intro A₁ A₂ h
    apply Subtype.ext
    rw [hpick A₁, hpick A₂]
    exact hdet (pick A₁) (pick A₂) h
  have hfinite : Finite (leftTranslates S) := Finite.of_injective _ hinj
  refine ⟨Set.finite_coe_iff.mp hfinite, ?_⟩
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective _ hinj

theorem dvpa_preimage_leftTranslates_card_le
    {G Alph Q Γ : Type} [Group G] [Fintype Q]
    (α : PushdownAlphabet Alph) (π : Alph → G) (hsurj : Function.Surjective (evalWord π))
    (S : Set G) (D : DVPA α Q Γ)
    (hL : (∀ w, D.Accepts w ↔ evalWord π w ∈ S) ∨
          (∀ w, D.AcceptsEmpty w ↔ evalWord π w ∈ S)) :
    (leftTranslates S).Finite ∧ Nat.card (leftTranslates S) ≤ Fintype.card Q := by
  classical
  -- Helper: unify acceptance predicate across both branches
  let Acc : Q × List Γ → Prop :=
    if ∀ w, D.Accepts w ↔ evalWord π w ∈ S then
      fun cfg => D.accept cfg.1
    else
      fun cfg => D.accept cfg.1 ∧ cfg.2 = []
  have hAcc : ∀ w : List Alph, Acc (D.run (D.start, []) w) ↔ evalWord π w ∈ S := by
    intro w
    dsimp only [Acc]
    split_ifs with h1
    · exact h1 w
    · exact (hL.resolve_left h1) w
  -- Choose a representative word u_g for each g ∈ G
  let rep : G → List Alph := fun g => Classical.choose (hsurj g)
  have hrep : ∀ g : G, evalWord π (rep g) = g := fun g => Classical.choose_spec (hsurj g)
  -- Case split on whether there is a return symbol r ∈ Σ_r
  by_cases hret : ∃ r : Alph, α.kind r = .ret
  · -- Case 2: Σ_r ≠ ∅
    rcases hret with ⟨r, hkr⟩
    set t : G := π r
    set N : ℕ := Fintype.card Q
    set P : ℕ := N.factorial
    have hP_pos : 0 < P := Nat.factorial_pos N
    let f : Q → Q := fun q => D.stepRetBot q r
    have hper : ∀ q : Q, f^[N + P] q = f^[N] q := finite_endomap_eventually_periodic f
    -- Step 2.1: right-periodicity g * y ∈ S ↔ g * t^P * y ∈ S
    have hstepP : ∀ g y : G, g * y ∈ S ↔ g * t ^ P * y ∈ S := by
      intro g y
      set u := rep g
      have hlen : (D.run (D.start, []) u).2.length ≤ u.length := by
        simpa using dvpa_stack_len_le D (D.start, []) u
      have hempty : (D.run (D.start, []) (u ++ List.replicate u.length r)).2 = [] := by
        rw [dvpa_run_append]
        exact dvpa_flush_returns D hkr u.length (D.run (D.start, []) u) hlen
      set q₁ := (D.run (D.start, []) (u ++ List.replicate u.length r)).1
      have hcfg1 : D.run (D.start, []) (u ++ List.replicate u.length r) = (q₁, []) :=
        Prod.ext rfl hempty
      have hcfgN : D.run (D.start, []) (u ++ List.replicate (u.length + N) r) = (f^[N] q₁, []) := by
        rw [List.replicate_add, ← List.append_assoc, dvpa_run_append, hcfg1]
        exact dvpa_run_returns_empty D hkr N q₁
      have hcfgNP :
          D.run (D.start, []) (u ++ List.replicate (u.length + (N + P)) r) = (f^[N + P] q₁, []) := by
        rw [List.replicate_add, ← List.append_assoc, dvpa_run_append, hcfg1]
        exact dvpa_run_returns_empty D hkr (N + P) q₁
      have hsame_cfg :
          D.run (D.start, []) (u ++ List.replicate (u.length + N) r) =
            D.run (D.start, []) (u ++ List.replicate (u.length + (N + P)) r) := by
        rw [hcfgN, hcfgNP, hper q₁]
      set v := rep ((t ^ (u.length + N))⁻¹ * y)
      have hv : evalWord π v = (t ^ (u.length + N))⁻¹ * y := hrep _
      have heval1 : evalWord π (u ++ List.replicate (u.length + N) r ++ v) = g * y := by
        rw [evalWord_append, evalWord_append, hrep g, evalWord_replicate, hv]
        simp [t, mul_assoc]
      have heval2 : evalWord π (u ++ List.replicate (u.length + (N + P)) r ++ v) = g * t ^ P * y := by
        rw [evalWord_append, evalWord_append, hrep g, evalWord_replicate, hv]
        have hpow : t ^ (u.length + (N + P)) * (t ^ (u.length + N))⁻¹ = t ^ P := by
          rw [show u.length + (N + P) = P + (u.length + N) by omega, pow_add,
            mul_inv_cancel_right]
        calc
          g * t ^ (u.length + (N + P)) * ((t ^ (u.length + N))⁻¹ * y)
            = g * (t ^ (u.length + (N + P)) * (t ^ (u.length + N))⁻¹) * y := by
              simp [mul_assoc]
          _ = g * t ^ P * y := by rw [hpow]
      have hrun_eq :
          D.run (D.start, []) (u ++ List.replicate (u.length + N) r ++ v) =
            D.run (D.start, []) (u ++ List.replicate (u.length + (N + P)) r ++ v) := by
        rw [dvpa_run_append D _ (u ++ List.replicate (u.length + N) r) v,
          dvpa_run_append D _ (u ++ List.replicate (u.length + (N + P)) r) v, hsame_cfg]
      rw [← heval1, ← hAcc, hrun_eq, hAcc, heval2]
    have hstepKP : ∀ (k : ℕ) (g z : G), g * z ∈ S ↔ g * t ^ (k * P) * z ∈ S := by
      intro k
      induction k with
      | zero => intro g z; simp
      | succ k ih =>
        intro g z
        rw [ih g z, mul_assoc, hstepP g (t ^ (k * P) * z)]
        have hmul : g * t ^ P * (t ^ (k * P) * z) = g * t ^ ((k + 1) * P) * z := by
          rw [show (k + 1) * P = P + k * P by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm], pow_add]
          simp [mul_assoc]
        rw [hmul]
    -- Step 2.2: flush every u_g by r^{|u_g| * P}
    let flushWord : G → List Alph := fun g => rep g ++ List.replicate ((rep g).length * P) r
    have hflush_empty : ∀ g : G, (D.run (D.start, []) (flushWord g)).2 = [] := by
      intro g
      rw [dvpa_run_append]
      apply dvpa_flush_returns D hkr
      have h1 : (D.run (D.start, []) (rep g)).2.length ≤ (rep g).length := by
        simpa using dvpa_stack_len_le D (D.start, []) (rep g)
      have h2 : (rep g).length ≤ (rep g).length * P := Nat.le_mul_of_pos_right _ hP_pos
      exact Nat.le_trans h1 h2
    let φ : G → Q := fun g => (D.run (D.start, []) (flushWord g)).1
    refine leftTranslates_card_le_of_map φ ?_
    intro g₁ g₂ hφ
    ext z
    have hcfg_eq : D.run (D.start, []) (flushWord g₁) = D.run (D.start, []) (flushWord g₂) :=
      Prod.ext hφ ((hflush_empty g₁).trans (hflush_empty g₂).symm)
    set v := rep z
    have hrun_eq : D.run (D.start, []) (flushWord g₁ ++ v) = D.run (D.start, []) (flushWord g₂ ++ v) := by
      rw [dvpa_run_append D _ (flushWord g₁) v, dvpa_run_append D _ (flushWord g₂) v, hcfg_eq]
    have he1 : evalWord π (flushWord g₁ ++ v) = g₁ * t ^ ((rep g₁).length * P) * z := by
      rw [evalWord_append, evalWord_append, hrep g₁, evalWord_replicate, hrep z]
    have he2 : evalWord π (flushWord g₂ ++ v) = g₂ * t ^ ((rep g₂).length * P) * z := by
      rw [evalWord_append, evalWord_append, hrep g₂, evalWord_replicate, hrep z]
    change g₁ * z ∈ S ↔ g₂ * z ∈ S
    rw [hstepKP (rep g₁).length g₁ z, ← he1, ← hAcc, hrun_eq, hAcc, he2,
      ← hstepKP (rep g₂).length g₂ z]
  · -- Case 1: Σ_r = ∅
    have hnoret : ∀ a : Alph, α.kind a ≠ .ret := fun a ha => hret ⟨a, ha⟩
    rcases hL with hL1 | hL2
    · -- Subcase 1a: final-state acceptance
      let φ : G → Q := fun g => (D.run (D.start, []) (rep g)).1
      refine leftTranslates_card_le_of_map φ ?_
      intro g₁ g₂ hφ
      ext z
      set v := rep z
      have hst : (D.run (D.start, []) (rep g₁ ++ v)).1 = (D.run (D.start, []) (rep g₂ ++ v)).1 := by
        rw [dvpa_run_append, dvpa_run_append]
        have h1 : D.run (D.start, []) (rep g₁) = (φ g₁, (D.run (D.start, []) (rep g₁)).2) := rfl
        have h2 : D.run (D.start, []) (rep g₂) = (φ g₂, (D.run (D.start, []) (rep g₂)).2) := rfl
        rw [h1, h2, hφ]
        exact dvpa_no_ret_state_indep D hnoret v (φ g₂) _ _
      change g₁ * z ∈ S ↔ g₂ * z ∈ S
      rw [← hrep g₁, ← hrep z, ← evalWord_append, ← hL1, DVPA.Accepts, hst, ← DVPA.Accepts,
        hL1, evalWord_append, hrep g₂, hrep z]
    · -- Subcase 1b: empty-stack acceptance with Σ_r = ∅
      by_cases hcall : ∃ c : Alph, α.kind c = .call
      · -- If Σ_c ≠ ∅ and Σ_r = ∅, then S must be empty!
        rcases hcall with ⟨c, hkc⟩
        have hS_empty : S = ∅ := by
          ext s
          simp only [Set.mem_empty_iff_false, iff_false]
          intro hs
          set v := rep ((π c)⁻¹ * s)
          have heval : evalWord π (c :: v) = s := by
            rw [show c :: v = [c] ++ v from rfl, evalWord_append, evalWord_singleton, hrep]
            simp
          have hacc : D.AcceptsEmpty (c :: v) := (hL2 (c :: v)).mpr (by rw [heval]; exact hs)
          have hnil : (D.run (D.start, []) (c :: v)).2 = [] := hacc.2
          have hlen1 : 1 ≤ (D.step (D.start, []) c).2.length := by
            simp [DVPA.step, hkc]
          have hlen2 : (D.step (D.start, []) c).2.length ≤ (D.run (D.start, []) (c :: v)).2.length := by
            rw [dvpa_run_cons]
            exact dvpa_no_ret_stack_mono D hnoret v (D.step (D.start, []) c)
          rw [hnil] at hlen2
          simp only [List.length_nil] at hlen2
          omega
        refine leftTranslates_card_le_of_map (fun _ : G => D.start) ?_
        intro g₁ g₂ _
        ext z
        simp [leftTranslate, hS_empty]
      · -- Every letter is internal, so stack is always empty
        have honly : ∀ a : Alph, α.kind a = .internal := by
          intro a
          cases hka : α.kind a with
          | internal => rfl
          | call => exact (hcall ⟨a, hka⟩).elim
          | ret => exact (hret ⟨a, hka⟩).elim
        let φ : G → Q := fun g => (D.run (D.start, []) (rep g)).1
        refine leftTranslates_card_le_of_map φ ?_
        intro g₁ g₂ hφ
        ext z
        set v := rep z
        have hst : (D.run (D.start, []) (rep g₁ ++ v)).1 = (D.run (D.start, []) (rep g₂ ++ v)).1 := by
          rw [dvpa_run_append, dvpa_run_append]
          have h1 : D.run (D.start, []) (rep g₁) = (φ g₁, (D.run (D.start, []) (rep g₁)).2) := rfl
          have h2 : D.run (D.start, []) (rep g₂) = (φ g₂, (D.run (D.start, []) (rep g₂)).2) := rfl
          rw [h1, h2, hφ]
          exact dvpa_no_ret_state_indep D hnoret v (φ g₂) _ _
        have he1 : (D.run (D.start, []) (rep g₁ ++ v)).2 = [] :=
          dvpa_only_int_stack_empty D honly (rep g₁ ++ v) D.start
        have he2 : (D.run (D.start, []) (rep g₂ ++ v)).2 = [] :=
          dvpa_only_int_stack_empty D honly (rep g₂ ++ v) D.start
        have hacc_eq : D.AcceptsEmpty (rep g₁ ++ v) ↔ D.AcceptsEmpty (rep g₂ ++ v) := by
          simp only [DVPA.AcceptsEmpty, hst, he1, he2]
        change g₁ * z ∈ S ↔ g₂ * z ∈ S
        rw [← hrep g₁, ← hrep z, ← evalWord_append, ← hL2, hacc_eq, hL2,
          evalWord_append, hrep g₂, hrep z]

theorem dvpa_preimage_recognisable_and_dfa
    {G Alph Q Γ : Type} [Group G] [Fintype Q]
    (α : PushdownAlphabet Alph) (π : Alph → G) (hsurj : Function.Surjective (evalWord π))
    (S : Set G) (D : DVPA α Q Γ)
    (hL : (∀ w, D.Accepts w ↔ evalWord π w ∈ S) ∨
          (∀ w, D.AcceptsEmpty w ↔ evalWord π w ∈ S)) :
    IsRecognisable S ∧
      ∃ (Q' : Type) (_ : Fintype Q') (A : DFA Alph Q'),
        Fintype.card Q' ≤ Fintype.card Q ∧
        ∀ w, A.Accepts w ↔ evalWord π w ∈ S := by
  obtain ⟨hfin, hcard⟩ := dvpa_preimage_leftTranslates_card_le α π hsurj S D hL
  refine ⟨recognisable_of_finite_leftTranslates hfin, ?_⟩
  obtain ⟨Q', hFQ', A, hQ'card, hA⟩ := dfa_of_finite_leftTranslates π hfin
  exact ⟨Q', hFQ', A, hQ'card.le.trans hcard, hA⟩

/-! ## Section 6: Converse, Word Problem Bound, and Cyclic Calibration Witness -/

theorem recognisable_preimage_dvpa
    {G Alph : Type} [Group G]
    (α : PushdownAlphabet Alph) (π : Alph → G) (S : Set G)
    (hrec : IsRecognisable S) :
    ∃ (Q : Type) (_ : Fintype Q) (D : DVPA α Q Unit),
      ∀ w, D.Accepts w ↔ evalWord π w ∈ S := by
  rcases hrec with ⟨H, _, hFH, φ, T, rfl⟩
  let D : DVPA α H Unit :=
    { start := 1
      accept := fun h => h ∈ T
      stepInt := fun h a => h * φ (π a)
      stepCall := fun h a => (h * φ (π a), ())
      stepRet := fun h a _ => h * φ (π a)
      stepRetBot := fun h a => h * φ (π a) }
  have hrun : ∀ (w : List Alph) (h : H) (σ : List Unit),
      (D.run (h, σ) w).1 = h * φ (evalWord π w) := by
    intro w
    induction w with
    | nil =>
      intro h σ
      simp [dvpa_run_nil, evalWord]
    | cons a w ih =>
      intro h σ
      rw [dvpa_run_cons]
      have hst : (D.step (h, σ) a).1 = h * φ (π a) := by
        dsimp only [DVPA.step]
        cases α.kind a with
        | internal => rfl
        | call => rfl
        | ret => cases σ <;> rfl
      have hpair : D.step (h, σ) a = (h * φ (π a), (D.step (h, σ) a).2) :=
        Prod.ext hst rfl
      rw [hpair, ih (h * φ (π a)) _, show a :: w = [a] ++ w from rfl, evalWord_append,
        evalWord_singleton, map_mul, mul_assoc]
  refine ⟨H, hFH, D, fun w => ?_⟩
  change (D.run (1, []) w).1 ∈ T ↔ evalWord π w ∈ φ ⁻¹' T
  rw [hrun w 1 [], one_mul]
  rfl

theorem word_problem_vpl_card_le
    {G Alph Q Γ : Type} [Group G] [Fintype Q]
    (α : PushdownAlphabet Alph) (π : Alph → G) (hsurj : Function.Surjective (evalWord π))
    (D : DVPA α Q Γ)
    (hL : (∀ w, D.Accepts w ↔ evalWord π w = 1) ∨
          (∀ w, D.AcceptsEmpty w ↔ evalWord π w = 1)) :
    Finite G ∧ Nat.card G ≤ Fintype.card Q := by
  have hL' : (∀ w, D.Accepts w ↔ evalWord π w ∈ ({1} : Set G)) ∨
      (∀ w, D.AcceptsEmpty w ↔ evalWord π w ∈ ({1} : Set G)) := by
    simpa only [Set.mem_singleton_iff] using hL
  obtain ⟨hfin, hcard⟩ := dvpa_preimage_leftTranslates_card_le α π hsurj {1} D hL'
  let f : G → leftTranslates ({1} : Set G) := fun g => ⟨leftTranslate g {1}, ⟨g, rfl⟩⟩
  have hinj : Function.Injective f := by
    intro g₁ g₂ h
    have hmem : g₁⁻¹ ∈ leftTranslate g₁ ({1} : Set G) := by
      simp [leftTranslate]
    have hEq : leftTranslate g₁ ({1} : Set G) = leftTranslate g₂ ({1} : Set G) :=
      congrArg Subtype.val h
    rw [hEq] at hmem
    change g₂ * g₁⁻¹ = 1 at hmem
    exact (eq_of_mul_inv_eq_one hmem).symm
  have hFinT : Finite (leftTranslates ({1} : Set G)) := Set.finite_coe_iff.mpr hfin
  have hFinG : Finite G := Finite.of_injective f hinj
  exact ⟨hFinG, (Nat.card_le_card_of_injective f hinj).trans hcard⟩

theorem zmod_sharpness_calibration (k : ℕ) [NeZero k] :
    ∃ (Alph : Type) (α : PushdownAlphabet Alph) (π : Alph → Multiplicative (ZMod k))
      (D : DVPA α (ZMod k) Unit),
      (∃ c : Alph, α.kind c = .call) ∧
      (∃ r : Alph, α.kind r = .ret) ∧
      Function.Surjective (evalWord π) ∧
      Nat.card (Multiplicative (ZMod k)) = Fintype.card (ZMod k) ∧
      Fintype.card (ZMod k) = k ∧
      ∀ w, D.Accepts w ↔ evalWord π w = 1 := by
  let α : PushdownAlphabet Bool :=
    { kind := fun b => if b then .call else .ret }
  let π : Bool → Multiplicative (ZMod k) :=
    fun b => if b then Multiplicative.ofAdd (1 : ZMod k) else Multiplicative.ofAdd (-1 : ZMod k)
  let D : DVPA α (ZMod k) Unit :=
    { start := 0
      accept := fun x => x = 0
      stepInt := fun x b => x + Multiplicative.toAdd (π b)
      stepCall := fun x b => (x + Multiplicative.toAdd (π b), ())
      stepRet := fun x b _ => x + Multiplicative.toAdd (π b)
      stepRetBot := fun x b => x + Multiplicative.toAdd (π b) }
  have hrun : ∀ (w : List Bool) (x : ZMod k) (σ : List Unit),
      (D.run (x, σ) w).1 = x + Multiplicative.toAdd (evalWord π w) := by
    intro w
    induction w with
    | nil =>
      intro x σ
      simp [dvpa_run_nil, evalWord]
    | cons b w ih =>
      intro x σ
      rw [dvpa_run_cons]
      have hst : (D.step (x, σ) b).1 = x + Multiplicative.toAdd (π b) := by
        dsimp only [DVPA.step]
        cases α.kind b with
        | internal => rfl
        | call => rfl
        | ret => cases σ <;> rfl
      have hpair : D.step (x, σ) b = (x + Multiplicative.toAdd (π b), (D.step (x, σ) b).2) :=
        Prod.ext hst rfl
      rw [hpair, ih (x + Multiplicative.toAdd (π b)) _, show b :: w = [b] ++ w from rfl,
        evalWord_append, evalWord_singleton, toAdd_mul, add_assoc]
  have hsurj : Function.Surjective (evalWord π) := by
    intro g
    refine ⟨List.replicate (Multiplicative.toAdd g).val true, ?_⟩
    rw [evalWord_replicate]
    apply Multiplicative.toAdd.injective
    simp only [π, ↓reduceIte, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  refine ⟨Bool, α, π, D, ⟨true, rfl⟩, ⟨false, rfl⟩, hsurj, ?_, ZMod.card k, ?_⟩
  · rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card]
  · intro w
    simp only [DVPA.Accepts, hrun w 0 [], zero_add, D]
    constructor
    · intro h
      apply Multiplicative.toAdd.injective
      simpa using h
    · intro h
      rw [h]
      rfl

end VplRecognisable
