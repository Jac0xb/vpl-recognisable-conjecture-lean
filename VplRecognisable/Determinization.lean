module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import VplRecognisable.Core

/-!
# Complete From-Scratch Alur–Madhusudan Determinization (Theorem 2) and Conjecture 1
-/

@[expose] public section

namespace VplRecognisable

section Determinization

open Classical

variable {Alph Q Γ : Type} {α : PushdownAlphabet Alph}

/-- Relative step of an NVPA that never pops the bottom-of-stack marker `⊥`. -/
inductive RelStep (N : NVPA α Q Γ) : Q × List Γ → Alph → Q × List Γ → Prop
  | internal {q q' : Q} {σ : List Γ} {a : Alph}
      (hk : α.kind a = .internal) (h : N.stepInt q a q') :
      RelStep N (q, σ) a (q', σ)
  | call {q q' : Q} {σ : List Γ} {a : Alph} {γ : Γ}
      (hk : α.kind a = .call) (h : N.stepCall q a q' γ) :
      RelStep N (q, σ) a (q', γ :: σ)
  | ret {q q' : Q} {γ : Γ} {σ : List Γ} {a : Alph}
      (hk : α.kind a = .ret) (h : N.stepRet q a γ q') :
      RelStep N (q, γ :: σ) a (q', σ)

/-- Multi-step relative run of an NVPA (never reads `⊥`). -/
inductive RelRun (N : NVPA α Q Γ) : Q × List Γ → List Alph → Q × List Γ → Prop
  | nil (cfg : Q × List Γ) : RelRun N cfg [] cfg
  | cons {c₁ c₂ c₃ : Q × List Γ} {a : Alph} {w : List Alph}
      (hs : RelStep N c₁ a c₂) (hr : RelRun N c₂ w c₃) :
      RelRun N c₁ (a :: w) c₃

lemma nvpa_run_trans {N : NVPA α Q Γ} {c₁ c₂ c₃ : Q × List Γ} {u v : List Alph}
    (h1 : N.Run c₁ u c₂) (h2 : N.Run c₂ v c₃) : N.Run c₁ (u ++ v) c₃ := by
  induction h1 with
  | nil => exact h2
  | cons hs _ ih => exact NVPA.Run.cons hs (ih h2)

lemma nvpa_run_append_iff {N : NVPA α Q Γ} {c₁ c₃ : Q × List Γ} {u v : List Alph} :
    N.Run c₁ (u ++ v) c₃ ↔ ∃ c₂, N.Run c₁ u c₂ ∧ N.Run c₂ v c₃ := by
  constructor
  · intro h
    induction u generalizing c₁ with
    | nil => exact ⟨c₁, NVPA.Run.nil c₁, h⟩
    | cons a u ih =>
      cases h with
      | cons hs hr =>
        obtain ⟨c₂, h1, h2⟩ := ih hr
        exact ⟨c₂, NVPA.Run.cons hs h1, h2⟩
  · rintro ⟨c₂, h1, h2⟩
    exact nvpa_run_trans h1 h2

lemma nvpa_run_singleton_iff {N : NVPA α Q Γ} {c₁ c₂ : Q × List Γ} {a : Alph} :
    N.Run c₁ [a] c₂ ↔ N.Step c₁ a c₂ := by
  constructor
  · intro h
    cases h with
    | cons hs hr =>
      cases hr
      exact hs
  · intro hs
    exact NVPA.Run.cons hs (NVPA.Run.nil c₂)

lemma relRun_trans {N : NVPA α Q Γ} {c₁ c₂ c₃ : Q × List Γ} {u v : List Alph}
    (h1 : RelRun N c₁ u c₂) (h2 : RelRun N c₂ v c₃) : RelRun N c₁ (u ++ v) c₃ := by
  induction h1 with
  | nil => exact h2
  | cons hs _ ih => exact RelRun.cons hs (ih h2)

lemma relStep_append_stack {N : NVPA α Q Γ} {q₁ q₂ : Q} {σ₁ σ₂ : List Γ} {a : Alph}
    (hs : RelStep N (q₁, σ₁) a (q₂, σ₂)) (τ : List Γ) :
    RelStep N (q₁, σ₁ ++ τ) a (q₂, σ₂ ++ τ) := by
  cases hs with
  | internal hk h => exact RelStep.internal hk h
  | call hk h => exact RelStep.call hk h
  | ret hk h => exact RelStep.ret hk h

lemma relStep_to_nvpaStep {N : NVPA α Q Γ} {c₁ c₂ : Q × List Γ} {a : Alph}
    (hs : RelStep N c₁ a c₂) : N.Step c₁ a c₂ := by
  cases hs with
  | internal hk h =>
    dsimp only [NVPA.Step]
    rw [hk]
    exact ⟨h, rfl⟩
  | @call _ _ _ _ γ hk h =>
    dsimp only [NVPA.Step]
    rw [hk]
    exact ⟨γ, h, rfl⟩
  | ret hk h =>
    dsimp only [NVPA.Step]
    rw [hk]
    exact ⟨h, rfl⟩

lemma relRun_lift_stack {N : NVPA α Q Γ} {c₁ c₂ : Q × List Γ} {w : List Alph}
    (hr : RelRun N c₁ w c₂) (τ : List Γ) :
    RelRun N (c₁.1, c₁.2 ++ τ) w (c₂.1, c₂.2 ++ τ) := by
  induction hr with
  | nil c => exact RelRun.nil (c.1, c.2 ++ τ)
  | @cons d₁ d₂ d₃ _ _ hs _ ih =>
    rcases d₁ with ⟨p₁, s₁⟩
    rcases d₂ with ⟨p₂, s₂⟩
    rcases d₃ with ⟨p₃, s₃⟩
    exact RelRun.cons (relStep_append_stack hs τ) ih

lemma relRun_to_nvpaRun {N : NVPA α Q Γ} {c₁ c₂ : Q × List Γ} {w : List Alph}
    (hr : RelRun N c₁ w c₂) : N.Run c₁ w c₂ := by
  induction hr with
  | nil c => exact NVPA.Run.nil c
  | cons hs _ ih => exact NVPA.Run.cons (relStep_to_nvpaStep hs) ih

lemma relRun_append_stack {N : NVPA α Q Γ} {q₁ q₂ : Q} {σ₁ σ₂ : List Γ} {w : List Alph}
    (hr : RelRun N (q₁, σ₁) w (q₂, σ₂)) (τ : List Γ) :
    N.Run (q₁, σ₁ ++ τ) w (q₂, σ₂ ++ τ) :=
  relRun_to_nvpaRun (relRun_lift_stack hr τ)

/-- `Balanced N w`: every run of `N` on `w` starting from any stack `τ` returns to the
exact same stack `τ` and factors as a bottom-independent `RelRun` from `[]` to `[]`. -/
def Balanced (N : NVPA α Q Γ) (w : List Alph) : Prop :=
  ∀ (q₁ q₂ : Q) (τ σ' : List Γ), N.Run (q₁, τ) w (q₂, σ') →
    σ' = τ ∧ RelRun N (q₁, []) w (q₂, [])

lemma balanced_nil (N : NVPA α Q Γ) : Balanced N [] := by
  intro q₁ q₂ τ σ' h
  cases h
  exact ⟨rfl, RelRun.nil (q₁, [])⟩

lemma balanced_append_internal {N : NVPA α Q Γ} {w : List Alph} {a : Alph}
    (hb : Balanced N w) (hka : α.kind a = .internal) :
    Balanced N (w ++ [a]) := by
  intro q₁ q₃ τ σ' h
  obtain ⟨⟨q₂, σ₂⟩, h1, h2⟩ := nvpa_run_append_iff.mp h
  obtain ⟨rfl, hrel⟩ := hb q₁ q₂ τ σ₂ h1
  have hs := nvpa_run_singleton_iff.mp h2
  dsimp only [NVPA.Step] at hs
  rw [hka] at hs
  refine ⟨hs.2, relRun_trans hrel (RelRun.cons (RelStep.internal hka hs.1) (RelRun.nil _))⟩

lemma balanced_call_mid_ret {N : NVPA α Q Γ} {w₁ w₂ : List Alph} {c r : Alph}
    (hb₁ : Balanced N w₁) (hb₂ : Balanced N w₂)
    (hkc : α.kind c = .call) (hkr : α.kind r = .ret) :
    Balanced N (w₁ ++ c :: w₂ ++ [r]) := by
  intro q₁ q₅ τ σ' h
  rw [show w₁ ++ c :: w₂ ++ [r] = w₁ ++ ([c] ++ w₂ ++ [r]) by simp [List.append_assoc]] at h
  obtain ⟨⟨q₂, σ₂⟩, h1, hrest1⟩ := nvpa_run_append_iff.mp h
  obtain ⟨hσ2, hrel1⟩ := hb₁ q₁ q₂ τ σ₂ h1
  rw [hσ2] at hrest1
  rw [List.append_assoc] at hrest1
  obtain ⟨⟨q₃, σ₃⟩, hc_run, hrest2⟩ := nvpa_run_append_iff.mp hrest1
  have hc_step := nvpa_run_singleton_iff.mp hc_run
  dsimp only [NVPA.Step] at hc_step
  rw [hkc] at hc_step
  rcases hc_step with ⟨γ, hcall, rfl⟩
  obtain ⟨⟨q₄, σ₄⟩, hmid, hr_run⟩ := nvpa_run_append_iff.mp hrest2
  obtain ⟨rfl, hrel2⟩ := hb₂ q₃ q₄ (γ :: τ) σ₄ hmid
  have hr_step := nvpa_run_singleton_iff.mp hr_run
  dsimp only [NVPA.Step] at hr_step
  rw [hkr] at hr_step
  rcases hr_step with ⟨hret, hσ'⟩
  refine ⟨hσ', ?_⟩
  have hmid_lift : RelRun N (q₃, [γ]) w₂ (q₄, [γ]) := relRun_lift_stack hrel2 [γ]
  have htail : RelRun N (q₂, []) (c :: w₂ ++ [r]) (q₅, []) := by
    exact RelRun.cons (RelStep.call hkc hcall)
      (relRun_trans hmid_lift (RelRun.cons (RelStep.ret hkr hret) (RelRun.nil _)))
  rw [show w₁ ++ c :: w₂ ++ [r] = w₁ ++ (c :: w₂ ++ [r]) by simp [List.append_assoc]]
  exact relRun_trans hrel1 htail

/-- Alur–Madhusudan deterministic state type `(Q × Q → Bool) × (Q → Bool)`. -/
abbrev DetQ (Q : Type) : Type := (Q × Q → Bool) × (Q → Bool)

/-- Alur–Madhusudan deterministic stack alphabet `(S_prev, R_prev, c)`. -/
abbrev DetΓ (Alph Q : Type) : Type := (Q × Q → Bool) × (Q → Bool) × Alph

/-- Explicit Alur–Madhusudan determinization of an NVPA `N`. -/
noncomputable def determinize (N : NVPA α Q Γ) : DVPA α (DetQ Q) (DetΓ Alph Q) where
  start := (fun p => decide (p.1 = p.2), fun q => decide (N.start q))
  accept := fun sr => ∃ q, sr.2 q = true ∧ N.accept q
  stepInt := fun sr a =>
    (fun p => decide (∃ q₂, sr.1 (p.1, q₂) = true ∧ N.stepInt q₂ a p.2),
     fun q' => decide (∃ q, sr.2 q = true ∧ N.stepInt q a q'))
  stepCall := fun sr c =>
    ((fun p => decide (p.1 = p.2),
      fun q' => decide (∃ q γ, sr.2 q = true ∧ N.stepCall q c q' γ)),
     (sr.1, sr.2, c))
  stepRetBot := fun sr r =>
    (fun p => decide (∃ q₂, sr.1 (p.1, q₂) = true ∧ N.stepRetBot q₂ r p.2),
     fun q' => decide (∃ q, sr.2 q = true ∧ N.stepRetBot q r q'))
  stepRet := fun sr r top =>
    let U : Q → Q → Prop := fun p p' =>
      ∃ q₁ q₂ γ, N.stepCall p top.2.2 q₁ γ ∧ sr.1 (q₁, q₂) = true ∧ N.stepRet q₂ r γ p'
    (fun pp => decide (∃ p, top.1 (pp.1, p) = true ∧ U p pp.2),
     fun p' => decide (∃ p, top.2.1 p = true ∧ U p p'))

/-- Inductive stack-factorization invariant relating `determinize N` to `N.Run`. -/
inductive StackInv (N : NVPA α Q Γ) : List Alph → DetQ Q → List (DetΓ Alph Q) → Prop
  | base {w : List Alph} {S : Q × Q → Bool} {R : Q → Bool}
      (h0 : ∀ q₁ q₂ σ', N.Run (q₁, []) w (q₂, σ') → σ' = [])
      (hR : ∀ q, R q = true ↔ ∃ q₀ σ, N.start q₀ ∧ N.Run (q₀, []) w (q, σ)) :
      StackInv N w (S, R) []
  | push {w_prev w_top : List Alph} {c : Alph}
      {S_prev S_top : Q × Q → Bool} {R_prev R_top : Q → Bool}
      {st : List (DetΓ Alph Q)}
      (hprev : StackInv N w_prev (S_prev, R_prev) st)
      (hkc : α.kind c = .call)
      (hbal : Balanced N w_top)
      (hS : ∀ q₁ q₂, S_top (q₁, q₂) = true ↔ RelRun N (q₁, []) w_top (q₂, []))
      (hR : ∀ q, R_top q = true ↔
        ∃ q₀ σ, N.start q₀ ∧ N.Run (q₀, []) (w_prev ++ c :: w_top) (q, σ)) :
      StackInv N (w_prev ++ c :: w_top) (S_top, R_top) ((S_prev, R_prev, c) :: st)

lemma stackInv_R {N : NVPA α Q Γ} {w : List Alph} {sr : DetQ Q} {st : List (DetΓ Alph Q)}
    (h : StackInv N w sr st) (q : Q) :
    sr.2 q = true ↔ ∃ q₀ σ, N.start q₀ ∧ N.Run (q₀, []) w (q, σ) := by
  cases h with
  | base _ hR => exact hR q
  | push _ _ _ _ hR => exact hR q

lemma stackInv_height_eq {N : NVPA α Q Γ} {w : List Alph} {sr : DetQ Q} {st : List (DetΓ Alph Q)}
    (h : StackInv N w sr st) :
    ∀ q₀ q σ, N.Run (q₀, []) w (q, σ) → σ.length = st.length := by
  induction h with
  | base h0 _ =>
    intro q₀ q σ hrun
    rw [h0 q₀ q σ hrun]
    rfl
  | @push w_prev w_top c _ _ _ _ _ hprev hkc hbal _ _ ih =>
    intro q₀ q σ hrun
    rw [show w_prev ++ c :: w_top = w_prev ++ ([c] ++ w_top) by simp] at hrun
    obtain ⟨⟨q₁, σ₁⟩, h1, hrest⟩ := nvpa_run_append_iff.mp hrun
    have hlen1 := ih q₀ q₁ σ₁ h1
    obtain ⟨⟨q₂, σ₂⟩, hc_run, hmid⟩ := nvpa_run_append_iff.mp hrest
    have hc_step := nvpa_run_singleton_iff.mp hc_run
    dsimp only [NVPA.Step] at hc_step
    rw [hkc] at hc_step
    rcases hc_step with ⟨γ, _, rfl⟩
    obtain ⟨rfl, _⟩ := hbal q₂ q (γ :: σ₁) σ hmid
    simp [hlen1]

lemma stackInv_step {N : NVPA α Q Γ} {w : List Alph} {sr : DetQ Q} {st : List (DetΓ Alph Q)}
    (h : StackInv N w sr st) (a : Alph) :
    StackInv N (w ++ [a]) ((determinize N).step (sr, st) a).1
      ((determinize N).step (sr, st) a).2 := by
  dsimp only [DVPA.step]
  cases hka : α.kind a with
  | internal =>
    simp only []
    cases h with
    | base h0 hR =>
      refine StackInv.base ?_ ?_
      · intro q₁ q₃ σ' hrun
        obtain ⟨⟨q₂, σ₂⟩, h1, h2⟩ := nvpa_run_append_iff.mp hrun
        have hσ2 := h0 q₁ q₂ σ₂ h1
        subst hσ2
        have hs := nvpa_run_singleton_iff.mp h2
        dsimp only [NVPA.Step] at hs
        rw [hka] at hs
        exact hs.2
      · intro q'
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨q, hq, hstep⟩
          obtain ⟨q₀, σ, hstart, hrun⟩ := (hR q).mp hq
          refine ⟨q₀, σ, hstart, nvpa_run_trans hrun (nvpa_run_singleton_iff.mpr ?_)⟩
          dsimp only [NVPA.Step]
          rw [hka]
          exact ⟨hstep, rfl⟩
        · rintro ⟨q₀, σ, hstart, hrun⟩
          obtain ⟨⟨q, σ₂⟩, h1, h2⟩ := nvpa_run_append_iff.mp hrun
          have hs := nvpa_run_singleton_iff.mp h2
          dsimp only [NVPA.Step] at hs
          rw [hka] at hs
          exact ⟨q, (hR q).mpr ⟨q₀, σ₂, hstart, h1⟩, hs.1⟩
    | push hprev hkc hbal hS hR =>
      rename_i w_prev w_top c S_prev S_top R_prev R_top st'
      rw [show (w_prev ++ c :: w_top) ++ [a] = w_prev ++ c :: (w_top ++ [a]) by simp [List.append_assoc]]
      refine StackInv.push hprev hkc (balanced_append_internal hbal hka) ?_ ?_
      · intro q₁ q₃
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨q₂, h12, h23⟩
          exact relRun_trans ((hS q₁ q₂).mp h12)
            (RelRun.cons (RelStep.internal hka h23) (RelRun.nil _))
        · intro hrel
          have hrun := relRun_append_stack hrel []
          simp only [List.nil_append] at hrun
          obtain ⟨⟨q₂, σ₂⟩, h1, h2⟩ := nvpa_run_append_iff.mp hrun
          obtain ⟨rfl, hrel1⟩ := hbal q₁ q₂ [] σ₂ h1
          have hs := nvpa_run_singleton_iff.mp h2
          dsimp only [NVPA.Step] at hs
          rw [hka] at hs
          exact ⟨q₂, (hS q₁ q₂).mpr hrel1, hs.1⟩
      · intro q'
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨q, hq, hstep⟩
          obtain ⟨q₀, σ, hstart, hrun⟩ := (hR q).mp hq
          rw [show w_prev ++ c :: (w_top ++ [a]) = (w_prev ++ c :: w_top) ++ [a] by simp [List.append_assoc]]
          refine ⟨q₀, σ, hstart, nvpa_run_trans hrun (nvpa_run_singleton_iff.mpr ?_)⟩
          dsimp only [NVPA.Step]
          rw [hka]
          exact ⟨hstep, rfl⟩
        · rintro ⟨q₀, σ, hstart, hrun⟩
          rw [show w_prev ++ c :: (w_top ++ [a]) = (w_prev ++ c :: w_top) ++ [a] by simp [List.append_assoc]] at hrun
          obtain ⟨⟨q, σ₂⟩, h1, h2⟩ := nvpa_run_append_iff.mp hrun
          have hs := nvpa_run_singleton_iff.mp h2
          dsimp only [NVPA.Step] at hs
          rw [hka] at hs
          exact ⟨q, (hR q).mpr ⟨q₀, σ₂, hstart, h1⟩, hs.1⟩
  | call =>
    dsimp only []
    have hR := stackInv_R h
    rcases sr with ⟨S, R⟩
    dsimp only [determinize]
    rw [show w ++ [a] = w ++ a :: [] from rfl]
    refine StackInv.push h hka (balanced_nil N) ?_ ?_
    · intro q₁ q₂
      simp only [decide_eq_true_eq]
      constructor
      · rintro rfl; exact RelRun.nil _
      · intro hr; cases hr; rfl
    · intro q'
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨q, γ, hq, hcall⟩
        obtain ⟨q₀, σ, hstart, hrun⟩ := (hR q).mp hq
        refine ⟨q₀, γ :: σ, hstart, nvpa_run_trans hrun (nvpa_run_singleton_iff.mpr ?_)⟩
        dsimp only [NVPA.Step]
        rw [hka]
        exact ⟨γ, hcall, rfl⟩
      · rintro ⟨q₀, σ', hstart, hrun⟩
        rw [show w ++ a :: [] = w ++ [a] from rfl] at hrun
        obtain ⟨⟨q, σ⟩, h1, h2⟩ := nvpa_run_append_iff.mp hrun
        have hs := nvpa_run_singleton_iff.mp h2
        dsimp only [NVPA.Step] at hs
        rw [hka] at hs
        rcases hs with ⟨γ, hcall, _⟩
        exact ⟨q, γ, (hR q).mpr ⟨q₀, σ, hstart, h1⟩, hcall⟩
  | ret =>
    cases h with
    | base h0 hR =>
      simp only []
      refine StackInv.base ?_ ?_
      · intro q₁ q₃ σ' hrun
        obtain ⟨⟨q₂, σ₂⟩, h1, h2⟩ := nvpa_run_append_iff.mp hrun
        have hσ2 := h0 q₁ q₂ σ₂ h1
        subst hσ2
        have hs := nvpa_run_singleton_iff.mp h2
        dsimp only [NVPA.Step] at hs
        rw [hka] at hs
        exact hs.2
      · intro q'
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨q, hq, hstep⟩
          obtain ⟨q₀, σ, hstart, hrun⟩ := (hR q).mp hq
          have hσ : σ = [] := h0 q₀ q σ hrun
          subst hσ
          refine ⟨q₀, [], hstart, nvpa_run_trans hrun (nvpa_run_singleton_iff.mpr ?_)⟩
          dsimp only [NVPA.Step]
          rw [hka]
          exact ⟨hstep, rfl⟩
        · rintro ⟨q₀, σ', hstart, hrun⟩
          obtain ⟨⟨q, σ₂⟩, h1, h2⟩ := nvpa_run_append_iff.mp hrun
          have hσ2 : σ₂ = [] := h0 q₀ q σ₂ h1
          subst hσ2
          have hs := nvpa_run_singleton_iff.mp h2
          dsimp only [NVPA.Step] at hs
          rw [hka] at hs
          exact ⟨q, (hR q).mpr ⟨q₀, [], hstart, h1⟩, hs.1⟩
    | push hprev hkc hbal hS hR =>
      rename_i w_prev w_top c S_prev S_top R_prev R_top st'
      simp only []
      have hbal_seg : Balanced N (c :: w_top ++ [a]) := by
        simpa using balanced_call_mid_ret (balanced_nil N) hbal hkc hka
      have hU_iff : ∀ p p',
          (∃ q₁ q₂ γ, N.stepCall p c q₁ γ ∧ S_top (q₁, q₂) = true ∧ N.stepRet q₂ a γ p') ↔
            RelRun N (p, []) (c :: w_top ++ [a]) (p', []) := by
        intro p p'
        constructor
        · rintro ⟨q₁, q₂, γ, hcall, h12, hret⟩
          have hrel := (hS q₁ q₂).mp h12
          have hmid_lift : RelRun N (q₁, [γ]) w_top (q₂, [γ]) := relRun_lift_stack hrel [γ]
          exact RelRun.cons (RelStep.call hkc hcall)
            (relRun_trans hmid_lift (RelRun.cons (RelStep.ret hka hret) (RelRun.nil _)))
        · intro hrel
          have hrun := relRun_append_stack hrel []
          simp only [List.nil_append] at hrun
          rw [show c :: w_top ++ [a] = [c] ++ (w_top ++ [a]) by simp] at hrun
          obtain ⟨⟨q₁, σ₁⟩, hc_run, hrest⟩ := nvpa_run_append_iff.mp hrun
          have hc_step := nvpa_run_singleton_iff.mp hc_run
          dsimp only [NVPA.Step] at hc_step
          rw [hkc] at hc_step
          rcases hc_step with ⟨γ, hcall, rfl⟩
          obtain ⟨⟨q₂, σ₂⟩, hmid, hr_run⟩ := nvpa_run_append_iff.mp hrest
          obtain ⟨rfl, hrel_mid⟩ := hbal q₁ q₂ [γ] σ₂ hmid
          have hr_step := nvpa_run_singleton_iff.mp hr_run
          dsimp only [NVPA.Step] at hr_step
          rw [hka] at hr_step
          exact ⟨q₁, q₂, γ, hcall, (hS q₁ q₂).mpr hrel_mid, hr_step.1⟩
      have hR_new : ∀ p',
          ((determinize N).stepRet (S_top, R_top) a (S_prev, R_prev, c)).2 p' = true ↔
            ∃ q₀ σ, N.start q₀ ∧ N.Run (q₀, []) ((w_prev ++ c :: w_top) ++ [a]) (p', σ) := by
        intro p'
        simp only [determinize, decide_eq_true_eq]
        rw [show (w_prev ++ c :: w_top) ++ [a] = w_prev ++ (c :: w_top ++ [a]) by simp [List.append_assoc]]
        constructor
        · rintro ⟨p, hp, hU⟩
          obtain ⟨q₀, σ, hstart, hrun1⟩ := (stackInv_R hprev p).mp hp
          have hrel := (hU_iff p p').mp hU
          have hrun2 := relRun_append_stack hrel σ
          simp only [List.nil_append] at hrun2
          exact ⟨q₀, σ, hstart, nvpa_run_trans hrun1 hrun2⟩
        · rintro ⟨q₀, σ', hstart, hrun⟩
          obtain ⟨⟨p, σ⟩, h1, h2⟩ := nvpa_run_append_iff.mp hrun
          obtain ⟨_, hrel⟩ := hbal_seg p p' σ σ' h2
          exact ⟨p, (stackInv_R hprev p).mpr ⟨q₀, σ, hstart, h1⟩, (hU_iff p p').mpr hrel⟩
      cases hprev with
      | base h0_prev hR_prev =>
        refine StackInv.base ?_ hR_new
        intro q₁ q₃ σ' hrun
        rw [show (w_prev ++ c :: w_top) ++ [a] = w_prev ++ (c :: w_top ++ [a]) by simp [List.append_assoc]] at hrun
        obtain ⟨⟨q₂, σ₂⟩, h1, h2⟩ := nvpa_run_append_iff.mp hrun
        have hσ2 := h0_prev q₁ q₂ σ₂ h1
        subst hσ2
        exact (hbal_seg q₂ q₃ [] σ' h2).1
      | push hprev2 hkc2 hbal2 hS2 hR2 =>
        rename_i w_prev2 w_top2 c2 S_prev2 R_prev2 st2
        have hcat : ((w_prev2 ++ c2 :: w_top2) ++ c :: w_top) ++ [a] =
            w_prev2 ++ c2 :: (w_top2 ++ c :: w_top ++ [a]) := by
          simp [List.append_assoc]
        rw [hcat]
        refine StackInv.push hprev2 hkc2 (balanced_call_mid_ret hbal2 hbal hkc hka) ?_ ?_
        · intro p₀ p'
          simp only [decide_eq_true_eq]
          constructor
          · rintro ⟨p, hp, hU⟩
            rw [show w_top2 ++ c :: w_top ++ [a] = w_top2 ++ (c :: w_top ++ [a]) by simp [List.append_assoc]]
            exact relRun_trans ((hS2 p₀ p).mp hp) ((hU_iff p p').mp hU)
          · intro hrel
            have hrun := relRun_append_stack hrel []
            simp only [List.nil_append] at hrun
            rw [show w_top2 ++ c :: w_top ++ [a] = w_top2 ++ (c :: w_top ++ [a]) by simp [List.append_assoc]] at hrun
            obtain ⟨⟨p, σ⟩, h1, h2⟩ := nvpa_run_append_iff.mp hrun
            obtain ⟨rfl, hrel1⟩ := hbal2 p₀ p [] σ h1
            obtain ⟨_, hrel2⟩ := hbal_seg p p' [] [] h2
            exact ⟨p, (hS2 p₀ p).mpr hrel1, (hU_iff p p').mpr hrel2⟩
        · intro p'
          rw [← hcat]
          exact hR_new p'

lemma determinize_stackInv (N : NVPA α Q Γ) (w : List Alph) :
    StackInv N w ((determinize N).run ((determinize N).start, []) w).1
      ((determinize N).run ((determinize N).start, []) w).2 := by
  induction w using List.reverseRecOn with
  | nil =>
    refine StackInv.base ?_ ?_
    · intro q₁ q₂ σ' h; cases h; rfl
    · intro q
      simp only [decide_eq_true_eq]
      constructor
      · intro h; exact ⟨q, [], h, NVPA.Run.nil _⟩
      · rintro ⟨q₀, σ, hstart, hrun⟩; cases hrun; exact hstart
  | append_singleton w a ih =>
    rw [dvpa_run_append]
    exact stackInv_step ih a

theorem nvpa_determinization
    {Alph Q Γ : Type} [Fintype Q]
    (α : PushdownAlphabet Alph) (N : NVPA α Q Γ) :
    ∃ (QD ΓD : Type) (_ : Fintype QD) (D : DVPA α QD ΓD),
      Fintype.card QD = 2 ^ (Fintype.card Q * Fintype.card Q + Fintype.card Q) ∧
      (∀ w, D.Accepts w ↔ N.Accepts w) ∧
      (∀ w, D.AcceptsEmpty w ↔ N.AcceptsEmpty w) := by
  refine ⟨DetQ Q, DetΓ Alph Q, inferInstance, determinize N, ?_, ?_, ?_⟩
  · simp only [DetQ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, ← pow_add]
  · intro w
    have hinv := determinize_stackInv N w
    change (∃ q, ((determinize N).run ((determinize N).start, []) w).1.2 q = true ∧ N.accept q) ↔
      ∃ q₀ q σ, N.start q₀ ∧ N.accept q ∧ N.Run (q₀, []) w (q, σ)
    constructor
    · rintro ⟨q, hR, hacc⟩
      obtain ⟨q₀, σ, hstart, hrun⟩ := (stackInv_R hinv q).mp hR
      exact ⟨q₀, q, σ, hstart, hacc, hrun⟩
    · rintro ⟨q₀, q, σ, hstart, hacc, hrun⟩
      exact ⟨q, (stackInv_R hinv q).mpr ⟨q₀, σ, hstart, hrun⟩, hacc⟩
  · intro w
    have hinv := determinize_stackInv N w
    change ((∃ q, ((determinize N).run ((determinize N).start, []) w).1.2 q = true ∧ N.accept q) ∧
        ((determinize N).run ((determinize N).start, []) w).2 = []) ↔
      ∃ q₀ q, N.start q₀ ∧ N.accept q ∧ N.Run (q₀, []) w (q, [])
    constructor
    · rintro ⟨⟨q, hR, hacc⟩, hst⟩
      obtain ⟨q₀, σ, hstart, hrun⟩ := (stackInv_R hinv q).mp hR
      have hlen := stackInv_height_eq hinv q₀ q σ hrun
      rw [hst] at hlen
      exact ⟨q₀, q, hstart, hacc, by rw [List.eq_nil_of_length_eq_zero hlen] at hrun; exact hrun⟩
    · rintro ⟨q₀, q, hstart, hacc, hrun⟩
      have hlen := stackInv_height_eq hinv q₀ q [] hrun
      refine ⟨⟨q, (stackInv_R hinv q).mpr ⟨q₀, [], hstart, hrun⟩, hacc⟩, ?_⟩
      exact List.eq_nil_of_length_eq_zero hlen.symm

theorem ciobanu_turaev_conjecture_1
    {G Alph Q Γ : Type} [Group G] [Fintype Q]
    (α : PushdownAlphabet Alph) (π : Alph → G) (hsurj : Function.Surjective (evalWord π))
    (S : Set G) (N : NVPA α Q Γ)
    (hL : (∀ w, N.Accepts w ↔ evalWord π w ∈ S) ∨
          (∀ w, N.AcceptsEmpty w ↔ evalWord π w ∈ S)) :
    IsRecognisable S := by
  obtain ⟨QD, ΓD, hFQD, D, _, hAcc, hAccE⟩ := nvpa_determinization α N
  have hLD : (∀ w, D.Accepts w ↔ evalWord π w ∈ S) ∨
      (∀ w, D.AcceptsEmpty w ↔ evalWord π w ∈ S) := by
    rcases hL with h1 | h2
    · exact Or.inl fun w => (hAcc w).trans (h1 w)
    · exact Or.inr fun w => (hAccE w).trans (h2 w)
  exact (dvpa_preimage_recognisable_and_dfa α π hsurj S D hLD).1

end Determinization

end VplRecognisable
