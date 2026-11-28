module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Definitions for `VplRecognisable` (mirrored verbatim from `Challenge.lean`)
-/

@[expose] public section

namespace VplRecognisable

/-- Classification of letters of a pushdown alphabet `Σ = Σ_c ⊔ Σ_i ⊔ Σ_r` into
call, internal, and response (return) symbols (Ciobanu–Turaev `arXiv:2604.22375`, Def. 1). -/
inductive LetterKind : Type
  | call
  | internal
  | ret

/-- A pushdown alphabet structure partitioning `Σ` into call, internal, and return symbols. -/
structure PushdownAlphabet (Alph : Type) : Type where
  kind : Alph → LetterKind

/-- Canonical monoid evaluation homomorphism `Σ* → G` extending a generator assignment `π : Σ → G`. -/
def evalWord {G Alph : Type} [Group G] (π : Alph → G) (w : List Alph) : G :=
  w.foldl (fun acc a => acc * π a) 1

/-- Deterministic visibly pushdown automaton (DVPA) over `(Σ, α)` with state type `Q` and
non-bottom stack alphabet `Γ` (`[] : List Γ` represents the empty stack containing only `⊥`;
`stepRetBot` reads `⊥` without removing it). -/
structure DVPA {Alph : Type} (α : PushdownAlphabet Alph) (Q Γ : Type) : Type where
  start : Q
  accept : Q → Prop
  stepInt : Q → Alph → Q
  stepCall : Q → Alph → Q × Γ
  stepRet : Q → Alph → Γ → Q
  stepRetBot : Q → Alph → Q

/-- Single-step configuration transition of a DVPA. -/
def DVPA.step {Alph Q Γ : Type} {α : PushdownAlphabet Alph} (D : DVPA α Q Γ) :
    Q × List Γ → Alph → Q × List Γ
  | (q, σ), a =>
    match α.kind a with
    | .internal => (D.stepInt q a, σ)
    | .call =>
      let p := D.stepCall q a
      (p.1, p.2 :: σ)
    | .ret =>
      match σ with
      | [] => (D.stepRetBot q a, [])
      | γ :: σ' => (D.stepRet q a γ, σ')

/-- Multi-step run of a DVPA on a word `w : List Alph`. -/
def DVPA.run {Alph Q Γ : Type} {α : PushdownAlphabet Alph} (D : DVPA α Q Γ)
    (cfg : Q × List Γ) (w : List Alph) : Q × List Γ :=
  w.foldl D.step cfg

/-- Final-state acceptance of a word `w` by a DVPA `D`. -/
def DVPA.Accepts {Alph Q Γ : Type} {α : PushdownAlphabet Alph} (D : DVPA α Q Γ)
    (w : List Alph) : Prop :=
  D.accept (D.run (D.start, []) w).1

/-- Final-state and empty-stack acceptance of a word `w` by a DVPA `D`. -/
def DVPA.AcceptsEmpty {Alph Q Γ : Type} {α : PushdownAlphabet Alph} (D : DVPA α Q Γ)
    (w : List Alph) : Prop :=
  D.accept (D.run (D.start, []) w).1 ∧ (D.run (D.start, []) w).2 = []

/-- Nondeterministic visibly pushdown automaton (NVPA) over `(Σ, α)` (Definition 1 of
Ciobanu–Turaev `arXiv:2604.22375` / Alur–Madhusudan STOC 2004). -/
structure NVPA {Alph : Type} (α : PushdownAlphabet Alph) (Q Γ : Type) : Type where
  start : Q → Prop
  accept : Q → Prop
  stepInt : Q → Alph → Q → Prop
  stepCall : Q → Alph → Q → Γ → Prop
  stepRet : Q → Alph → Γ → Q → Prop
  stepRetBot : Q → Alph → Q → Prop

/-- Single-step configuration transition relation of an NVPA. -/
def NVPA.Step {Alph Q Γ : Type} {α : PushdownAlphabet Alph} (N : NVPA α Q Γ) :
    Q × List Γ → Alph → Q × List Γ → Prop
  | (q, σ), a, (q', σ') =>
    match α.kind a with
    | .internal => N.stepInt q a q' ∧ σ' = σ
    | .call => ∃ γ, N.stepCall q a q' γ ∧ σ' = γ :: σ
    | .ret =>
      match σ with
      | [] => N.stepRetBot q a q' ∧ σ' = []
      | γ :: σ₀ => N.stepRet q a γ q' ∧ σ' = σ₀

/-- Multi-step run relation of an NVPA on a word `w : List Alph`. -/
inductive NVPA.Run {Alph Q Γ : Type} {α : PushdownAlphabet Alph} (N : NVPA α Q Γ) :
    Q × List Γ → List Alph → Q × List Γ → Prop
  | nil (cfg : Q × List Γ) : N.Run cfg [] cfg
  | cons {cfg₁ cfg₂ cfg₃ : Q × List Γ} {a : Alph} {w : List Alph}
      (hstep : N.Step cfg₁ a cfg₂) (hrest : N.Run cfg₂ w cfg₃) :
      N.Run cfg₁ (a :: w) cfg₃

/-- Final-state acceptance of a word `w` by an NVPA `N`. -/
def NVPA.Accepts {Alph Q Γ : Type} {α : PushdownAlphabet Alph} (N : NVPA α Q Γ)
    (w : List Alph) : Prop :=
  ∃ q₀ q σ, N.start q₀ ∧ N.accept q ∧ N.Run (q₀, []) w (q, σ)

/-- Final-state and empty-stack acceptance of a word `w` by an NVPA `N`. -/
def NVPA.AcceptsEmpty {Alph Q Γ : Type} {α : PushdownAlphabet Alph} (N : NVPA α Q Γ)
    (w : List Alph) : Prop :=
  ∃ q₀ q, N.start q₀ ∧ N.accept q ∧ N.Run (q₀, []) w (q, [])

/-- Deterministic finite automaton (DFA) over alphabet `Σ` with state type `Q`. -/
structure DFA (Alph Q : Type) : Type where
  start : Q
  accept : Q → Prop
  step : Q → Alph → Q

/-- Acceptance of a word `w` by a DFA `A`. -/
def DFA.Accepts {Alph Q : Type} (A : DFA Alph Q) (w : List Alph) : Prop :=
  A.accept (w.foldl A.step A.start)

/-- Left translate `g⁻¹ S = {z ∈ G | g * z ∈ S}` of a subset `S ⊆ G`. -/
def leftTranslate {G : Type} [Group G] (g : G) (S : Set G) : Set G :=
  {z : G | g * z ∈ S}

/-- The family `{g⁻¹ S | g ∈ G}` of all left translates of `S ⊆ G`. -/
def leftTranslates {G : Type} [Group G] (S : Set G) : Set (Set G) :=
  {A : Set G | ∃ g : G, A = leftTranslate g S}

/-- A subset `S ⊆ G` of a group `G` is *recognisable* if there exist a finite group `H`,
a group homomorphism `φ : G →* H`, and a subset `T ⊆ H` such that `S = φ⁻¹(T)`. -/
def IsRecognisable {G : Type} [Group G] (S : Set G) : Prop :=
  ∃ (H : Type) (_ : Group H) (_ : Fintype H) (φ : G →* H) (T : Set H),
    S = φ ⁻¹' T

end VplRecognisable
