import Mathlib

/-- Expressions over a value type `V`. Operations are carried as functions, so the
development is independent of the operation set. -/
inductive Expr (V : Type)
  | const (value : V)
  | data (index : ℕ)
  | sample (index : ℕ)
  | unary (op : V → V) (arg : Expr V)
  | binary (op : V → V → V) (left right : Expr V)

namespace Expr

variable {V : Type}

def eval (fixedData samples : ℕ → V) : Expr V → V
  | const value => value
  | data index => fixedData index
  | sample index => samples index
  | unary op arg => op (eval fixedData samples arg)
  | binary op left right =>
      op (eval fixedData samples left) (eval fixedData samples right)

/-- Sample-dependence analysis: `true` is ⊤ (sample-dependent), `false` is ⊥. -/
def sampleDependent : Expr V → Bool
  | const _ => false
  | data _ => false
  | sample _ => true
  | unary _ arg => sampleDependent arg
  | binary _ left right => sampleDependent left || sampleDependent right

/-- Every value that remains ⊥ is sample-invariant. -/
theorem analysisSound (expr : Expr V) (fixedData samples1 samples2 : ℕ → V)
    (hinv : sampleDependent expr = false) :
    eval fixedData samples1 expr = eval fixedData samples2 expr := by
  induction expr <;> simp_all [sampleDependent, eval]

open Classical in
/-- Replace every occurrence of `target` in an expression by `replacement`. -/
noncomputable def replace (target replacement : Expr V) : Expr V → Expr V
  | unary op arg =>
      if unary op arg = target then replacement
      else unary op (replace target replacement arg)
  | binary op left right =>
      if binary op left right = target then replacement
      else binary op (replace target replacement left)
                     (replace target replacement right)
  | leaf => if leaf = target then replacement else leaf

/-- A rule whose two sides agree may be applied anywhere in the program. -/
theorem rewriteSound (program lhs rhs : Expr V) (fixedData samples : ℕ → V)
    (hrule : eval fixedData samples lhs = eval fixedData samples rhs) :
    eval fixedData samples (replace lhs rhs program)
      = eval fixedData samples program := by
  induction program <;>
    (unfold replace
     split_ifs with hmatch
     · subst hmatch; simpa [eval] using hrule.symm
     · simp_all [eval])

/-- An invariant subexpression may be computed once, under any sample environment
`otherSamples`. -/
theorem hoistSound (program hoisted : Expr V)
    (fixedData otherSamples samples : ℕ → V)
    (hinv : sampleDependent hoisted = false) :
    eval fixedData samples (replace hoisted
        (const (eval fixedData otherSamples hoisted)) program)
      = eval fixedData samples program :=
  rewriteSound program hoisted _ fixedData samples
    (by simpa [eval] using analysisSound hoisted fixedData samples otherSamples hinv)

/-- A rewrite followed by hoisting preserves the program. -/
theorem rewriteThenHoist (program lhs rhs hoisted : Expr V)
    (fixedData otherSamples samples : ℕ → V)
    (hrule : eval fixedData samples lhs = eval fixedData samples rhs)
    (hinv : sampleDependent hoisted = false) :
    eval fixedData samples
        (replace hoisted (const (eval fixedData otherSamples hoisted)) (replace lhs rhs program))
      = eval fixedData samples program :=
  (hoistSound _ hoisted fixedData otherSamples samples hinv).trans
    (rewriteSound program lhs rhs fixedData samples hrule)

/-- A finite sequence of rewrites preserves the program if the two sides of each step agree.
Code motion is the step `(hoisted, const (eval fixedData otherSamples hoisted))`. -/
theorem rewriteAllSound (steps : List (Expr V × Expr V)) (program : Expr V)
    (fixedData samples : ℕ → V)
    (hsteps : ∀ step ∈ steps, eval fixedData samples step.1 = eval fixedData samples step.2) :
    eval fixedData samples (steps.foldl (fun program step => replace step.1 step.2 program) program)
      = eval fixedData samples program := by
  induction steps generalizing program with
  | nil => rfl
  | cons step rest ih =>
    obtain ⟨lhs, rhs⟩ := step
    rw [List.foldl_cons, ih _ fun later hlater => hsteps later (List.mem_cons_of_mem _ hlater)]
    exact rewriteSound program lhs rhs fixedData samples (hsteps (lhs, rhs) List.mem_cons_self)

/-- A rule whose right side depends on samples only if the left side does never makes a
program more sample-dependent, so users of the replaced value keep their dataflow values. -/
theorem sampleDependent_replace (program lhs rhs : Expr V)
    (hrule : sampleDependent rhs = true → sampleDependent lhs = true) :
    sampleDependent (replace lhs rhs program) = true → sampleDependent program = true := by
  induction program with
  | unary op arg ih =>
    unfold replace
    split_ifs with hmatch
    · subst hmatch; exact hrule
    · simpa [sampleDependent] using ih
  | binary op left right ihLeft ihRight =>
    unfold replace
    split_ifs with hmatch
    · subst hmatch; exact hrule
    · simp only [sampleDependent, Bool.or_eq_true]
      exact Or.imp ihLeft ihRight
  | _ =>
    unfold replace
    split_ifs with hmatch
    · subst hmatch; exact hrule
    · exact id

end Expr
