# Notes on the Implementation

This document records five kinds of notes about how GHC implements
Dependent Haskell:

- **Ambiguities and deviations** (section B): design questions where the
  sources are silent, ambiguous, or in conflict with established practice.
  Each entry gives the sources, the resolution in GHC, the reason, and the
  status.
- **Constructor telescopes** (section C): the order of fields, equalities
  and binders in a constructor type. Each entry gives the sources, the
  resolution, the reason, and the status.
- **Extensions** (section E): decisions about extensions and the flags that
  they imply, where the sources leave the choice open. Each entry gives the
  sources, the resolution, the reason, and the status.
- **Termination** (section T): what GHC does with a function in a type
  when it has no termination proof, and how a user asserts termination.
  Each entry gives the sources, the resolution, the reason, and the status.
- **Known limitations** (section L): programs that the sources allow but
  that GHC does not accept yet, or accepts only in part. Each entry gives
  the limit, the reason, the workaround, and the status.

Each entry has a stable name, such as B2 or L1, so that other documents can
refer to it.

The sources have this order of precedence:

1. [GHC Proposal #378](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0378-dependent-type-design.rst)
   (*Design for Dependent Types*).
2. Accepted companion proposals.
3. Eisenberg's PhD thesis (2016) and the ICFP 2017 specification paper.
4. Established practice in other dependently typed languages.

When a detail of the thesis has a high cost and other languages do not
follow it, GHC follows
[Idris 2](https://idris2.readthedocs.io/en/latest/tutorial/modules.html)
and the
[Lean 4 module system](https://lean-lang.org/doc/reference/4.25.0/The-Module-System/Visibility/).
GHC already deviates from the Agda default for function bodies (see B1).

## B. Function bodies and module boundaries

Eisenberg's thesis, §4.4.6, separates the type of a function from its
body:

> If a user includes pred in an import/export list, only the name pred and
> its type are involved. On the other hand, writing pred(..) (with a literal
> (..) in the source code) in the import/export list also includes pred's
> implementation.

Proposal #378 does not discuss this topic.

### B1. Default visibility of a body

- **Sources:** The thesis rule applies to items in an export list. Agda
  exports a body unless the definition is in an `abstract` or `opaque`
  block. Idris 2 exports a body only for `public export`. Lean 4 exposes a
  `def` body only with `@[expose]`.
- **Resolution:** In a `-XDependentTypes` module with an export list, the
  item `f` exports the name and the type of `f`. The item `f (..)` also
  exports the body. A module without an export list exports all bodies,
  because Haskell exports all names in that case. A module without
  `-XDependentTypes` exports all bodies (the Opt-In Principle).
- **Reason:** The thesis rule, Idris 2 and Lean 4 agree. The rule without
  an export list follows the Haskell convention, like a Lean 4
  `@[expose] public section`.
- **Status:** Implemented. See `Note [Exporting function bodies]` in
  `GHC.Tc.Gen.SourceTable`.

### B2. Import lists and bodies

- **Sources:** The thesis rule names "import/export list", so an import
  list can also remove a body. Idris 2 and Lean 4 control bodies only at
  the definition site. Lean 4 has `import all`, which adds bodies and never
  removes them.
- **Resolution:** An import list cannot remove a body that the defining
  module exports: one interface serves all importers, as in Idris 2 and
  Lean 4. The thesis import rule is a warning, `-Wmissing-body-imports`
  (GHC-52962), on by default. It fires when a `-XDependentTypes` module
  imports `f` by an import item without `(..)` and a type that the module
  writes uses the body of `f`: a call reduces by the equations of `f`, or a
  closed call runs the code of `f`. `-Werror=missing-body-imports` gives
  the accept and reject behaviour of the thesis.
- **Reason:** The thesis rule becomes a warning, and the semantics are as
  in Idris 2 and Lean 4. So `import Prelude ((.))` keeps working: `(.)`
  still reduces in types.
- **Status:** Implemented. See `Note [Exporting function bodies]` in
  `GHC.Tc.Gen.SourceTable`.
- **Scope for improvement:** Strict narrowing, where an import item `f`
  hides the body of `f`. It needs a per-module gate on family reduction
  and changes to user-facing output. Measured cost: +2.0% allocation on a
  43-module book corpus, +0.2% on dependent-base, and +0.15% on parsec.

### B3. An exported body that uses a hidden name

- **Sources:** The thesis does not discuss this case. Idris 2: "`public
  export` definitions cannot use `private` or `export` names". Lean 4: "No
  information from the private scope can be used in the public scope".
- **Resolution:** `f (..)` exports the implementation of `f` with the
  functions that it uses. So a function that the module does not export
  keeps its body, and an exported body can call it. A new warning,
  `-Wexported-body-uses-withheld` (GHC-52961), is on by default. It fires
  in a `-XDependentTypes` module with an export list when a published body
  uses a function `g` whose body is withheld: a local `g` that the export
  list exports only as `g`, or an imported `g` whose defining module
  withholds its body. A published body is the body of an item `f (..)`, of
  a function that the module does not export, or of an instance method.
  Importers cannot reduce a call of `f` past `g`. The warning is at the
  definition that uses `g`.
- **Reason:** The resolution follows the thesis: `f (..)` "also includes
  pred's implementation", and the functions that the implementation uses
  are part of it. Where Idris 2 and Lean 4 reject the definition, GHC
  warns.
- **Status:** Implemented. See `withheldBodyUses` and
  `Note [Exporting function bodies]` in `GHC.Tc.Gen.SourceTable`.
- **Scope for improvement:** `-Werror=exported-body-uses-withheld` gives
  the Idris 2 rule. GHC could publish only the bodies of the unexported
  functions that a published body reaches. That makes interfaces smaller
  and avoids some recompilation. The roots of that reachability must
  include instance methods, associated type instances, and the types of
  exported things.

### B4. Instance methods

- **Sources:** The thesis does not discuss this case. Haskell exports all
  instances. Lean 4 always exposes the body of an `instance`, and a single
  field can be marked `private`. The Idris 2 documentation does not discuss
  the visibility of implementations.
- **Resolution:** GHC publishes the body of an instance method as it
  publishes the body of an item `f (..)`, as Lean 4 does. The warning of B3
  also covers a method body that uses a function whose body is withheld,
  and the functions that only types use.
- **Reason:** Haskell has no syntax to hide one method of an instance.
- **Status:** Implemented.

### B5. Computation with a body that is not exported

- **Sources:** The thesis: "hiding the implementation of pred would
  prevent an importing module from writing safeTail". Idris 2 uses an
  `export` definition only by its type. Lean 4: a constant without an
  exposed body "cannot be unfolded".
- **Resolution:** An importer treats a call of `f` as a stuck type when the
  body of `f` is not exported. GHC also does not run the compiled code of
  `f` to evaluate a closed call.
- **Reason:** Without this, a closed call such as `f 4` still reveals the
  body of `f`.
- **Status:** Implemented. An open call is stuck. The interface marks a
  function without equations whose body is withheld with `WithheldBodyId`,
  and GHC refuses to run its compiled code in a closed call. See
  `Note [Exporting function bodies]` in `GHC.Tc.Gen.SourceTable`.

## C. Constructor telescopes

### C1. An equality after a retained field

- **Sources:** The thesis, §3.1, has constructors with "an equality
  constraint after a runtime argument", for example
  `Stepped :: Π (e' :: Expr '[] ty) → ('eval e ∼ 'eval e') ⇒ StepResult e`,
  and says that "generalizing this form poses no real difficulty". In Pico
  (thesis, §5), "later binders may depend on earlier ones". In the core
  language of the ICFP 2017 paper, a coercion abstraction can occur under a
  relevant abstraction. Proposal #378 does not discuss this case. Proposal
  #402 permits "a free order of quantifiers".
- **Resolution:** A constructor with a `foreach` field can have contexts
  of `(~)` constraints after its fields, also between fields. The
  constraints can mention the earlier fields. The worker takes each
  coercion at its position in the telescope, and a match gives it as a
  Given after the earlier field patterns.
- **Reason:** The equality mentions a field, so its evidence must come
  after that field. The coercions have no runtime representation.
- **Status:** Implemented. A class constraint after a field, a `forall`
  after a field, and such a context together with a prefix context or an
  existential are not supported yet.

### C2. A result index computed from a retained field

- **Sources:** The thesis, Proposal #378 and the ICFP 2017 paper do not
  discuss this case. Stock GHC accepts the singleton form
  `SNat z -> Cmp m (Plus m (S z))`.
- **Resolution:** A result argument can be any type that mentions the
  retained fields, for example `Cmp m (plus m (S z))`. GHC makes a fresh
  parameter and the equality `n ~ plus m (S z)`, as for an ordinary GADT.
- **Reason:** This gives parity with stock GHC. A match gives the equality
  but does not determine the field from the index.
- **Status:** Implemented.

### C3. Promotion of a constructor with a field equality

- **Resolution:** GHC rejects the promotion of a constructor with an
  equality context after its fields.
- **Status:** Limitation. See L1 for the sources, the reason and the
  workaround.

## E. Extensions

### E1. `DependentTypes` and list and tuple puns

- **Sources:** #378 is silent on whether `-XDependentTypes` implies
  `NoListTuplePuns` (GHC Proposal #475). It says only that "DH programmers
  may find it convenient to avoid punning".
- **Resolution:** `-XDependentTypes` does not imply `NoListTuplePuns`. A
  module that writes lists or tuples as values in types enables
  `NoListTuplePuns` itself, or uses the promoted forms `'[x, y]` and
  `'(x, y)`.
- **Reason:** Consistency and least surprise. No other implied extension
  changes how existing code parses, and a user who adds `DependentTypes` to
  the extensions of a package keeps a working `main :: IO ()`.
- **Status:** Implemented.

## T. Termination of functions in types

GHC uses the equations of a function in types only when its certifier accepts
the function. That includes a proof that the recursion terminates. This
section records what GHC does without such a proof, and how a user can assert
termination.

### T1. A function without a termination proof

- **Sources:** GHC Proposal #378 (section "Term variables in types") makes a
  term in a type a skolem that is "equal only to itself", and it has no
  termination requirement for such terms. Eisenberg's thesis (section 4.4.7)
  accepts that type checking is undecidable and relies on the reduction-depth
  limit. Lean 4 accepts a `partial def` but does not unfold it in types. Agda
  rejects a definition that its termination checker does not accept, unless the
  user asserts termination.
- **Resolution:** a function that size-change termination cannot prove keeps
  its runtime meaning and stays opaque in types. A call of it in a type is equal
  only to itself, as for a `partial def` in Lean 4. GHC does not reject the
  function.
- **Reason:** this rule satisfies #378 and needs no user action. Opaque calls
  add no equalities, so the rule is sound. See Note [Fallback for uncertified
  local source functions] in `GHC.Tc.Gen.SourceTable`.
- **Status:** implemented, and it is the default.

### T2. The `TERMINATING` pragma

- **Sources:** the thesis (section 4.4.7): "GHC counts reduction steps and halts
  with an error message if the count gets too high". Agda's
  `{-# TERMINATING #-}` pragma asserts that a definition terminates and skips
  the termination checker.
- **Resolution:** under `-XDependentTypes`, `{-# TERMINATING f #-}` on a
  top-level function `f` makes GHC publish the equations of `f` without the
  size-change check. Reduction in types then relies on `-freduction-depth`. A
  false assertion stops with a reduction stack overflow, and GHC does not hang.
  All other checks of the certifier still apply. For a mutual group, every
  member needs the pragma.
- **Soundness:** consistency does not depend on termination. The rows of a
  table come from complete constructor splits, so they are pairwise apart, as
  the instances of an open type family are. In `GHC.Tc.Gen.SourceTable`,
  `expandCaseDefaults` expands a `DEFAULT` branch into the missing constructors
  and `completeCase` requires all of them. In `GHC.Tc.Gen.SourceClosure`,
  `descendTree` gives a row for each constructor or refutes it.
  - **Retained arguments:** an asserted function has checked equations, so a
    retained argument accepts a call of it (test `TerminatingNominal`).
  - **Safe Haskell:** the pragma is allowed, as `UndecidableInstances` is. A
    false assertion can make type checking fail, but it cannot make it unsound.
  - **Totality:** the advisory totality report (`-Wtotality`) reports an
    asserted function and its callers as of unknown totality, because the
    pragma asserts termination and does not prove it.
  - **Without `-XDependentTypes`:** the lexer does not know the pragma, as in
    stock GHC. GHC warns under `-Wunrecognised-pragmas` and ignores it.
- **Status:** implemented in both certifiers. See Note [The TERMINATING pragma] in
  `GHC.Tc.Gen.SourceTable` and Note [The TERMINATING pragma in the closure certifier] in
  `GHC.Tc.Gen.SourceClosure`. For scope-indexed data, an asserted function can call itself with
  any argument, and the body of a case on a recursive result can call it again, as the thesis
  evaluator does (`eval (App e1 e2) = case eval e1 of LamVal b -> eval (subst e2 b)`).
  - The three clauses of the thesis typed-STLC `step` type-check (test `TerminatingStlcEval`): the
    value, the step inside the function, and the beta step as an equality.
  - Scope for improvement:
    - The full `step` still fails in its beta clause: GHC rejects the retained argument
      `substE LZ e2 body` (GHC-83605). A certified call of a cast GADT field alone is accepted,
      so the cast alone is not the cause. With `let e' = ...`, the solver does not refine
      `$case:eval v e2` through the dependent case on the retained `v`. Both are outside the
      certifier.
    - A mutual `eval`/`apply` pair is not supported in the closure certifier. Inline `apply` instead.

## L. Known limitations

### L1. Promotion of a constructor with an equality after a field

- **Limit:** a constructor whose context after a retained field contains
  an equality, such as
  `LTNat :: foreach (z :: Nat) -> (n ~ plus m (S z)) => Cmp m n`,
  cannot be used as a promoted constructor in a type.
- **Reason:** the kind of the promoted constructor would contain the
  equality. Accepted GHC Proposal #547 removed constraints from kinds, so
  such a kind needs a coercion argument to a promoted constructor. GHC has
  no design for this. We expect that erasing the coercion from the kind is
  not sound together with the evaluation of functions in types, but this is
  not shown yet.
- **Workaround:** use an equality field (`:~:`) instead of the context when
  the constructor must be promoted.
- **Related limit:** GHC promotes no constructor that has exactly one
  retained field. So a constructor with a computed result index, such as
  `LTNatA :: foreach (z :: Nat) -> CmpA m (plus m (S z))`, cannot be promoted
  either, although its kind needs no coercion.
- **Status:** open. A solution needs its own design, with Proposal #547 as
  a constraint.

### L2. A function that calls a function without a table

- **Sources:** the thesis (section 3.3.3): "Idris embraces partiality, but then
  refuses to evaluate partial functions during type-checking. Dependent Haskell,
  on the other hand, does not care about totality." GHC Proposal #378 makes a
  call that GHC cannot reduce equal only to itself.
- **Problem:** a function whose equation calls a function without checked
  equations gets no table. A data declaration then sees only the opaque head
  `U:f`, and no equation of `f` reduces, also the equations that do not make the
  call.
- **Intended rule:** `f` gets its table, and the call becomes the opaque head
  `U:g`. The closed evaluator still runs first, and the table is only the
  fallback, so a call that reduces today still reduces.
- **Workaround:** give the helper checked equations, or move the uncovered
  case into a separate function.
- **Status:** under investigation. A first attempt installed the incomplete
  table as the ordinary table `T:f`. That changed the renamer, open
  evaluation, the rule checks and the head that an importer sees. The next
  design puts the equations on the opaque head `U:f` instead.
