.. _dependent-types:

Dependent types
===============

.. extension:: DependentTypes
    :shortdesc: Enable the GHC Proposal #378 Dependent Haskell extension bundle.

    :implies: :extension:`ExistentialTypes`, :extension:`ExtendedLet`,
              :extension:`GADTs`, :extension:`DataKinds`,
              :extension:`PolyKinds`, :extension:`TypeOperators`,
              :extension:`RankNTypes`, :extension:`ScopedTypeVariables`,
              :extension:`TypeApplications`, :extension:`TypeAbstractions`,
              :extension:`StandaloneKindSignatures`, :extension:`EmptyCase`,
              :extension:`Modifiers`, :extension:`RequiredTypeArguments`,
              :extension:`ExplicitNamespaces`
    :since: 10.2
    :status: Experimental

    Enable Dependent Haskell (`GHC Proposal #378`_) and its companion
    extensions. Enabling this extension also enables
    :ghc-flag:`-fwrite-source-equations` by default.

.. _GHC Proposal #378: https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0378-dependent-type-design.rst
.. _GHC Proposal #473: https://github.com/ghc-proposals/ghc-proposals/pull/473
.. _GHC Proposal #523: https://github.com/ghc-proposals/ghc-proposals/pull/523

.. extension:: ExistentialTypes
    :shortdesc: Enable first-class existential quantification.

    :implies: :extension:`RequiredTypeArguments`
    :since: 10.2
    :status: Experimental

    Enable first-class existential quantification (``exists``,
    `GHC Proposal #473`_).

    This extension follows the current text of draft proposal #473
    (pull request head ``72de21d16a``). The proposal is not accepted.
    Its design, and thus this extension, can change.

.. extension:: ExtendedLet
    :shortdesc: Enable local let bindings in types and local type synonyms in terms.

    :implies: :extension:`RequiredTypeArguments`
    :since: 10.2
    :status: Experimental

    Enable local ``let ... in ...`` bindings in types and nonrecursive local
    ``type`` synonyms inside term-level ``let`` and ``where`` blocks
    (`GHC Proposal #523`_).

    This extension follows the current text of draft proposal #523
    (pull request head ``f7861dfa72``). The proposal is not accepted and its
    pull request is closed. Its design, and thus this extension, can change.

GHC disables :extension:`DependentTypes` by default. Enabling
:extension:`DependentTypes` turns on :ghc-flag:`-fwrite-source-equations` by
default. Pass :ghc-flag:`-fno-write-source-equations` to disable
source-equation publication. Place a ``No...`` flag or pragma after
:extension:`DependentTypes` to override any implied extension.

:extension:`DependentTypes` does not imply :extension:`NoListTuplePuns`, so
adding it to a module or to the extensions of a package keeps list and tuple
syntax such as ``main :: IO ()``. A module that writes lists or tuples as
values in types, as in ``Vec a [1, 2]`` or ``f (x, y)``, enables
:extension:`NoListTuplePuns` itself, or writes the promoted forms ``'[1, 2]``
and ``'(x, y)``.

These extensions enable ``foreach``, ``exists``, and ``some`` in types, and
``foreach`` also in required type argument positions. With
:extension:`UnicodeSyntax`, ``∏`` (``U+220F``) is an alias for ``foreach``.
Telescopes in ``forall``, ``foreach``, ``exists``, and ``some`` accept
shared-type binder groups such as ``(m n p :: Nat)`` and ``{m n p :: Nat}``.

GHC compiles dependent definitions to a native dependent Core representation.
Module interfaces record retained binders with scoped local identifier names.
An ordinary ``Haskell2010`` or ``GHC2024`` module can import and call dependent
functions without enabling :extension:`DependentTypes`. GHCi loads dependent
modules as interpreted source or bytecode and preserves local declarations
across commands.

Quantifiers, telescopes, and visibility
---------------------------------------

Dependent Haskell provides four explicit function quantifiers alongside
``c =>`` and ``t1 -> t2``, plus two existential and dependent-sum quantifiers:

- ``forall a.``: erased at runtime and invisible at call sites.
- ``forall a ->``: erased at runtime and visible (required) at call sites
  (see :ref:`required-type-arguments`).
- ``foreach a.``: retained at runtime and invisible at call sites.
- ``foreach a ->``: retained at runtime and visible (required) at call sites.
- ``some (a :: k) | body`` (and ``some (a :: k). body``): retained dependent
  sum (``GHC.Sigma.Sigma``).
- ``exists (a :: k). body`` (and ``exists (a :: k) | body``): erased
  existential package (``GHC.Exists``).

Telescope binders in ``foreach`` follow the same syntactic rules as ``forall``:

- Shared-type binder groups ``(m n p :: Nat)`` and ``{m n p :: Nat}`` expand in
  source order across ``forall``, ``foreach``, ``exists``, and ``some``.
- Unannotated binders ``foreach a ->``, ``foreach m n.``, and ``foreach {n}.``
  infer their domain type from uses in the body.
- Wildcard binders ``foreach (_ :: t1) -> t2`` and ``foreach _ -> t2`` require
  call arguments in the static subset without binding a name in ``t2``.
- With :extension:`UnicodeSyntax`, ``∏`` (``U+220F``) stands for ``foreach`` in
  both ``∏ (n :: Nat) ->`` and ``∏ (n :: Nat).``.
- Required type arguments accept ``foreach`` and ``∏`` directly in term
  syntax without a ``type`` herald. ``exists`` and ``some`` are ordinary
  variables in term syntax, so write ``f (type (exists n. Vec Int n))`` or
  ``f @(exists n. Vec Int n)``.

A signature that starts with an invisible ``foreach .`` obeys the
forall-or-nothing rule, as one that starts with an invisible ``forall .``:
GHC quantifies no type variable implicitly there. So write
``vReplicateImplicit :: forall {a}. foreach (n :: Nat). a -> Vec a n``, or
bind ``a`` with ``forall a.`` before or after the ``foreach``. GHC Proposal
#378 shows the signature without ``forall {a}.`` in its section 4.8; that
example contradicts its section 4.14 and accepted proposals #99 and #155. A
signature that starts with a visible ``foreach ->`` quantifies its free type
variables implicitly, before the ``foreach``, as specified variables.

Invisible ``foreach (n :: Nat).`` binders have specified visibility by default.
Callers can omit the argument for inference or pass an explicit override with
``@arg``. GHC infers an omitted argument from the declared types of the later
value arguments. When these do not determine it, GHC uses the expected result
type of the call, in checking mode only. Thus
``vReplicateImplicit 'x' :: Vec Char (Succ (Succ Zero))`` works, and so does the
recursive call in ``case n of { Zero -> VNil; Succ _ -> VCons x (vReplicateImplicit x) }``. Equations and lambdas can bind or pattern-match specified invisible
retained arguments with ``@pat``, or omit ``@pat`` to keep the signature binder
name in scope::

    {-# LANGUAGE DependentTypes #-}

    vReplicateImplicit :: forall {a}. foreach (n :: Nat). a -> Vec a n
    vReplicateImplicit @Zero     _ = VNil
    vReplicateImplicit @(Succ k) x = VCons x (vReplicateImplicit @k x)

    quickLength :: forall a. foreach (n :: Nat). Vec a n -> Nat
    quickLength @_ @n _ = n

    -- The reversed order also works.
    quickLength' :: foreach (n :: Nat). forall a. Vec a n -> Nat
    quickLength' @n @_ _ = n

    skipInferred :: forall a. foreach {m :: Nat}. foreach (n :: Nat).
                    Vec a m -> Vec a n -> (Nat, Nat)
    skipInferred @_ @n _ _ = (m, n)

Brace-delimited ``foreach {m :: Nat}.`` binders have inferred specificity.
Explicit ``@arg`` call overrides and ``@pat`` equation patterns skip ``{...}``
binders.

When a retained binder has kind ``Type``, the bound name stays in scope as a
type variable in type positions and required type arguments. At runtime, GHC
passes ``Typeable`` evidence for that binder. Call sites accept unadorned type
expressions in the static subset as well as ``(type T)``::

    the :: forall (a :: Type) -> a -> a
    the _ x = x

    ex5 :: foreach (a :: Type) -> a -> a
    ex5 a x = the a (x :: a)

    sample :: (Int, Maybe Char)
    sample = (ex5 Int 42, ex5 (Maybe Char) (Just 'z'))

Inside the body of a ``foreach (a :: Type) ->`` function, ``case`` expressions
can match the runtime ``Type`` witness directly using unadorned type patterns,
optionally followed by a catch-all branch::

    describeType :: foreach (a :: Type) -> Maybe a
    describeType a = case a of
      Int    -> Just 12
      Bool   -> Just True
      [Char] -> Just "ok"
      _      -> Nothing

``Type`` is open, so a type case without a catch-all branch can never be
exhaustive. Such a case is accepted like any other incomplete match: GHC warns
under :ghc-flag:`-Wincomplete-patterns`, and a type that matches no
alternative raises a pattern-match failure at runtime. Use
``-Werror=incomplete-patterns`` to require a catch-all branch.

Required type arguments (``T2T``) also accept left and right operator sections,
including sections that capture enclosing ``foreach`` runtime binders::

    congRightPlus :: forall (m :: Nat) (n :: Nat).
                     foreach (p :: Nat) -> m :~: n -> (m + p) :~: (n + p)
    congRightPlus p eq = cong (+ p) eq

With :extension:`LinearTypes`, ``foreach`` binders accept explicit linear and
multiplicity-polymorphic annotations ``foreach (x %1 :: a) ->`` and
``foreach (x %m :: a) ->``::

    dupInTypeLinear :: foreach (n %1 :: Nat) -> Proxy '(n, n) -> Nat
    dupInTypeLinear n Proxy = n

Type-level occurrences of ``n`` are erased and do not consume runtime
multiplicity. Term-level occurrences of ``n`` must satisfy the declared
multiplicity ``%1`` or ``%m``.

Dependent pattern matching and retained arguments
-------------------------------------------------

A ``foreach`` binder retains a value argument whose identity can occur in later
parameter types and the result type::

    {-# LANGUAGE DependentTypes #-}

    keep :: foreach (b :: Bool) -> Select b -> Select b
    keep _ x = x

Here ``Select`` denotes a type family indexed by ``Bool``. The argument ``b`` is
an ordinary runtime Boolean. Under Haskell's non-strict semantics, calling
``keep`` does not force ``b``. In a module with :extension:`Strict`, the
wildcard has the same demand as a named argument.

Constructor equations specialize dependent argument and result types::

    choose :: foreach (b :: Bool) -> Select b
    choose True  = 42
    choose False = False

    observe :: foreach (b :: Bool) -> Select b -> String
    observe True  n = show (n :: Int)
    observe False p = if p then "True" else "False"

The domain can be any closed lifted algebraic datatype, GADT, parameterized
container, function type, or ``Type``::

    {-# LANGUAGE DependentTypes, TypeFamilies #-}

    data Nat = Z | S Nat

    data Vec a (n :: Nat) where
      VNil  :: Vec a Z
      VCons :: a -> Vec a n -> Vec a (S n)

    type family Add (n :: Nat) (m :: Nat) where
      Add Z     m = m
      Add (S n) m = S (Add n m)

    replicateNative :: forall a. foreach (n :: Nat) -> a -> Vec a n
    replicateNative n x = case n of
      Z   -> VNil
      S k -> VCons x (replicateNative k x)

    headNative :: forall a. foreach (n :: Nat) -> Vec a (S n) -> a
    headNative _ (VCons x _) = x

    successorHead :: foreach (n :: Nat) -> Int
    successorHead n = headNative n (replicateNative (S n) 42)

    appendVec :: Vec a n -> Vec a m -> Vec a (Add n m)
    appendVec VNil         ys = ys
    appendVec (VCons x xs) ys = VCons x (appendVec xs ys)

    appendNative :: forall a. foreach (n :: Nat) (m :: Nat)
                 -> Vec a n -> Vec a m -> Vec a (Add n m)
    appendNative _ _ xs ys = appendVec xs ys

    appendAfterSuccessor :: foreach (n :: Nat) (m :: Nat)
                         -> Vec Int (S n) -> Vec Int m -> Vec Int (Add (S n) m)
    appendAfterSuccessor n = appendNative @Int (S n)

``headNative`` does not inspect its ``Nat`` argument. In GHCi, enable
``:seti -XDependentTypes`` to define and apply retained functions at the prompt::

    ghci> let fill :: foreach (n :: Nat) -> Vec Bool n; fill n = replicateNative n True
    ghci> toList (fill 2)
    [True,True]

A ``let`` statement at the GHCi prompt does not certify a large elimination,
so a later type cannot reduce its calls. Write the definition in declaration
form, without ``let``, to use it in types.

Dependent definitions require an explicit value signature. Signatures allow
outer and inner erased ``forall`` binders, visible and invisible ``foreach``
binders, unannotated and wildcard ``foreach`` binders, ``Type`` domains,
function domains, and lifted algebraic or indexed GADT domains. GHC rejects
newtype and unboxed ``foreach`` domains, both in signatures and in retained
constructor fields, with ``GHC-83605``. In a signature, a newtype instance of a
data family is allowed. A retained constructor field can also have a closed
ordinary data type such as ``Int`` as its domain, for example ``MkT :: foreach
(b :: Int) -> Proxy b -> T``. Such a field is an opaque value:
its index is the local runtime variable, and an equation can bind it only with
a variable or a wildcard. Retained GADT constructors support
existential ``forall`` binders, class and equality constraints, and visible or
invisible ``foreach`` fields (such as
``MkT :: forall a -> foreach (n :: Nat) -> Vec a n -> T``). The erased binders
and the context come in one prefix before the first ``foreach`` field, as in
``MkShow :: forall a. Show a => foreach (n :: Nat) -> Vec a n -> ShowVec``. A
``forall`` or a context after a ``foreach`` field, as in
``MkT :: foreach (n :: Nat) -> forall a. Vec a n -> T a``, is not supported
yet and reports ``GHC-83605``. A constructor without ``foreach`` fields accepts
nested ``forall`` binders and contexts in any order (GHC Proposal #402). This
needs :extension:`DependentTypes`: without it, a ``forall`` or a context after
the context or after a field reports ``GHC-71492``, as in stock GHC.
Unsigned aliases of retained functions require a complete signature and report
``GHC-83605``.

Constructor equations can match one or more ``foreach`` columns, including
nested constructor patterns (such as ``S (S k)``) and catch-all ``_`` fallback
rows. Later GADT or value arguments can distinguish equations or refute
impossible constructor combinations without writing absurd clauses. GHC checks
pattern coverage and redundancy with the standard warnings
(:ghc-flag:`-Wincomplete-patterns` and :ghc-flag:`-Woverlapping-patterns`), as
for any other function. A missing equation makes the function partial; it is
not an error. GHC rejects guards on retained constructor equations::

    fromListExact :: foreach (n :: Nat) -> [a] -> Maybe (Vec a n)
    fromListExact Z     []       = Just VNil
    fromListExact Z     (_ : _)  = Nothing
    fromListExact (S _) []       = Nothing
    fromListExact (S n) (x : xs) = VCons x <$> fromListExact n xs

An equation can omit a combination of constructors when a later argument has
no possible constructors for it. The later argument must have a constructor
pattern in at least one equation. In the following function, the rows
``Z (S _)`` and ``(S _) Z`` are impossible, because ``Refl`` needs ``m ~ n``::

    zipSame :: foreach (m n :: Nat) -> Vec a m -> Vec b n -> m :~: n -> Vec (a, b) m
    zipSame Z     Z     VNil         VNil         Refl = VNil
    zipSame (S m) (S n) (VCons x xs) (VCons y ys) Refl = VCons (x, y) (zipSame m n xs ys Refl)

If no equation matches, the function evaluates these arguments from left to
right before it reports the pattern-match failure. Thus ``zipSame Z (S Z) VNil
(VCons 1 VNil) undefined`` evaluates ``undefined``, as an empty ``case`` on the
proof would do. A wildcard or a lazy pattern in every equation does not
evaluate its argument; then GHC reports the rows as missing.

Source ``case`` expressions refine a named local retained index (or checked
function-application scrutinee) when GHC checks the result type, and refine
referenced local bindings whose types mention that index. Dependent ``case``
branches accept flat and nested constructor patterns and catch-all ``_``
fallback rows. A ``case`` can omit a constructor that the context refutes, such
as ``Z`` after a match on a ``VCons`` of type ``Vec n a``. GHC rejects guards
and Template Haskell quotations in dependent ``case`` expressions.

Calls to ``foreach`` functions accept constructor arguments with fields
(including ``S n``, ``S (S n)``, and indexed or existential GADT constructors),
annotated expressions, local variables, immediate single-binder beta redexes,
and checked source calls without forcing ``n`` at type-checking time. Partial
applications such as ``appendNative @Int (S n)`` preserve index relationships
across remaining arguments. When the rest of the type mentions the
``foreach`` binder, a type synonym without parameters whose expansion contains
only promoted constructors, such as ``type One = S Z``, is also a valid
argument: ``replicateNative One True`` means ``replicateNative (S Z) True``.

Function parameters and ``case``-bound variables used in types act as rigid
term skolems unless pattern matching refines them. Global type-family equations
normalize beneath ``foreach`` binders at nominal and representational roles
without evaluating runtime indices or performing function eta-conversion::

    nativeId :: foreach (n :: Nat) -> Vec Int n -> Vec Int n
    nativeId _ xs = xs

    leftUnit :: foreach (n :: Nat) -> Vec Int (Add Z n) -> Vec Int n
    leftUnit = nativeId

Dependent sums (``some``) and erased existentials (``exists``)
--------------------------------------------------------------

A dependent sum (``some``) stores its first component at runtime, and the type
of its second component can depend on that first value. An erased existential
(``exists``) hides a witness type chosen by the producer without storing a type
representation at runtime::

    {-# LANGUAGE DependentTypes #-}
    module Filter where
    import GHC.Sigma (Sigma(Pair))

    data Nat = Z | S Nat
    data Vec a (n :: Nat) where
      Nil  :: Vec a Z
      Cons :: a -> Vec a n -> Vec a (S n)

    type Filtered a = exists (n :: Nat). Vec a n

    filterVec :: (a -> Bool) -> Vec a n -> Filtered a
    filterVec _ Nil = Nil
    filterVec p (Cons x xs)
      | p x       = Cons x (filterVec p xs)
      | otherwise = filterVec p xs

    forgetLength :: (some (n :: Nat) | Vec a n) -> Filtered a
    forgetLength (Pair _ xs) = xs

Both ``exists`` (enabled by :extension:`ExistentialTypes` or
:extension:`DependentTypes`) and ``some`` accept multi-binder telescopes,
shared-type binder groups, and dot or bar delimiters:

- ``exists (m n :: Nat). Pair2 (Vec a m) (Vec a n)`` and
  ``exists {k} (x :: k). Proxy x`` open and pack existential packages implicitly
  through subsumption, preserving lazy evaluation of the payload.
- ``exists (m n :: Nat) | Pair2 (Vec a m) (Vec a n)`` uses explicit ``Pack``
  construction and pattern matching from ``GHC.Exists``. A value without
  ``Pack`` at a bar-delimited existential is an ordinary type mismatch
  (``GHC-83865``). An invalid use of ``Pack``, for example without an explicit
  existential type, reports ``GHC-27432``.
- ``Pack @w payload`` supplies or binds an explicit witness type ``w`` in
  expressions and patterns (including ``Pack @_ payload``) for both the bar
  form and the dot form::

      {-# LANGUAGE DependentTypes #-}
      import GHC.Exists
      import GHC.Tuple (Tuple2)

      showPacked :: (exists a | Tuple2 a (a -> String)) -> String
      showPacked (Pack @a (x, render)) = render (x :: a)

      packedInt :: exists a | Tuple2 a (a -> String)
      packedInt = Pack @Int (42, show)

- ``GHC.Exists`` (`GHC Proposal #473`_) exports ``Exists``
  (``type Exists p = exists x | p x``), ``Pack``, ``(/\)`` (constructor
  ``MkCPair``, ``infixr 2 /\``), ``discardEvidence :: (c /\ a) -> a``,
  ``withEvidence :: (c /\ a) -> (c => a -> r) -> r``, ``Witness(Witness)`` for
  erased witness tokens, ``withExists``, ``mapExists``, and ``uncurryExists``.
- Checking an expression against ``c /\ t`` emits the constraint ``c``,
  checks the expression against ``t``, and packs the dictionary with
  ``MkCPair``. This also works below an implicit existential, as in
  ``toVec :: List a -> exists n. KnownNat n /\ Vec n a``. A value that already
  has a ``/\`` type passes through unchanged. GHC does not yet open an
  inferred ``c /\ t`` and assume ``c``, as the draft proposal asks. Use
  ``withEvidence``, ``discardEvidence`` or a match on ``MkCPair`` to use the
  dictionary. Thus the draft's recursive equation
  ``toVec (x : xs) = x :> toVec xs`` is rejected; write
  ``toVec (x : xs) = withEvidence (toVec xs) (\v -> x :> v)``.
- A binding without a signature can infer a function type whose result is an
  implicit existential. For example, ``f xs = fromList xs`` infers
  ``f :: forall a. List a -> exists n. Vec n a`` when
  ``fromList :: List a -> exists n. Vec n a``.
- A pattern synonym type cannot have an existential result type
  (``GHC-61428``). An argument of existential type is allowed.
- ``some (m n :: Nat) | Pair2 (Vec a m) (Vec a n)`` and
  ``some (m n :: Nat). Pair2 (Vec a m) (Vec a n)`` desugar right-associatively
  to nested ``GHC.Sigma.Sigma`` pairs in any type position.
- ``GHC.Sigma`` exports ``Sigma(Pair)``, ``first :: Sigma a p -> a`` with its
  body (``first (..)``),
  ``second :: foreach (p :: Sigma a b) -> b (first p)``, and
  ``withSigma :: Sigma a p -> (foreach (x :: a) -> p x -> r) -> r``.
- With :extension:`OverloadedRecordDot` (`GHC Proposal #282`), dot projection
  ``r.field`` resolves dependent record selectors and ``GHC.Sigma`` projections
  (``pkg.first`` and ``pkg.second``) by substituting ``r`` into dependent field
  result types. As for a record field, the projection needs its function in
  scope: import ``first`` and ``second`` from ``GHC.Sigma`` to write
  ``pkg.first`` and ``pkg.second``. ``r`` must be a retained index, such as a variable: a nested
  projection ``b.inner.letters`` of a dependent field is not supported yet,
  because ``b.inner`` is an ordinary selector call. Write
  ``let i = b.inner in i.letters`` instead. Dependent record update checks
  interrelated fields together.

Limits of the draft proposals
-----------------------------

:extension:`ExistentialTypes` and :extension:`ExtendedLet` follow the current
text of the unaccepted draft proposals #473 (pull request head
``72de21d16a``) and #523 (pull request head ``f7861dfa72``). Their design can
change. GHC does not yet implement these parts of draft #473:

- Opening an inferred ``c /\ t`` and assuming ``c`` anywhere in the innermost
  lambda or ``case`` (rule IGiven), and the draft's rule that rejects a
  constraint that two such assumptions can solve. This needs assumptions that
  become available after their scope starts, and a new kind of assumption in
  the constraint solver. Use ``withEvidence``, ``discardEvidence`` or a match
  on ``MkCPair``.
- ``Witness`` as a type-level function of an expression. This needs
  expressions in types. ``GHC.Exists.Witness`` is a different type: an erased
  witness token.
- An existential whose body has an unlifted kind ``TYPE rep``. The body of
  ``exists`` must have kind ``Type``. This needs a change to the Core type of
  existentials and a strict opening of a package.
- Substitution of let-bound variables in the type of a ``let`` expression
  (rule Let). For example, ``(let x = mk True in snd x) (fst (mk True))`` is
  rejected, because the two packages do not share a witness. This also needs
  expressions in types.
- The ``@Pack`` form in expressions and patterns, and ``(/\#)``. Write
  ``Pack @w`` to give a witness.

Of draft #523, GHC does not yet implement wildcards in local synonyms.

Term promotion, large eliminations, and compile-time evaluation
---------------------------------------------------------------

Under :extension:`DependentTypes`, :ghc-flag:`-fwrite-source-equations` is
enabled by default. GHC stages top-level datatypes, type families, and value
bindings in dependency SCC order so functions defined earlier in a module can
appear in later type signatures in the same module as well as across ``.hi``
interfaces (including under :ghc-flag:`-fno-code` with
:ghc-flag:`-fwrite-interface`).

A term function whose result type is ``Type`` (from ``Data.Kind``) defines a
large elimination without a separate ``type family`` declaration::

    {-# LANGUAGE DependentTypes #-}
    module LargeElim where
    import Data.Kind (Type)

    data Val = Bot | Arr Val Val

    valPred :: Val -> Type
    valPred Bot       = type ()
    valPred (Arr a b) = type (valPred a -> valPred b)

    defaultVal :: foreach (v :: Val) -> valPred v
    defaultVal Bot       = ()
    defaultVal (Arr _ b) = \_ -> defaultVal b

Each equation right-hand side writes its result type with the ``type`` herald.
GHC synthesizes a promoted closed type family for type-level calls such as
``valPred v``. Multi-argument functions (``Val -> Val -> Type``), polymorphic
list eliminations (``forall a. [a] -> Type``), and functions mutually recursive
with datatypes follow the same rule. The equations can end with a catch-all
row, such as ``g _ = Bool``. The first matching equation applies, so a call on
a rigid argument stays unreduced until an earlier equation cannot match. A
definition without patterns whose right-hand side is a function or a type
constructor applied to zero or more arguments is eta-expanded. For example, ``g :: Val -> Type`` with
``g = valPred`` behaves like ``g v = valPred v``, and ``f :: Nat -> Type``
with ``f = Fin`` behaves like ``f n = Fin n``.

A partial call at an unmatchable arrow kind is eta-expanded. For example, with
``idAt :: forall (b :: Nat %U -> Type). b Zero -> b Zero``, the argument of
``idAt @(const (Fin One))`` is checked as ``\x -> const (Fin One) x``. At a
matchable arrow kind, a partial call of a function without checked equations
is still rejected.

The parameters of a promoted function have unmatchable arrow kinds. When the
function has checked equations, GHC also accepts a type constructor or a
promoted data constructor at such a parameter and eta-expands it. For example,
with ``compM :: (Nat -> Type) -> (Nat -> Nat) -> Nat -> Type`` and
``compM f g x = f (g x)``, the type ``compM Fin Succ Zero`` reduces to
``Fin (Succ Zero)``. A call that GHC evaluates without checked equations gets
the same conversion. Its function-valued operands stay opaque during the
evaluation, and the result applies them. For example, with
``applyN :: (Nat -> Nat) -> Nat -> Nat`` and ``applyN f n = f n``, the type
``applyN Succ Zero`` reduces to ``Succ Zero``, and ``flip f2 Zero Zero`` reduces
to the call ``f2 Zero Zero``.

The export list of a function decides whether importers can reduce calls of
it in types. When a module exports ``valPred``, importers reduce ``valPred``
calls, also when the module exports ``Val`` without its constructors, or when
an equation names a type that the module does not export. The same holds for
functions that return values, such as a lookup over an indexed type. An
equation that calls another local function in a type needs that function in
the export list too.

Nonrecursive local ``let`` and ``where`` bindings in the static subset unfold
their definitions in dependent types while keeping lazy runtime sharing. This
includes checked arithmetic, constructors, and unary function compositions.
A composition can have one function, as in ``k y = s y`` or ``k = succN``. A
local function whose body applies a data constructor, such as
``h x = Succ x``, stays opaque::

    prefixed :: foreach (rows :: Nat) (cols :: Nat) -> Vec Bool (1 + rows * cols)
    prefixed rows cols =
        let cells = rows * cols
        in replicateNative (1 + cells) True

    packIso :: forall a b c.
               foreach (f :: a -> b) (g :: b -> a)
                       (h :: b -> c) (k :: c -> b)
            -> (foreach (x :: a) -> g (k (h (f x))) :~: x)
            -> (foreach (y :: c) -> h (f (g (k y))) :~: y)
            -> Iso a c
    packIso f g h k left right = MkIso @a @c to from left right
      where
        to x = h (f x)
        from = g . k

Recursive local functions and effectful bindings remain opaque term skolems.

When a closed lifted Peano datatype defines a ground ``Num`` instance with a
certified three-guard ``fromInteger`` method (guarding ``n < 0``, returning the
zero constructor at ``n == 0``, and applying the successor constructor to
``fromInteger (n - 1)``), GHC promotes nonnegative type-level numerals at that
kind directly without requiring a separate ``FromNatural`` instance::

    three   :: Vec Bool 3
    three = replicateNative 3 True

    oneMore :: foreach (n :: Nat) -> Vec Bool (n + 1)
    oneMore n = replicateNative (n + 1) True

When no certified ``Num`` instance is in scope, a library can define an
explicit ``FromNatural`` instance from ``GHC.TypeNats.Experimental`` in
``ghc-experimental``.

At the expected kind ``Int``, a numeral in a type is the promoted ``'I# n#``,
and a negative numeral is allowed (with :extension:`NegativeLiterals`). A
retained argument at an ``Int`` domain can be a numeral, also a negated one,
and its index is the same type. Equal numerals give equal indices, and
different numerals are apart. GHC Proposal #378 (section 4.9) needs this::

    data X (a :: Int) (b :: Int) = X

    data T where
      MkT :: forall (a :: Int) -> foreach (b :: Int) -> X a b -> T

    ex7 :: T -> Int
    ex7 (MkT a b x) = b          -- ex7 (MkT 1 2 X) == 2

    three :: (3 :: Int) :~: 3
    three = Refl

Where the kind is not known yet, as in ``Proxy :: Proxy 3``, the numeral
has kind ``Natural``. Write ``Proxy (3 :: Int)`` there.

GHC also evaluates closed ground calls to ordinary functions at compile time
during type checking::

    {-# LANGUAGE DependentTypes, ListTuplePuns #-}
    import qualified Data.Char
    import Data.Type.Equality ((:~:)(Refl))

    upper :: Data.Char.toUpper 'x' :~: 'X'
    upper = Refl

    total :: Prelude.sum '[2, 3, 5] :~: 10
    total = Refl

    evenSum :: Prelude.odd (Prelude.sum '[2, 3, 5]) :~: 'False
    evenSum = Refl

``base`` publishes checked character equations for ``Data.Char.toUpper``, so an
exported constraint such as ``(Data.Char.toUpper c ~ uc, KnownChar uc)`` also
reduces on concrete character arguments in downstream ``Haskell2010`` modules.
Safe Haskell rejects closed bytecode execution during type checking.

A call that GHC cannot reduce stays an opaque type that is equal only to
itself (GHC Proposal #378). This applies to a function without checked
equations, such as a partial or divergent function or a ``SOURCE`` import, to
a call that fails or exceeds the evaluation limit, and to a call that is stuck
on a rigid argument. For example, ``Proxy (loop Zero)`` is a valid type for a
divergent ``loop``. But ``pm Zero :~: Int`` has no proof for a partial ``pm``
with ``pm Zero = Int``, because the call ``pm Zero`` stays opaque.

A closed call runs the code of the module that defines the function. So in
``ghc --make``, GHC builds byte code for the home modules that a module with
:extension:`DependentTypes` imports before it checks that module, as it does
for :extension:`TemplateHaskell` with :ghc-flag:`-fprefer-byte-code`. When
GHC writes object files, it also writes the byte code of those modules to
``.gbc`` files next to their object files (or in :ghc-flag:`-gbcdir ⟨dir⟩`),
as with :ghc-flag:`-fbyte-code-and-object-code`, so a later build does not
compile them again. Under :ghc-flag:`-fno-code`, GHC writes no object files
for them. With :ghc-flag:`-fno-code` and :ghc-flag:`-fwrite-interface`, it
writes their ``.gbc`` files in the same places, so a later build does not
compile them again either. Without :ghc-flag:`-fwrite-interface`, it writes
no files for them.

When rewrite rules are enabled (:ghc-flag:`-fenable-rewrite-rules`, implied by
``-O``), a rule can change the result of a call. GHC then uses the checked
equation of an imported function only when it can check the active rules for
that function. Otherwise it reports ``GHC-83605``. A function of type
``forall a. a -> a`` with no rules, such as ``Prelude.id``, gives the same
result at every optimisation level.

A rewrite rule can make the optimised program compute a different value than
the closed call. So with :ghc-flag:`-fenable-rewrite-rules` (implied by
:ghc-flag:`-O`), GHC rejects a closed call with ``GHC-83605`` when a function
that the call or its unfoldings reach has an active ``RULES`` pragma. GHC
ignores built-in rules, rules that GHC generates (for example from
``SPECIALISE`` pragmas), rules that are never active, and rules from the
libraries that come with GHC, such as ``base``, ``containers`` and ``text``.
The interface of a function records the functions that its closed calls
reach. A module that uses the function checks them against its own rules, so
an orphan rule that only an importer sees also makes GHC reject the use. GHC
does not record functions of the libraries that come with GHC, so an
importer's orphan rule on such a function is not checked.

Exporting function bodies
~~~~~~~~~~~~~~~~~~~~~~~~~

An export list controls which function bodies other modules can use in types
(Eisenberg's thesis, section 4.4.6). An item ``f`` exports the name and the
type of ``f``. An item ``f (..)`` also exports the body of ``f``::

    {-# LANGUAGE DependentTypes #-}
    module Prev (Nat (..), prev (..), half) where

    data Nat = Zero | Succ Nat

    prev :: Nat -> Nat
    prev Zero     = Zero
    prev (Succ n) = n

    half :: Nat -> Nat
    half Zero            = Zero
    half (Succ Zero)     = Zero
    half (Succ (Succ n)) = Succ (half n)

An importer of ``Prev`` reduces ``prev (Succ n)`` to ``n``. A call of ``half``
in a type of an importer does not reduce. It is equal only to itself, so
``half n`` in the types of ``Prev`` and ``half n`` in the types of the
importer are the same type. Inside ``Prev``, ``half`` reduces as usual.

- A module without an export list exports all bodies. The item ``module M``
  for the current module ``M`` also exports the bodies of its functions.
- Only a module that enables :extension:`DependentTypes` can write
  ``f (..)`` for a function. In other modules, the export list does not
  control function bodies.
- The defining module decides. An import list or a re-export accepts
  ``f (..)``, but it cannot remove a body that the defining module exports.
  This deviates from the import side of the thesis rule. One interface
  serves all importers, and Idris 2 (``export`` and ``public export``) and
  Lean 4 (``@[expose]``) also control bodies only where a function is
  defined. Instead, :ghc-flag:`-Wmissing-body-imports` warns when a module
  uses the body of a function that it imports without ``(..)``.
  ``docs/dependent-haskell/IMPLEMENTATION-NOTES.md`` (entries B1 to B5) in the GHC
  source tree gives the reasons for these rules.
- A function that the module does not export keeps its body. An exported
  body that calls it can reduce in importers.
- The rule also applies to a function without certified equations. An
  importer does not run the code of such a function in a type, and does not
  read its unfolding, unless the defining module exports it with ``(..)``.

.. ghc-flag:: -Wexported-body-uses-withheld
    :shortdesc: warn when an exported function body uses a function whose body is not exported
    :type: dynamic
    :reverse: -Wno-exported-body-uses-withheld
    :category: warnings

    :default: on
    :since: 10.2

    In a module that enables :extension:`DependentTypes` and has an export
    list, warn when an exported body uses a function whose body is not
    exported. An exported body is the body of an item ``f (..)``, of a
    function that the module does not export, or of an instance method. The
    function whose body is not exported is a local function that the export
    list exports as ``g`` without ``(..)``, or an imported function whose
    defining module exports it without ``(..)``. Importers cannot reduce a
    call of ``f`` past the call of ``g``. Export ``g (..)`` to export its
    body. Use ``-Werror=exported-body-uses-withheld`` to reject such
    definitions, as Idris 2 does.

.. ghc-flag:: -Wmissing-body-imports
    :shortdesc: warn when a module uses the body of a function that it imports without ``(..)``
    :type: dynamic
    :reverse: -Wno-missing-body-imports
    :category: warnings

    :default: on
    :since: 10.2

    In a module that enables :extension:`DependentTypes`, warn when the module
    imports ``f`` by an import item without ``(..)``, and a type that the
    module writes uses the body of ``f``: a call of ``f`` reduces by the
    equations of ``f``, or a closed call runs the code of ``f``. The body is
    available all the same. Import ``f (..)`` to say that the module uses it.
    A use of ``f`` inside the reduction of another function does not count.
    Use ``-Werror=missing-body-imports`` to get the import rule of Eisenberg's
    thesis.

.. ghc-flag:: -Wimplicit-function-quantification
    :shortdesc: warn when a signature implicitly quantifies a variable whose kind is a function to a value kind
    :type: dynamic
    :reverse: -Wno-implicit-function-quantification
    :category: warnings

    :default: on
    :since: 10.2

    In a module that enables :extension:`DependentTypes`, warn when a
    signature without an explicit ``forall`` implicitly quantifies a type
    variable whose kind is a function kind with a value result kind, such as
    ``N -> N`` or ``Nat -> Nat -> Nat``, and applies it. Such a variable
    usually stands for a function that the module does not import::

        claim :: P (double Z) -> P (double Z)   -- 'double' is not imported

    Here ``double`` is a type variable, and the signature says nothing about
    the function ``double``. Import the function, or quantify the variable
    with an explicit ``forall``. The warning does not fire for variables whose
    result kind is ``Type``, ``Constraint`` or a kind variable, such as ``m``
    in ``m a``.

Termination of functions in types
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~

.. pragma:: TERMINATING ⟨name⟩

    :where: top-level

    Assert that the top-level function ⟨name⟩ terminates, so that GHC uses
    its equations in types although it cannot prove termination.

GHC uses the equations of a function in types only when it can prove that the
recursion terminates. The proof is size-change termination: each recursive call
must make an argument structurally smaller. A function without a proof keeps
its runtime meaning, but a call of it in a type does not reduce. It is equal
only to itself, as a ``partial def`` in Lean 4.

The pragma ``{-# TERMINATING f #-}`` asserts that ``f`` terminates, as the
pragma of the same name does in Agda. GHC then uses the equations of ``f``
in types without the termination check::

    {-# LANGUAGE DependentTypes #-}
    module Log where

    data Nat = Zero | Succ Nat

    half :: Nat -> Nat
    half Zero            = Zero
    half (Succ Zero)     = Zero
    half (Succ (Succ n)) = Succ (half n)

    {-# TERMINATING log2 #-}
    log2 :: Nat -> Nat
    log2 Zero     = Zero
    log2 (Succ n) = Succ (log2 (half n))

The argument ``half n`` is not a subterm of ``Succ n``, so without the pragma
``log2 (Succ (Succ (Succ (Succ Zero))))`` does not reduce in a type. With the
pragma, it reduces to ``Succ (Succ Zero)``.

- If the assertion is false, reduction in a type stops at the reduction-depth
  limit (``-freduction-depth``) with an error. GHC does not hang.
- The pragma changes only the termination check. A function outside the
  fragment that GHC can compile to equations still does not reduce.
- For mutually recursive functions, each function needs the pragma.
- The pragma does not make a function total for :ghc-flag:`-Wtotality`. An
  asserted function is not proved total, so the report names it as
  ``unknown``, also when the check could prove it, and so are its callers.
- The pragma is allowed under :extension:`Safe`. Its equations do not overlap,
  so a false assertion can make type checking fail, but it cannot make it
  unsound.
- The pragma also applies to a function over a scope-indexed data type, such
  as the evaluator of a typed lambda calculus. There, a case on the result of
  a recursive call can call the function again::

      {-# TERMINATING eval #-}
      eval :: Expr [] ty -> Val ty
      eval (Lam body)  = LamVal body
      eval (App e1 e2) = case eval e1 of
        LamVal body -> eval (substE LZ e2 body)
      eval TT          = TTVal

  Mutually recursive functions over such types, such as a separate ``apply``,
  are not supported yet.
- Without :extension:`DependentTypes`, GHC does not know the pragma. It warns
  under :ghc-flag:`-Wunrecognised-pragmas` and ignores it.

Type-level ``let``, ``case``, lambdas, and the ``data`` herald
--------------------------------------------------------------

Type definitions and signatures can bind intermediate types with ``let``,
branch on constructors or ground types with ``case``, and write higher-order
type lambdas::

    {-# LANGUAGE DependentTypes, TypeFamilies #-}
    module SurfaceGuide (PairUp, Payload, ByType, WithError, Result) where
    import Data.Kind (Type)
    import GHC.Matchability (U)
    import GHC.Tuple (Tuple2)

    type PairUp a = let b = Maybe a in Tuple2 b b

    type Payload b = case b of
      True  -> Int
      False -> Bool

    type ByType a = case a of
      Bool     -> Int
      Ordering -> Char

    type WithError :: Type %U -> Type
    type WithError = (\err result -> Either err result) String

    type Result = WithError (Payload 'True)

Here ``Result`` reduces to ``Either String Int``, and ``ByType Bool`` reduces
to ``Int``. With :extension:`DependentTypes` or :extension:`ExtendedLet`
(`GHC Proposal #523`_), term-level ``let`` and ``where`` blocks can also declare
nonrecursive local ``type`` synonyms that reference enclosing ``foreach``
binders::

    headSum :: foreach (n :: Nat) -> Tuple2 Int Int -> Vec Int n -> Int
    headSum n (u, v) tailVec =
      let type PairOf a = Tuple2 a a
          pair :: PairOf Int
          pair = (u, v)
          combined :: LocalVec Int
          combined = VCons (fst pair + snd pair) tailVec
      in case combined of
           VCons total _ -> total
      where
        type LocalVec b = Vec b (S n)

A local synonym can also have a lower-case name if it has no parameters, as in
``let type b = Int in (3 :: b)``. A signature in the same block that mentions
``b`` refers to the synonym and does not quantify ``b``. A top-level
``type b = Int`` is an error.

A type-level ``let`` can bind an upper-case synonym, with or without
parameters, as in ``f :: let F = Int in F -> F`` and
``g :: let Pr a = Tuple2 a a in Pr Int -> Int``. A synonym with parameters is a
type lambda (``let Pr = \a -> Tuple2 a a``), so it follows the rules of type
lambdas.

A type-level ``let`` can also match a promoted value against the sole
constructor of a regular data type and bind its fields. Write this pattern in
parentheses, as in ``let (Grid rows cols) = g in rows + cols``. Without the
parentheses, the same text defines a synonym with parameters, as the draft
proposal specifies.

A ``where`` block of type declarations can follow a signature, a type
synonym, a ``data`` or ``newtype`` declaration with ``=``, and a type
declaration can be among the constructors of a GADT. GHC changes the block
into a type-level ``let`` around the signature body, the synonym right-hand
side, or each constructor field type::

    {-# LANGUAGE DependentTypes #-}
    module WhereDecls where

    f :: Int -> c where
      c = Bool
    f n = n > 0

    data D = MkD b | MkE { field :: b } where
      b = Int

    data G where
      b = Int
      MkG :: b -> G

The declarations can mention the type variables of the declaration. A
declaration in a GADT block must have a lower-case name, and it does not
scope over the result type or the context of a constructor.

Type families under :extension:`DependentTypes` also support promoted primitive
``Char#`` literals (``'C# 'a'#`` under :extension:`MagicHash`), promoted unboxed
tuples ``(# a, b #)`` (under :extension:`UnboxedTuples`), and standalone open
type families with class constraints in their kind signatures (such as
``type ItemOf :: HasItem c => c -> Type``).

Dual to the ``type`` herald (:ref:`explicit-namespaces`), :extension:`ExplicitNamespaces`
(implied by :extension:`DependentTypes`) enables the ``data`` namespace herald
in type syntax, expressions, and patterns (`GHC Proposal #378`_ Section 4.3.4).
Writing ``data t`` resolves names in the data-constructor and term namespaces
first before falling back to the type namespace, and interprets list and tuple
brackets as promoted data constructors even under :extension:`NoListTuplePuns`::

    {-# LANGUAGE DependentTypes #-}
    import Data.Proxy (Proxy(Proxy))

    data Tag = Tag

    -- Proxy Tag selects the type Tag :: Type;
    -- Proxy (data Tag) selects the promoted constructor 'Tag :: Tag.
    tagProxy :: Proxy (data Tag)
    tagProxy = Proxy

    emptyListProxy :: Proxy (data [])
    emptyListProxy = Proxy

    pairProxy :: Proxy (data (True, False))
    pairProxy = Proxy

Inside ``data (...)``, explicit ``:: kind`` and ``@kind`` annotations switch
back to type syntax.

Typed holes, advisory totality, and companion packages
------------------------------------------------------

Under :extension:`DependentTypes`, typed holes (see :ref:`typed-holes`) inspect
local ``foreach`` runtime indices, local ``let`` and ``where`` bindings, and
GADT equality Givens:

- Built-in valid hole fits check individual in-scope identifiers, polymorphic
  constructors (such as ``Refl``), GADT constructors, and ``foreach`` functions
  at in-scope runtime term indices, including point-free ``foreach`` holes.
- When :ghc-flag:`-frefinement-level-hole-fits=⟨n⟩` is enabled, GHC splits a
  goal into typed subgoals by peeling visible function arrows, ``foreach``
  binders, and required ``forall a ->`` binders (supporting existential
  intermediate variables such as ``trans (_ :: lhs :~: b0) (_ :: b0 :~: rhs)``
  when :ghc-flag:`-fabstract-refinement-hole-fits` is also set).
- When a hole type contains a stuck promoted function application on an unsplit
  local variable, GHC suggests pattern-matching on that variable and lists its
  constructors under ``Suggested fixes``.

Dependent Haskell does not require termination by default. Authors who want
strict positivity or structural termination checks can enable
:ghc-flag:`-Wnon-positive-datatypes`, :ghc-flag:`-Wnon-total-bindings`,
the warning group :ghc-flag:`-Wtotality`, or the dump flag
:ghc-flag:`-ddump-totality`. None of these flags are enabled by
:ghc-flag:`-Wall` or :extension:`DependentTypes`.

.. ghc-flag:: -Wnon-positive-datatypes
    :shortdesc: Warn on data and newtype declarations that are not strictly positive.
    :type: dynamic
    :reverse: -Wno-non-positive-datatypes
    :category: warnings

    :default: off
    :since: 10.2

    Warn when a local ``data`` or ``newtype`` declaration contains a
    non-strictly-positive recursive occurrence. The check follows mutual
    recursion, type synonyms, container types (also from other modules),
    and the equations of closed type families, including the equations of
    a large elimination in a retained field. Two kinds of type can stand
    for the datatype itself, so the check treats them as recursive
    occurrences: an application of an open family, or of a closed type
    family without equations; and an existential type variable of a
    constructor, because a GADT index, a constraint or another field can
    make it equal to the datatype. These rules also reject some harmless
    types, such as ``forall b. Show b => MkObj (b -> String) b``. Use
    ``-Werror=non-positive-datatypes`` to reject non-positive datatypes as
    compile errors.

.. ghc-flag:: -Wnon-total-bindings
    :shortdesc: Warn on top-level bindings not verified as total.
    :type: dynamic
    :reverse: -Wno-non-total-bindings
    :category: warnings

    :default: off
    :since: 10.2

    Warn when a top-level value binding cannot be verified as ``total``
    (see :ghc-flag:`-ddump-totality`). The warning gives the reason, for
    example missing cases, a call of ``error``, recursion that does not
    decrease, a non-positive datatype, or a call of an imported function
    without totality information. Use ``-Werror=non-total-bindings`` to
    reject unverified bindings as compile errors.

.. ghc-flag:: -Wtotality
    :shortdesc: Enable -Wnon-positive-datatypes and -Wnon-total-bindings.
    :type: dynamic
    :reverse: -Wno-totality
    :category: warnings

    :default: off
    :since: 10.2

    Warning group enabling both :ghc-flag:`-Wnon-positive-datatypes` and
    :ghc-flag:`-Wnon-total-bindings`. Pass ``-Werror=totality`` to turn both
    checks into compile errors.

.. ghc-flag:: -ddump-totality
    :shortdesc: Dump totality classifications for top-level bindings.
    :type: dynamic
    :category: debugging

    :default: off
    :since: 10.2

    Inspect local algebraic datatypes and zonked top-level value bindings and
    dump one classification line per binding (plus any non-positive local
    datatypes) through GHC's standard dump output. The dump is advisory: it
    never fails compilation under :ghc-flag:`-Werror`, and it does not alter
    Core conversion, optimization, or ``.hi`` interface files.

    GHC recomputes the top-level call graph across signed and unsigned bindings
    and checks pattern-match coverage privately without requiring
    :ghc-flag:`-Wincomplete-patterns`. The coverage check also covers record
    updates, and it does not use ``COMPLETE`` pragmas, because GHC does not
    verify them. GHC classifies each binding into one of two categories:

    - ``total``: for total arguments, the binding gives a total result. A
      function argument is total when it gives total results for total
      arguments, so ``apply f x = f x`` is total. The check works on the
      desugared Core of the binding. Its matches must cover every case. It
      must not call a function that fails, such as ``error``, or use a
      non-positive datatype, an unsafe primitive operation or a foreign
      function. Its recursion, including mutual recursion and recursion
      through local helpers, must pass the size-change termination test of
      Lee, Jones and Ben-Amram (POPL 2001). A recursive call decreases when
      an argument is a strict part of a constructor pattern of the caller.
    - ``unknown (<reason>)``: GHC could not verify the binding. The reason
      names the first cause, such as ``missing cases: B``,
      ``calls ‘error’``, ``recursion does not decrease: ‘f’ -> ‘f’``, or
      ``calls ‘g’, which is not total``, and the source position of the
      call when there is one.

    A function that is the head of a ``RULES`` pragma of the module is
    ``unknown``, because GHC does not check that a rule keeps the value of
    a call. GHC trusts the rules that are never active and the rules of its
    boot libraries.

    A call of an imported function uses the verdict that its module
    recorded with :ghc-flag:`-fwrite-totality`. A function of a module
    that recorded no verdicts, or of a ``{-# SOURCE #-}`` import, makes
    the caller ``unknown``. A function whose result is a type is
    ``total`` when GHC certifies its equations for use in types, because
    the certification checks that they terminate. Instances are not checked
    yet, so a binding that uses one is ``unknown``. The check does not check
    productivity: ``ones = 1 : ones`` is ``unknown``.

Standard GHC plugins (:ghc-flag:`-fplugin=⟨module⟩`) work with
:extension:`DependentTypes`: source, renamer, splice, driver, interface,
typechecker (``tcPlugin``), defaulting, and hole-fit plugins run normally, and
``installCoreToDos`` Core-to-Core passes execute under Dependent Core Lint
before post-optimization source-equation verification. A term call in a type
that GHC cannot reduce elaborates to a deterministic equationless closed type
family (``U:<name>``), so a ``TcPlugin`` can inspect the call (see
:ref:`type-family-rewriting-with-plugins`). Only active ``latePlugin`` hooks,
profiling, and JavaScript code generation reject native dependent Core.

Three external companion packages provide standard data structures, testing, and
proof search on top of :extension:`DependentTypes`:

- ``dependent-base`` (`TharkunAB/dependent-base <https://github.com/TharkunAB/dependent-base>`_):
  standard library modeled on ``linear-base``, reusing ``base`` runtime types
  without wrapper allocation and providing ``Prelude.Dependent``,
  ``Data.{Nat,Fin,Vec,List,Sigma,Exists,Type.Equality}.Dependent``,
  ``Data.Decision``, and ``Data.{Nat,List,Vec}.Dependent.Properties``.
- ``dependent-obs-eq`` (`TharkunAB/dependent-obs-eq <https://github.com/TharkunAB/dependent-obs-eq>`_):
  typechecker plugin (``-fplugin=Dependent.Plugin.ObsEq``) and library
  (``Dependent.ObsEq``) for bounded QuickCheck observational-equivalence testing
  (``obsEq``) and counterexample shrinking on uninterpreted open term calls.
- ``dependent-proof-search`` (`TharkunAB/dependent-proof-search <https://github.com/TharkunAB/dependent-proof-search>`_):
  ``HoleFitPlugin`` (``-fplugin=Dependent.Plugin.ProofSearch``) providing
  bounded backward-chaining proof synthesis and congruence/transitivity subgoal
  refinement hole fits.

Implied extensions, reserved keywords, and diagnostics
------------------------------------------------------

:extension:`ExistentialTypes` and :extension:`ExtendedLet` imply
:extension:`RequiredTypeArguments` and enable
:ghc-flag:`-fwrite-source-equations` unless
:ghc-flag:`-fno-write-source-equations` is given. :extension:`DependentTypes`
implies :extension:`ExistentialTypes`, :extension:`ExtendedLet`,
:extension:`GADTs` (which implies :extension:`GADTSyntax` and
:extension:`MonoLocalBinds`), :extension:`DataKinds`, :extension:`PolyKinds`,
:extension:`TypeOperators`, :extension:`RankNTypes` (which implies
:extension:`ExplicitForAll`), :extension:`ScopedTypeVariables`,
:extension:`TypeApplications`, :extension:`TypeAbstractions`,
:extension:`StandaloneKindSignatures` (which disables :extension:`CUSKs`),
:extension:`EmptyCase`, :extension:`Modifiers`,
:extension:`RequiredTypeArguments`, and :extension:`ExplicitNamespaces`. It
does not imply :extension:`NoListTuplePuns`. A later ``No...`` flag or pragma
overrides any implied extension. :extension:`DependentTypes` also
permits unsaturated type-family and type-synonym applications at unmatchable
arrow kinds without implying :extension:`TypeFamilies` or
:ghc-flag:`-fprint-explicit-matchabilities`.

When these extensions are disabled, ``foreach``, ``exists``, and ``some``
remain ordinary identifiers::

    foreach :: a -> a
    foreach x = x

When :extension:`DependentTypes`, :extension:`ExistentialTypes`, or
:extension:`ExtendedLet` is enabled, GHC reserves ``foreach`` as a keyword
(and reserves ``∏`` when :extension:`UnicodeSyntax` is also enabled).
``exists`` and ``some`` are keywords only in type syntax. In term syntax they
remain ordinary identifiers, so ``import Control.Applicative (some)`` and a
function named ``exists`` keep working::

    {-# LANGUAGE DependentTypes #-}
    import Control.Applicative (some)
    import GHC.Types (List)

    digits :: Maybe (List Int)
    digits = some Nothing

A type variable cannot be named ``exists`` or ``some``.

With :ghc-flag:`-fwrite-ide-info`, ``.hie`` files record retained binder
visibilities, runtime index references, and opaque call indices.

Primary diagnostic codes for dependent definitions and term promotion:

- ``GHC-83605``: invalid dependent binder domain, unsupported retained pattern or
  application outside the static subset, unsigned retained function alias, or
  a checked equation or closed call that an active rewrite rule can change.
- ``GHC-43582``: dependent quantifier used in an unsupported type context.
- ``GHC-68947`` and ``GHC-64152``: a term or callback in a type needs checked
  source equations where an opaque call is not allowed, for example under
  :extension:`Strict`, with HPC, or with a ``SPECIALISE`` pragma for the
  function.
- ``GHC-70565`` and ``GHC-70566``: compile-time term evaluation failed, and
  the call cannot be an opaque type, for example because its result kind is
  not lifted.
- ``GHC-27432``: invalid use of ``GHC.Exists.Pack``, such as ``Pack`` without
  an explicit existential type, with the wrong arguments, or without
  :extension:`ExistentialTypes`.
