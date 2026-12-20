# Verification

The public declaration adds only `TerminalCuspAtlas hr period hp U T`
to the original three-dimensional conclusion. `check_statement.py`
compares the theorem signatures exactly, including the order of every
hypothesis and quantifier. Lean checks the projection to the original
statement in `TerminalNative3Projection.lean`.

`TerminalAtlasAudit.lean` enumerates declarations starting from the
actual public theorem and inspects declaration types and proof terms.
The only axioms allowed are `propext`, `Classical.choice`, and
`Quot.sound`. The check rejects an injected dependency on a fresh axiom
and an injected proof placeholder in separate negative controls.

The fresh atlas build reuses the previously rebuilt pinned base,
native3 and Mathlib dependencies, but does not reuse any atlas
`.olean` files. See `clean-check.log` for its result.
