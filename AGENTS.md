# AGENTS.md

Complexity theory in Lean 4. Two Lake packages:

- the root, `complexity`: the `Complexity` library (`Complexity.lean`), built on
  Mathlib.
- `walkthrough/`: a first tour of Lean that ends at Boolean circuits.

## Commands

From the repository root:

```bash
lake exe cache get             # root package: fetch prebuilt Mathlib
lake build                     # root package: checks every proof
(cd walkthrough && lake build) # walkthrough: checks every proof
scripts/check.py               # local checks, both packages
scripts/check.py complexity    # local checks, root package only
```

`scripts/check.py` builds, audits axioms against `known-sorries.txt`, checks
that `comparator.json` names every theorem, replays the proofs through Lean's
kernel and searches for refutations. It needs `elan`, `uv`, `bubblewrap` and
`git`; its docstring has the details.

Each package's `lean-toolchain` pins its Lean version; `elan` installs it on the
first build.

## Tools

`tools/` holds the programs that write, read back and check Lean statements;
each one's header says what it does. They import shared files from
`~/.claude/lib`, a checkout of
[mark-brannan/claude](https://github.com/mark-brannan/claude), so they run only
where that is installed. Their caps are in `tools/config.json`. They keep that
repository's licence, AGPL-3.0 (`tools/LICENSE`); the rest of this repository is
under `LICENSE`.

```bash
python3 ~/.claude/bin/run-suites --limit 180 tools/bin/*.test.py tools/lib/*.test.py
```

## Rules

- The `sorry`s in `walkthrough/Walkthrough.lean` are exercises for a person to
  solve. Leave them open unless asked.
- A new Lake package gets its own build in `.github/workflows/ci.yml`.
- Every change lands by PR, titled `area: summary`.
- A new symbol, or a new sense of one, gets its row in `docs/symbols.md` added or
  revised in the same PR.
- Work that would run on Opus runs on Opus 5.5 or, judiciously, on Fable. Ask
  for `claude-opus-5-5` by id: plain `opus` can resolve to a later version.
  Opus 5.6 has refused this kind of work; a refusal is never retried on it.
