# AGENTS.md

Complexity theory in Lean 4. So far, one package: `walkthrough/`, a first tour
of Lean that ends at Boolean circuits.

## Commands

```bash
cd walkthrough && lake build   # checks every proof
```

`walkthrough/lean-toolchain` pins the Lean version; `elan` installs it on the
first build.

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
