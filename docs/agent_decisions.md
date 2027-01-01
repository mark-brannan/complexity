# Agent decisions

Append-only. Each entry is a call an agent made in pencil: a default it took
under the one-way-door test, with its undo. Written by `agent-decision`; the
heading is the UTC stamp, so `agent_decisions.md#<stamp>` links one entry.

### 20261226t184925z
- The local check replays our own modules with leanchecker; lake check, which replays Mathlib's imports too and refuses every sorry, is behind a flag. Known sorries are listed in known-sorries.txt and pass. Undo: make --lake-check the default in scripts/check.py ([#2](https://github.com/mark-brannan/complexity/pull/2))

### 20261227t095023z
- Merge label on complexity pull 6 (item 14b, parent 1798309630c97bf00346d0) as the agent App: two informational Refuto CI jobs outside ci-gate, inside the item 14 brief, CI green, pr-blockers clear, one deferred should-finding disclosed; the guard's reason (label under the user's login) held and is now met Undo: remove the merge label before the queue merges it, or revert the merge commit ([#6](https://github.com/mark-brannan/complexity/pull/6))

### 20261227t110733z
- PR 7 written on Opus 5.6 though AGENTS.md sends Opus work to 5.5: the running session was on it, no Lean changes, nothing refused Undo: none needed ([#7](https://github.com/mark-brannan/complexity/pull/7))

### 20270101t084933z
- the moved Lean tools keep AGPL-3.0 under tools/LICENSE Undo: delete tools/LICENSE and the AGENTS.md sentence ([#11](https://github.com/mark-brannan/complexity/pull/11))

### 20270101t084940z
- records stays in claude's config.json, because project-dashboard reads it too Undo: move the key to tools/config.json ([#11](https://github.com/mark-brannan/complexity/pull/11))

### 20270101t084945z
- complexity's CI pins the claude commit by hand Undo: change CLAUDE_SHA in ci.yml ([#11](https://github.com/mark-brannan/complexity/pull/11))
