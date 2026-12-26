# Agent decisions

Append-only. Each entry is a call an agent made in pencil: a default it took
under the one-way-door test, with its undo. Written by `agent-decision`; the
heading is the UTC stamp, so `agent_decisions.md#<stamp>` links one entry.

### 20261226t184925z
- The local check replays our own modules with leanchecker; lake check, which replays Mathlib's imports too and refuses every sorry, is behind a flag. Known sorries are listed in known-sorries.txt and pass. Undo: make --lake-check the default in scripts/check.py ([#2](https://github.com/mark-brannan/complexity/pull/2))
