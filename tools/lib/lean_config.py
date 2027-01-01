"""The Lean tools' settings: tools/config.json, then the shared config.json of
mark-brannan/claude (its lib/config.py), which holds what they share with the
tools there: queues, records, the state repo. Stdlib only.
"""
from pathlib import Path

import config
from config import ConfigError  # noqa: F401  callers catch it from here

OWN = (str(Path(__file__).resolve().parent.parent / "config.json"),)


def get(key):
    """The value at a dotted key; ConfigError when neither file has it, or the tools' own cannot be read."""
    config.load(OWN)
    try:
        return config.get(key, OWN)
    except ConfigError:
        return config.get(key)
