#!/usr/bin/env python3
# Tests for lean_config.py. Run: python3 tools/lib/lean_config.test.py
import json
import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.dont_write_bytecode = True
sys.path[:0] = [str(Path(__file__).resolve().parent), os.path.expanduser("~/.claude/lib")]
import lean_config  # noqa: E402


class GetTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        own, shared = Path(tmp.name) / "own.json", Path(tmp.name) / "shared.json"
        own.write_text(json.dumps({"limits": {"a": 1}}))
        shared.write_text(json.dumps({"limits": {"a": 2, "b": 3}}))
        real = lean_config.config.get
        for target, name, new in ((lean_config, "OWN", (str(own),)),
                                  (lean_config.config, "get", lambda key, places=(str(shared),): real(key, places))):
            p = mock.patch.object(target, name, new)
            p.start()
            self.addCleanup(p.stop)

    def test_the_tools_own_file_wins_and_the_shared_one_fills_in(self):
        self.assertEqual([lean_config.get("limits.a"), lean_config.get("limits.b")], [1, 3])

    def test_a_key_in_neither_is_an_error(self):
        with self.assertRaises(lean_config.ConfigError):
            lean_config.get("limits.c")

    def test_an_own_file_that_is_broken_or_missing_is_an_error_not_the_shared_value(self):
        for text in ("{ broken", None):
            with self.subTest(text=text), tempfile.TemporaryDirectory() as d:
                own = Path(d) / "own.json"
                if text:
                    own.write_text(text)
                with mock.patch.object(lean_config, "OWN", (str(own),)), self.assertRaises(lean_config.ConfigError):
                    lean_config.get("limits.b")


class ShippedTest(unittest.TestCase):
    def test_every_loop_names_a_record_and_a_queue_the_shared_config_has(self):
        for name, loop in lean_config.get("loops").items():
            if name != "source":
                lean_config.get(f"records.{loop['record']}")
                lean_config.get(f"queues.{loop['queue']}")


if __name__ == "__main__":
    unittest.main()
