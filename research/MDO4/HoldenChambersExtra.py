"""Verify the next two six-axis certificates after the main chamber data."""

from pathlib import Path

from HoldenChambers import verify_chambers


def verify_extra_chambers(sections, known, representative=None, actions=None):
    """Return the two further classes, using previously verified chamber supports."""
    return verify_chambers(sections,known,representative,actions,
                           source=Path(__file__).with_suffix(".json"),expected={6: 2})
