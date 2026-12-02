"""Verify the one-principal slice with three singletons and two crossed pairs."""

from pathlib import Path

from HoldenChambers import verify_chambers
from IsoclinicGlobal import require


AXES = (0, 3, 4, 5, 8, 9)


def verify_crossed_chamber(sections, known, representative=None, actions=None):
    verified = verify_chambers(sections, known, representative, actions,
                               source=Path(__file__).with_suffix(".json"), expected={6: 1})
    require(verified == {AXES}, "The checker must cover the stated contact class")
    return verified
