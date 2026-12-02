"""Verify the last one-principal slice after reserving disjoint DCF costs."""

from pathlib import Path

from HoldenChambers import verify_chambers
from IsoclinicGlobal import require


AXES = (0, 3, 4, 5, 9, 10)


def verify_disjoint_chamber(sections, known, representative=None, actions=None):
    verified = verify_chambers(sections, known, representative, actions,
                               source=Path(__file__).with_suffix(".json"), expected={6: 1})
    require(verified == {AXES}, "The checker must cover the stated contact class")
    return verified
