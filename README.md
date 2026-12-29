# Retention calendar

Lean companion to *Testing exponential retention with an unknown floor in three visits per person*.

For one person's curve, a different fitted floor and rate may be chosen on each scheduled triple. This project proves that the worst of those best errors controls the error of **one fit on the whole menu**, with factor 10,000. It also proves the pointwise implication used to allocate cohorts.

* [Proof guide](PROOFS.md) connects the argument in Sections 1, 2, 4 and 5 to the declarations and identifies the written steps.
* [Reproduction](VERIFY.md) explains the pins, controls, fresh compilation and kernel replay.
* [Statements](evidence/statements.txt) and [dependency report](evidence/dependencies.txt) are checked during replay.

With the pinned dependencies available, run

```sh
lake env python3 verify.py
```

For the result itself, see [CalendarLoss.lean](Retention/CalendarLoss.lean). The public declarations are in the namespace `Retention`.

| Declaration | Conclusion |
| --- | --- |
| `calendar_witness` | Separate fits at tolerance δ give one admissible fit at tolerance 10000δ. |
| `calendar_bound` | The actual minimum error on the menu is at most 10000 times the largest minimum on a scheduled triple. |
| `bad_triple` | Whole-menu error at least e/2 implies error at least e/20000 on some scheduled triple. |

The result applies to an arbitrary probability measure of retention factors on the closed unit interval, including mass at one. The experiment with multiple people, its statistical guarantees, the bit complexity and the lower bounds remain written. The Lean project is a proof companion and supplies no implementation of a participant test.
