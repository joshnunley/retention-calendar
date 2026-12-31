# Retention calendar

Lean companion to *Testing exponential retention with an unknown floor in three visits per person*.

Every numbered statement of the paper is proved in Lean. The running time in Theorem 1.1 is proved as a polynomial bound on the number of integer operations times the square of their digit length, and the last step to a machine model is argued only in the paper. The statements hold for populations of people with arbitrary floors and arbitrary laws of retention factors, and for prescheduled experiments with random coins. The statements are collected in [Main.lean](Retention/Main.lean).

| Paper | Declaration | Conclusion |
| --- | --- | --- |
| Theorem 1.1 | `three_visits` | The worst best error on the scheduled triples controls the error of **one fit on the whole menu**, with factor 10,000. The three-visit schedule has a test with both errors below 1/3, with the stated numbers of people, visits and answers. Neither two menu dates per person nor local triples suffice. |
| Theorem 1.2 | `two_answers` | Exact laws of answer pairs on the menu determine whether the null holds. Pairs at one delay do not. With at most two answers per person at least γ⁴L²/(36ε⁴) people are needed. |
| Lemma 2.1 | `lemma_matching` | Any two dates can be matched by one admissible curve. |
| Lemma 2.2 | `lemma_increments` | The determinant is nonnegative, vanishes at delay 1 only under an exact menu fit, and bounds the distance to the fits from below. |
| Lemma 4.1 | `slopes` | The normalized maps are nondecreasing and Lipschitz, with the stated bounds on the derivative. |

* [Proof guide](PROOFS.md) connects each section of the paper to the declarations, explains the model of the experiment and names what remains written.
* [Reproduction](VERIFY.md) explains the pins, controls, fresh compilation and kernel replay.
* [Statements](evidence/statements.txt) and [dependency report](evidence/dependencies.txt) are checked during replay.

With the pinned dependencies available, run

```sh
lake env python3 verify.py
```

The public declarations are in the namespace `Retention`. The decision rule of the finite test is the function `accepts` on integers in [FiniteTest.lean](Retention/FiniteTest.lean). Lean proves its error probabilities, a bound on the size of every integer in it and a polynomial bound on the number of operations. The project is a proof companion. It is not software for running a study.

OpenAI Codex (GPT-6) developed the mathematics and the written proofs under the author's direction. Claude (Anthropic) formalized the experiment with many people, Lemmas 2.1 and 2.2, the derivatives in Lemma 4.1, the finite test and the lower bounds in Lean (25 of 42 modules), working from the written proofs by Codex, which also wrote the remaining modules.
