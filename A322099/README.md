# OEIS A322099 · Modular Lean proof for review

**Claim.** For every integer $n>7$, there is a permutation $p$ of $1,\ldots,n$ with $p_1<p_n$ and

$$\sum_{i=1}^{n-1} \frac{1}{p_i^2-p_{i+1}^2}=0.$$

[Statement.lean](Statement.lean) states the result explicitly in Lean 4.33.1 using two inverse maps on `Fin n` and an exact rational sum. [Kernel.lean](Kernel.lean) contains the mathematical proof and the verified certificate checker. [Aggregate.lean](evidence/Aggregate.lean) joins all 12,712 base cases, with no unproved finite premises. The sources of the 1,768 case modules are regenerated from compact inputs below. The final statement and aggregate passed locally with only `propext`, `Classical.choice`, and `Quot.sound`. See [the final axiom report](evidence/Statement.log), [aggregate report](evidence/Aggregate.log), and [source manifest](evidence/verified.json).

This is a review branch. The [registered statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a322099.lean) wraps bijectivity in `Equiv.Perm` and uses `Finset.sum`. This build uses Std and `List.range`. The Mathlib adapter in adapter.txt is untested. No official checker verdict, acceptance, independent peer review, or priority is claimed.

## Verify

The following commands run from this A322099 directory. Use Lean 4.33.1. The full reconstruction additionally uses Python 3.12 with the standard library and GNU g++ 14.2.0 on x86-64 Debian Linux (Debian 14.2.0-19). The search uses libstdc++ shuffle and unordered_map iteration, so a different standard library can produce a different certificate. The script checks the expected digest before proceeding.

For a quick independent test, the self-contained [sample](A322099-12719.lean) proves all sizes $12719+6720t$ for natural $t$.

```sh
lean -j1 A322099-12719.lean
```

For the full theorem, allow several GB of disk and RAM. The two generation commands produce the data and compare all generated Lean sources with the checked digests. The two following commands check the modular proof and the explicit theorem.

```sh
sh regenerate.sh
python3 materialize.py
python3 replay.py --jobs 5
LEAN_PATH=proof/compiled lean -j1 Statement.lean
```

Five workers were used on a machine with about 10 GB RAM. Use fewer workers for smaller machines. The final local verification run took about 27 minutes with 55 previously checked case modules reused. A clean replay can take longer. A high open-file limit may be needed for the aggregate import (the original machine had 16,384). To review the generated modules manually, compile Kernel first, then the Cases files independently, then Aggregate, then Statement. The replay script uses Lean with `-j1 -s 65536`. It reads the generated Lean files and verifies source digests. It does not use the search programs during proof checking.

For resumable verification after `sh regenerate.sh`, an alternative to materialize and replay is:

```sh
python3 run.py --all --jobs 5
LEAN_PATH=build lean -j1 Statement.lean
python3 validate.py
```

For an example after regeneration, `python3 example.py 12720 --print` prints a witness and checks it with rational arithmetic. `python3 codec.py` independently audits the encoded records. The decoded stream has 142,028,824 bytes and SHA-256 `ca555b2b5e85fb629cc23c1afd71ff4080e96d9406352d2eb12aacd6e5004a29`. The search code, audit, hashes, and logs do not enter the theorem as hypotheses.

## Argument

1. Group directed edges by common midpoint. If the reciprocals of the signed half-differences sum to zero, the whole packet contributes zero after affine placement. The cap contains 1,050 paths formed from 42 matched pairs and 25 path templates per pair.
2. Wrap each path in two eight-row strips, retaining a fresh cap inside. The expanded paths have the same first and last labels as before, so every edge between items is preserved. Their internal weights again sum to zero. Their vertices add exactly the next 6,720 labels with multiplicity one. See `Sun.vertices`, `Sun.ends`, `Sun.old_zero`, `Sun.full_zero`, and `Sun.step6720`.
3. Check ordinary permutations for sizes 8 to 5,999 and orders of paths and singletons for sizes 6,000 to 12,719. Each compressed seed proves its entire progression by `Sun.from_seed`. The interval covers a full period.
4. A bit mask plus a length proof certifies coverage with no duplicate labels. A scaled integer fee includes a penalty for any inexact division, larger than the total allowed for the whole path. `Sun.legal` and `Sun.pathSound` establish the exact rational identity. Every generated case uses `decide +kernel`. `Sun.complete` joins the two intervals and `Sun.toIndexed` converts the list witness to a bijection.

## Attribution

Submitted for review by @JadynSopha with OpenAI Codex assistance. The 84-index matching and period-eight moves are from @jaykobdetar's A322099 project note. The conjecture is due to Zhi-Wei Sun. See [OEIS A322099](https://oeis.org/A322099), [arXiv:1811.10503](https://arxiv.org/abs/1811.10503) and [the project entry](https://lefttosolve.com/p/oeis-a322099). The registered Lean statement credits @Lenqth.
