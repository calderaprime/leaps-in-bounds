# General notes

## SAT refutations as Lean proofs

For nonexistence proofs that split into cases, each a propositional formula refuted by a solver. Used for cubic graphs in [degree-diameter.md](degree-diameter.md); code and clause families are in [cubic-diameter-lean](https://github.com/calderaprime/cubic-diameter-lean).

- **No checker in Lean.** Prove in Lean that every object gives an assignment satisfying the clauses. Then each learned clause of the trimmed LRAT proof (CaDiCaL, `lrat-trim`) becomes a theorem whose proof term applies its hints, so the kernel checks every step without `native_decide` (about 4 bytes of source per hint, compressed). Far over the size limit: attest.
- **Checking many steps.** A small program with Lean's kernel linked in, which builds the proof terms and hands them to the kernel without the elaborator, needed about a tenth of the time of `lean` followed by `leanchecker`: 7.4 billion hints in 3 hours with 8 processes.
- **A second kernel.** nanoda can take such a theorem in pieces, with little memory: theorems of earlier pieces are axioms of the next, and a last pass compares each of these axioms with the statement proved.
- **Better facts before more computing.** Facts implied by the problem but costly to derive by resolution make refutations shorter, and each is proved only once. For cubic graphs: a property excluded by an earlier case is absent from every shortest cycle near the root, not only from the given one (30 to 100 times fewer hints in the last cases of girth 9); symmetric nodes ordered by their distances to the ends of the case's property (a factor of 2 or more); a counting identity for the distance layers around a vertex (2).
- **Splitting.** After a timeout, split several levels down the harder branch before running again. Giving every node on the way a full run took about 6 times as long.
- **Size.** For cubic graphs of diameter 5, each step of 2 in the order made the refutations 10 to 40 times larger.
