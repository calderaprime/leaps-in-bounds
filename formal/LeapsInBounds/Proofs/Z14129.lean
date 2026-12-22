/- Upper bound z(14,14;4,4) <= 129.

Proof outline: case split on minimum line degree; profile exclusions
for the hard degree profiles are computer-checked in the submodules
under `Z14129/` (family/chunk modules, Assembly* case analysis, and
the generated `Merged` module ending in `Hs88.upper129_mask`, the
bound in row-mask form). This file is the bridge from row masks to
the `Fin 14 -> Fin 14 -> Bool` statement.

Two submodules (`AssemblyInv`, `Merged`) are generated at elaboration
time from compressed blobs (see `Z14129.GenMod` for the decoder and
format) purely to fit the 500 kB evidence cap, in the spirit of
BookRamseyMore (#589) and B315 (#641): the decoded text is ordinary
Lean source, elaborated as if written in place, and every resulting
declaration is replayed by the kernel checker. All other submodules
are plain readable source. No `sorry`, no `native_decide`; only the
standard axioms.

Found and formalized with AI assistance (ChatGPT, Muse, Gemini,
Claude), directed by Moshe Barak; preprint DOI 10.5281/zenodo.25423323,
independently confirmed by Robert Foster
(github.com/capnrob97/zarankiewicz-14x14). -/
import LeapsInBounds.Statements.Zarankiewicz
import LeapsInBounds.Proofs.Z14129.Bridge
import LeapsInBounds.Proofs.Z14129.Merged

namespace LeapsInBounds.Proofs.Z14129

theorem upper_14_4_129 : LeapsInBounds.Zarankiewicz.UpperBound 14 4 129 :=
  Hs89.upper_14_4_129_of_mask Hs88.upper129_mask

end LeapsInBounds.Proofs.Z14129
