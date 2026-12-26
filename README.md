# Exhaustive checks on mixed coordinates

Jin Xu · [Subgroup Permutability in Generalized Dicyclic Groups and Parity Limits](https://doi.org/10.5281/zenodo.25646228) · [ORCID](https://orcid.org/0009-0006-3097-0405)

Additional proof snapshot for preprint v1. These files extend the Lean proofs available in the original archive.

Completeness and distinctness of the enumerated subgroup masks, coordinates, indices and full histograms.

Lean 4.37.1 with Std. Run `lake build Solution` and `lake comparator --json`.
Solution contains complete proofs for the statements listed below.
Challenge contains only statements with placeholders and their underlying definitions.
The comparator checks the named types and the actual proofs. A preflight is separate from registration.
Jin Xu planned the research, participated in formalization and checked the results. OpenAI Codex assisted in mathematical reasoning, writing, Lean proofs, testing and statement preparation.

## Targets for comparison

### Groups

[Dicyclic.Inversion.Base.minus](Foundations.lean#L637), [Dicyclic.Inversion.Projection.label_eq_iff](Foundations.lean#L1016), [Dicyclic.Inversion.Base.int_mem](Foundations.lean#L1097), [Dicyclic.Inversion.Base.join](Foundations.lean#L1186), [Dicyclic.Inversion.Base.join_le_iff](Foundations.lean#L1201)

### GroupTypes

[Dicyclic.Types.prune](Foundations.lean#L2148), [Dicyclic.Types.masks_cover](Foundations.lean#L2182), [Dicyclic.Types.positive](Foundations.lean#L2208), [Dicyclic.Types.Iso.order_eq](Foundations.lean#L2315), [Dicyclic.Types.order_strict](Foundations.lean#L2354), [Dicyclic.Types.rep_tag](Foundations.lean#L2391), [Dicyclic.Types.order_tag](Foundations.lean#L2397), [Dicyclic.Types.index_tag](Foundations.lean#L2402), [Dicyclic.Types.below_iff](Foundations.lean#L2408), [Dicyclic.Types.index_divides](Foundations.lean#L2411), [Dicyclic.Types.homogeneous](Foundations.lean#L2421)

### CyclicLimits

[Dicyclic.CyclicLimits.cons_surj](FoundationsB.lean#L4344)

### MixedChecksArithmetic

[Dicyclic.MixedChecks.sigma_cast](FoundationsB.lean#L9202), [Dicyclic.MixedChecks.S_eq](FoundationsB.lean#L9211), [Dicyclic.MixedChecks.meet_eq](FoundationsB.lean#L9214), [Dicyclic.MixedChecks.cut_cast](FoundationsB.lean#L9220), [Dicyclic.MixedChecks.second_cast](FoundationsB.lean#L9230), [Dicyclic.MixedChecks.S_left](FoundationsB.lean#L9258), [Dicyclic.MixedChecks.S_swap](FoundationsB.lean#L9261), [Dicyclic.MixedChecks.meet_left](FoundationsB.lean#L9264), [Dicyclic.MixedChecks.meet_S](FoundationsB.lean#L9271), [Dicyclic.MixedChecks.first_cast](FoundationsB.lean#L9283), [Dicyclic.MixedChecks.moment_cast](FoundationsB.lean#L9296)

### MixedChecksClosure

[Dicyclic.MixedChecks.seek_sound](Solution.lean#L55), [Dicyclic.MixedChecks.translate_bit](Solution.lean#L74), [Dicyclic.MixedChecks.closed_bit](Solution.lean#L91), [Dicyclic.MixedChecks.closed_zero](Solution.lean#L104), [Dicyclic.MixedChecks.closed_add](Solution.lean#L108), [Dicyclic.MixedChecks.extended](Solution.lean#L117), [Dicyclic.MixedChecks.complete](Solution.lean#L137), [Dicyclic.MixedChecks.ascending](Solution.lean#L169), [Dicyclic.MixedChecks.contains_double](Solution.lean#L185)

### MixedChecksCoverage

[Dicyclic.MixedChecks.covered_first](Solution.lean#L244), [Dicyclic.MixedChecks.covered_last](Solution.lean#L245), [Dicyclic.MixedChecks.coverage](Solution.lean#L247)

### MixedChecksPairs

[Dicyclic.MixedChecks.lists_valid](Solution.lean#L282), [Dicyclic.MixedChecks.tests](Solution.lean#L285)

### MixedChecksEncoding

[Dicyclic.MixedChecks.plus_bound](Solution.lean#L310), [Dicyclic.MixedChecks.decode_add](Solution.lean#L318), [Dicyclic.MixedChecks.decode_inj](Solution.lean#L338), [Dicyclic.MixedChecks.decode_onto](Solution.lean#L358), [Dicyclic.MixedChecks.decode_zero](Solution.lean#L373), [Dicyclic.MixedChecks.doubled](Solution.lean#L376), [Dicyclic.MixedChecks.double_value](Solution.lean#L384), [Dicyclic.MixedChecks.exponent_four](Solution.lean#L388), [Dicyclic.MixedChecks.represented_base](Solution.lean#L398), [Dicyclic.MixedChecks.bit_bound](Solution.lean#L408), [Dicyclic.MixedChecks.represented_bit](Solution.lean#L411), [Dicyclic.MixedChecks.represented_inj](Solution.lean#L418), [Dicyclic.MixedChecks.pack_bit](Solution.lean#L435), [Dicyclic.MixedChecks.pack_bound](Solution.lean#L453), [Dicyclic.MixedChecks.represented_onto](Solution.lean#L463)

### MixedChecksMoments

[Dicyclic.MixedChecks.moments_left](Solution.lean#L493), [Dicyclic.MixedChecks.moments_right](Solution.lean#L496), [Dicyclic.MixedChecks.bins_all](Solution.lean#L499)

### MixedChecksTypes

[Dicyclic.MixedChecks.types_left](Solution.lean#L511), [Dicyclic.MixedChecks.types_right](Solution.lean#L514), [Dicyclic.MixedChecks.degrees_all](Solution.lean#L517)

### MixedChecks

[Dicyclic.MixedChecks.checked](Solution.lean#L546), [Dicyclic.MixedChecks.rational_test](Solution.lean#L555), [Dicyclic.MixedChecks.mixed_sample](Solution.lean#L566), [Dicyclic.MixedChecks.mixed_checks](Solution.lean#L577), [Dicyclic.MixedChecks.direct_checks](Solution.lean#L589), [Dicyclic.MixedChecks.elementary_checks](Solution.lean#L600)

### MixedChecksDirect

[Dicyclic.MixedChecks.fin_sum](Solution.lean#L636), [Dicyclic.MixedChecks.represented_count](Solution.lean#L645), [Dicyclic.MixedChecks.represented_index](Solution.lean#L665), [Dicyclic.MixedChecks.shift_bound](Solution.lean#L671), [Dicyclic.MixedChecks.sum_bit](Solution.lean#L677), [Dicyclic.MixedChecks.sigma_fin](Solution.lean#L694), [Dicyclic.MixedChecks.represented_defect](Solution.lean#L701), [Dicyclic.MixedChecks.direct_grid](Solution.lean#L734), [Dicyclic.MixedChecks.complete_histogram](Solution.lean#L736)
