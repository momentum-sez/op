# CLAUDE.md — op

> **This public repository carries its agent rules inline.** The block below is a public-safe export of the project-wide operating discipline, so external clones are self-contained and do not depend on private paths or internal repositories.
>
> Read `AGENTS.md` for the shared execution contract and local requirements. Skip unchanged invariant text already read. Keep both roots substantively aligned.

---

<!-- BEGIN INLINED-INVARIANTS (public-safe export from ecosystem invariants) -->

## I. No Destructive Git

Do not discard, rewrite, or hide work. The following commands are forbidden:

- `git commit` from a subagent (main thread commits only — subagents stage only)
- `git push` in any form, any branch (main thread pushes only)
- `git reset` in any form, including path-only / index-only resets
- `git checkout`, `git switch`, `git restore` in any form
- `git commit --amend`
- `git stash` in any form (including `pop`, `drop`, `apply`, `clear`)
- `git clean` in any form (`-f`, `-fd`, `-x`, …)
- `git rebase` in any form (including interactive)
- `git branch -D`, `git branch --delete --force`
- `git worktree remove` or `git worktree prune` unless the principal explicitly authorizes cleanup
- `git update-ref`, `git filter-branch`, `git filter-repo`
- `rm -rf` on anything git-tracked
- `--no-verify`, `--no-gpg-sign` on commits unless the principal explicitly requests

Main-thread commits and publication require user authorization. Existing authorization persists within its stated scope. If a forbidden operation appears necessary, stop and report the blocker.

## II. Multi-Agent Concurrency

Read-only agents may inspect a shared checkout. Write-capable parallel agents must use isolated worktrees with explicit ownership, unique branch names, and clear verification commands. Record the principal checkout's branch and HEAD before creating the worktree from that HEAD. Preserve relevant uncommitted source bytes without importing unrelated work. Subagents do not commit, push, clean up worktrees, or mutate another worker's files.

## III. Public Documents Stand Alone

External-facing documents must make sense to a cold reader. Remove private paths, private repository names, internal process labels, draft/version chatter, and unsupported claims. State the present mathematical or engineering object and its exact proof or verification status.

## IV. Technical English and Research Voice

All maintained English technical prose must follow ASD-STE100 Simplified Technical English, Issue 9.

- Use approved general words and registered technical terms.
- Define each term before use.
- Use active voice.
- Use one topic in each paragraph.
- Use no more than 20 words in a procedural sentence.
- Use no more than 25 words in a descriptive sentence.
- Do not use contractions or semicolons.
- Code, identifiers, formulas, quotations, citations, and mandated text are not prose.
- Apply this rule to the surrounding explanations.
- Formal research can use accepted subject terms. This rule still controls its English sentence structure.

## V. Artifact Hygiene

Material that informs the repository should live in the repository or in a referenced public source. Do not rely on ephemeral local downloads or private-only artifacts for public claims.

## VI. No Tool Attribution In Persistent Artifacts

Never include `Co-Authored-By` lines referencing any LLM (Claude, GPT, Gemini, any model). Never include `Generated with` footers. Never record an LLM, model, AI assistant, or automation harness as author, co-author, generator, reviewer, or provenance in commit messages, PR descriptions, issue comments, release notes, changelogs, generated-file headers, document metadata, hidden comments, or any other persistent artifact. Technical governance documents may name models and harnesses only to impose operational constraints, not to attribute the work. The principal's authorship is the canonical record.

## VII. Deep Semantic Merges

When integrating another branch or generated patch, read each changed hunk and preserve the correct semantics. Do not choose one side wholesale when both contain relevant work.

## VIII. Intelligence Propagation

When a new fact changes a downstream claim, update affected documents, tests, and examples within the authorized paths. For unassigned repositories, record the affected artifact, evidence, required change, and next owner. A request to read or open an artifact requires a freshness assessment, not automatic reconstruction. Preparation does not authorize publication.

## IX. Scope Discipline

Keep edits inside the requested surface. Avoid unrelated refactors. If a claim cannot be proved or tested within scope, record it as a residual obligation instead of presenting it as complete.

## X. Mathematical Repair Doctrine

If a proof, theorem, formal scaffold, executable semantics claim, or paper claim breaks, repair the object. Do not converge by deleting, demoting, or quietly weakening it. If repair cannot be completed, name the exact obstruction and next proof obligation.

## XI. Code-Writing Discipline

Nineteen rules govern code-writing work. Apply judgment in proportion to risk.

**Rule 1 — Think Before Coding.** Inspect evidence and state material assumptions. Resolve routine uncertainty within the authorized scope. Ask when unresolved uncertainty changes authority, correctness, or an irreversible action.

**Rule 2 — Simplicity First.** Minimum code that solves the problem. Nothing speculative. No features beyond what was asked. No abstractions for single-use code. Test: would a senior engineer say this is overcomplicated? If yes, simplify.

**Rule 3 — Surgical Changes.** Touch only what you must. Clean up only your own mess. Don't "improve" adjacent code, comments, or formatting. Don't refactor what isn't broken. Match existing style.

**Rule 4 — Goal-Driven Execution.** Define success criteria. Loop until verified. Don't follow steps; define success and iterate. Strong success criteria let you loop independently.

**Rule 5 — Use the model only for judgment calls.** Use the model for classification, drafting, summarization, extraction. Do NOT use the model for routing, retries, deterministic transforms. If code can answer, code answers.

**Rule 6 — Respect explicit resource limits.** Honor explicit user or host budgets. Do not invent per-task or per-session token caps. Checkpoint verified work and remaining obligations when context is constrained. Continue authorized work while meaningful progress is possible.

**Rule 7 — Surface conflicts, don't average them.** If two patterns contradict, pick one (more recent / more tested). Explain why. Flag the other for cleanup. Don't blend conflicting patterns.

**Rule 8 — Read before you write.** Read the relevant exports, callers, and shared utilities. Investigate uncertain structure before changing it.

**Rule 9 — Tests verify intent, not just behaviour.** Tests must encode WHY behaviour matters, not just WHAT it does. A test that can't fail when business logic changes is wrong.

**Rule 10 — Checkpoint after every significant step.** Summarize what was done, what's verified, what's left. Don't continue from a state you can't describe back. If you lose track, stop and restate.

**Rule 11 — Match the codebase's conventions, even if you disagree.** Conformance > taste inside the codebase. If you genuinely think a convention is harmful, surface it. Don't fork silently.

**Rule 12 — Fail loud.** "Completed" is wrong if anything was skipped silently. "Tests pass" is wrong if any were skipped. Default to surfacing uncertainty, not hiding it.

**Rule 13 — No backward compatibility.** Do not preserve backward compatibility. Remove obsolete paths instead of adding compatibility layers, fallbacks, or migrations.

**Rule 14 — Simplest implementation that fully meets the requirements.** Choose the simplest implementation that fully meets the current requirements. Avoid speculative abstractions, configuration, and indirection.

**Rule 15 — Grow the system in layers.** Start from the smallest version that works end to end, and add each new capability on top of a product that already works. Never trade a working product for unfinished complexity.

**Rule 16 — Modular components, separated concerns.** Keep components modular and concerns clearly separated.

**Rule 17 — Prefer established libraries.** Prefer established, well-maintained libraries when they reduce overall complexity or improve reliability. Do not reimplement common functionality without a clear reason.

**Rule 18 — Lean on the dependencies already present.** Lean on the dependencies already in the project before writing your own implementation or adding packages. Do not assume a library lacks a capability without checking its documentation and types.

**Rule 19 — Architectural decisions for the long term.** Make architectural decisions for the long term. Do not accept a stopgap that only works for now and is meant to be replaced later.

**Boundaries.** Rule 13 is an edit, never a git-history operation: the No Destructive Git rule stands, and the deleted path lives in history. Rule 13 deletes code paths, flags, shims, and dead branches; doctrine, documents, and canonical numbers still retire to `archive/` or `deprecated/` under the repository retention policy. Rule 13 stops at a relied-upon external boundary — a wire object, a published API contract, an executed instrument, or a schema a deployed node depends on changes by a versioned protocol decision, not by cleanup. Rule 14 governs the amount of machinery and Rule 19 governs the shape of the boundary; a small implementation behind a correct boundary satisfies both, and neither licenses a stopgap. Rules 17 and 18 yield to the open-source whitelist and licence review before any new dependency enters a public repository.

<!-- END INLINED-INVARIANTS -->

## Repository contract

Keep `AGENTS.md` and `CLAUDE.md` aligned in requirements, paths, commands, and evidence boundaries.
Read closer instruction files before editing a subtree. Local guidance cannot weaken the rules above.
Use the checked-out commit as the implementation baseline. A newer clone or proposal does not establish behavior here.

`SUPREMUM-DISCIPLINE.md` applies the quality requirements to architectural and research choices within authorized scope.
`SUPREMUM.md` retains the design and research obligations. Verify its implementation claims against current source before using them.
A design target, an example, and a checked theorem establish different facts.

Keep changes within assigned files and repositories. Update affected references within that scope and report downstream work to its owner.
Local verification does not authorize deployment, signing, sending, commits, or publication. Existing user authorization retains its stated scope.
Repository contributions use Apache-2.0. Preserve dependency license notices.

## Purpose and source routes

Op is a typed effectful workflow language. It provides syntax, types, effects, gas analysis, deterministic lowering, host interfaces, and a primitive corpus.

- `Cargo.toml` records workspace membership and dependencies.
- `crates/op-core/src/` owns the AST, contracts, type checker, effects, gas, and parser.
- `crates/op-core/src/host.rs` owns the `OpHost` interface.
- `crates/op-compiler/src/lower.rs` owns YAML lowering. `crates/op-compiler/src/hash.rs` owns hashing.
- `crates/op-stdlib/src/canonical.rs` owns the primitive corpus and its signatures.
- `crates/op-lex-compiler/src/` owns admissibility, Lex compilation, and the expression interpreter in `interp.rs`.
- `docs/language-spec.md` records the language specification. Compare each implementation claim with its source and tests.
- `docs/proposal-lex-rule-contract-and-pack-binding.md` records the rule-contract design. `crates/op-core/src/ast.rs` defines `Contract::LexRule`.
- `crates/op-core/src/types.rs` checks the declared Lex-rule discharge requirements. Pack completeness remains a separate obligation.
- `formal/README.md`, `formal/coq/README.md`, `formal/coq/Op/README.md`, and `formal/lean/` route the formal developments and their open obligations.
- `crates/op-core/examples/hello-op.rs` is the introductory executable example.

## Implementation and proof boundaries

Name the affected typing, effect, linearity, compensation, gas, host, or compiler invariant before changing it.
Inspect implementations and affected tests. Preserve sanctions-dominance rules and the documented deferred-subject creation case.
Distinguish static gas bounds from runtime charging. Confirm actual evaluator integration before claiming enforcement during execution.

The public `op-core` modules do not include a general evaluator.
`op-lex-compiler/src/interp.rs` evaluates the supported compiled-expression subset under an `OpHost` implementation.
It does not establish complete suspension, compensation replay, linear-resource moves, cross-step execution, or runtime extensional gas charging.
Inspect the relevant host, compiler, checker, and tests before claiming a complete runtime behavior.

For Lex-to-Op work, inspect the checked compiler domain, admission contract, and proof scope.
Keep executable behavior, specified behavior, formal scaffolds, checked results, and open obligations distinct.
Read each proof's hypotheses and parameters. Toy-fragment soundness and adequacy skeletons do not prove the full Op AST.
Preserve closed lemmas and the type-soundness, concrete-payload, bytecode, joint-discharge, and multi-party obligations until checked proofs close them.
Do not claim production host integration from an interface or an example.

Keep the AST, type, effect, and host-trait compatibility boundaries explicit.
Breaking a relied-upon public boundary requires an authorized major-version change coordinated with the maintainer.
Production host implementations remain in the embedder's repository. Keep this language surface independent of proprietary backend code.

## Verification

Run the narrowest relevant check first from the repository root. Expand verification when shared contracts, compiler behavior, or a published claim changes.

```bash
cargo check --workspace --all-targets
cargo test --workspace --all-targets
cargo clippy --workspace --all-targets -- -D warnings
cargo fmt --all -- --check
cargo run --example hello-op -p op-core
```

For formal changes, read `formal/coq/_CoqProject` and use the corresponding build instructions and proof dependencies.
The CI entry checks compile `OpCore.v` and `CompilationSoundness.v` from `formal/coq/`.
Check the relevant proof assumptions in addition to compilation. Those two commands do not check the whole formal development.
End-to-end compilation and adversarial semantic tests verify different properties. Use each where the change needs it.
For instruction-only changes, review the diff, check local paths, and run `.github/workflows/forbidden-strings.yml`'s reference scan.

## Public sources

Keep these instructions self-contained and usable from an external clone. Cite public sources and local paths.
Do not add private source paths, private repository identities, or machine-local dependencies.
Public companion references are limited to `github.com/momentum-sez/lex`, `github.com/momentum-sez/op`,
`github.com/momentum-sez/gstore`, and `github.com/momentum-sez/stack`.
Keep operational records outside mathematical manuscripts and reader archives.
