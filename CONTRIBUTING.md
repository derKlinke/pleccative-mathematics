# Contributing

Keep definitions and theorems in namespace `Tripod`. Place new modules in a
subject directory, use explicit imports and document the conventions needed
to read a formula. Add a small example for a surprising result. Keep the
description of the mathematical scope precise.

- Run `make refresh` after a source edit to regenerate the root module, proof
  index and axiom report. These files are committed for readers.
- Edit the matching chapter under `paper/sections/` and run `make paper` to
  refresh the PDF, theorem counts and the local TeX bundle.
- Run `make verify` before committing. Review `git diff` and `git status` for
  unrelated files. The package cache and build directories stay local.
- Use [Conventional Commits](https://www.conventionalcommits.org/) with a
  topic, for example `feat(algebra): characterize the two-row kernel` or
  `docs(paper): illustrate folded means`.
