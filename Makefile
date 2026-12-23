.PHONY: verify cache build refresh examples audit paper review all

verify: build examples audit review

cache:
	lake exe cache get $$(python3 scripts/index.py --imports)

build:
	python3 scripts/index.py --check
	lake build

examples: build
	lake env lean checks/Examples.lean

audit: build
	python3 scripts/audit.py

refresh:
	python3 scripts/index.py
	lake build
	python3 scripts/audit.py --write

review:
	python3 scripts/paper.py --check

paper:
	python3 scripts/paper.py

all: verify paper
