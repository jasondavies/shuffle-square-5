CXX ?= c++
CXXFLAGS ?= -O3 -Wall -Wextra
PYTHON ?= python3
BUILD := build
N ?= 48

.DELETE_ON_ERROR:
.PHONY: all check example polynomial test certificate lean paper
all: check test paper lean

$(BUILD):
	mkdir -p $@

$(BUILD)/%: code/%.cpp | $(BUILD)
	$(CXX) $(CXXFLAGS) -std=c++17 $< -o $@

$(BUILD)/short.table: code/short_table.py | $(BUILD)
	$(PYTHON) $< > $@

$(BUILD)/proof.bin: $(BUILD)/make_certificate $(BUILD)/short.table
	$(BUILD)/make_certificate $@ < $(BUILD)/short.table

check: $(BUILD)/proof.bin $(BUILD)/verify_five
	$(PYTHON) code/reproduce_five.py --verify-dir $(BUILD) > $(BUILD)/checks.json
	diff -u code/five-checks.json $(BUILD)/checks.json
	cat $(BUILD)/checks.json

example: $(BUILD)/proof.bin
	$(PYTHON) code/prefix.py $(N)

polynomial: N = 14
polynomial: $(BUILD)/proof.bin
	$(PYTHON) code/polynomial.py $(N)

test: $(BUILD)/proof.bin
	$(PYTHON) -m unittest discover -s code -v

certificate: $(BUILD)/packed.bin
$(BUILD)/packed.bin: code/pack.py $(BUILD)/short.table $(BUILD)/proof.bin
	$(PYTHON) $^ $@

lean: $(BUILD)/proof.bin
	lake build
	lake env lean Audit.lean

paper:
	$(MAKE) -C paper
