MAIN = erdos_straus_preprint
MAIN_ZH = erdos_straus_preprint_zh

.PHONY: all figures pdf pdf-zh clean

all: pdf pdf-zh

figures:
	python generate_figures.py

pdf:
	pdflatex -interaction=nonstopmode $(MAIN).tex
	bibtex $(MAIN)
	pdflatex -interaction=nonstopmode $(MAIN).tex
	pdflatex -interaction=nonstopmode $(MAIN).tex

pdf-zh:
	xelatex -interaction=nonstopmode $(MAIN_ZH).tex
	bibtex $(MAIN_ZH)
	xelatex -interaction=nonstopmode $(MAIN_ZH).tex
	xelatex -interaction=nonstopmode $(MAIN_ZH).tex

clean:
	rm -f $(MAIN).aux $(MAIN).bbl $(MAIN).blg $(MAIN).log $(MAIN).out $(MAIN).toc \
	      $(MAIN_ZH).aux $(MAIN_ZH).bbl $(MAIN_ZH).blg $(MAIN_ZH).log $(MAIN_ZH).out $(MAIN_ZH).toc
