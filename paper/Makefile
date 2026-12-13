.PHONY: all clean
NAME := shuffle-square-5
all: $(NAME).pdf

$(NAME).pdf: $(NAME).tex
	latexmk -pdf -interaction=nonstopmode -halt-on-error $(NAME).tex

clean:
	latexmk -c $(NAME).tex
