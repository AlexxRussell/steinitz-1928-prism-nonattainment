# Building the manuscript

[prism.pdf](prism.pdf) is the 16-page paper, with the rational controls in Appendix A and a guide to the formal proof in Appendix B. All TeX inputs and the two vector figures are included here.

Run this command from the directory containing [prism.tex](prism.tex). The reference build used Tectonic 0.17.0 with a populated TeX cache.

```sh
SOURCE_DATE_EPOCH=1798416000 tectonic -C --keep-logs -r 3 prism.tex
```

The flag `-C` uses cached inputs only. On a new installation, omit it on the first run to allow Tectonic to fetch TeX resources. A different TeX resource bundle may change PDF metadata, fonts or layout.

The figures are already present as `side-map.pdf` and `odd-weights.pdf`. To regenerate them, run `python3 -B figures.py` with ReportLab 4.4.10. The script uses the Vera font bundled with ReportLab. The manuscript build does not execute Python, Lean or any external proof checker.
