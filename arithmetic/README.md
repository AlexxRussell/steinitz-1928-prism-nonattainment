# Independent arithmetic checks

The inputs are the five boxes, the 112 integer sextuples of Appendix A and the two pairs $(\lambda,\rho)=(20059/10000,1),(7/3,19/20)$. Each sextuple represents a control after division by $10^4$. Both size ranges use the same controls. The arithmetic here is independent of the formal proof.

## Reproduction

Run from this directory. The direct expansion was tested with Python 3.12.13, NumPy 2.5.5 and python-flint 0.9.0. Install the pinned packages in a separate environment if needed.

```sh
python3 -m venv /path/to/prism-environment
. /path/to/prism-environment/bin/activate
python3 -m pip install numpy==2.5.5 python-flint==0.9.0
python3 -B verify.py
python3 -B -O verify.py
```

Each run checks the three computation transcripts against [expected.json](expected.json), compares the row digests, tests the covering of the parameter rectangle and verifies the exact cyclic directions. Checks remain enabled under `-O`. The two invocations should produce identical JSON with zero failures. Each phase has 115,632 strict rows and 144 all-zero rows. The all-zero rows are allowed by the certificate. A strictly positive row is active at every point required in the proof.

To use just the standard library, run the following commands. The interpolator reads the literal assignments from [certificate.py](certificate.py) without importing it.

```sh
python3 -B compare.py
python3 -B boundary.py
python3 -B interpolate.py
```

## How the comparisons work

* [compare.py](compare.py) matches all 672 printed control integers, box ranges, comparator normals and volume, and the cyclic directions against the TeX and Lean sources.
* [boundary.py](boundary.py) checks the six-sided competitor by rational plane intersections and face fans. It also tests limiting values and special cases of the side calculations.
* [certificate.py](certificate.py) uses rational multivariate polynomials and integer arrays to expand the cleared inequalities, convert to the box bases and combine the controls.
* [interpolate.py](interpolate.py) obtains the coefficients independently by Newton interpolation on a grid of 14,375 points. Both programs put the rows in the same order and normalize the integer scale before hashing.
* [verify.py](verify.py) checks these outputs and the eight rational points of the signed semicircle construction.

The paper uses the smallest indicated degree on each box. Lean elevates the degree in the second variable to 27 throughout, so the multidegree is $(23,27,5,5)$. This accounts for the difference between 115,776 rows per phase here and 120,960 per phase in Lean. Kernel verification requires none of the Python programs or their outputs.
