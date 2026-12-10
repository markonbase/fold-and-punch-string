# Drawing Shapes Using a Single Hole Punch and String

This project investigates a variation of the fold-and-punch
problem in which a single hole punch and string are used to
approximate the boundary of a regular polygon.

The proposed construction uses radial accordion folding
with 2n creases for a regular polygon with n vertices.

## Research Status

This repository accompanies an ongoing research project. The associated manuscript is currently in preparation. The code and mathematical formalization may be updated as the research progresses.

## Construction

![Polygon construction](lean_model_check.png)

## Repository Contents

| File | Description |
|---|---|
| `HolePunchString.lean` | Mathematical formalization in Lean 4 using Mathlib. |
| `check_lean_model.py` | Numerical evaluation and visualization of the Lean model. |
| `lean_model_check.png` | Example output from the Python implementation. |
| `requirements.txt` | Required Python libraries. |

## Formal Verification

Lean 4 was used to verify mathematical properties of the
construction, including:

- Crease geometry and flat-foldability conditions.
- Preservation of sector geometry during folding.
- Alignment of punched points.
- Number and placement of distinct holes.
- String-to-polygon approximation.

The results hold within the assumptions of the mathematical
model. Physical layer ordering and real string behavior
remain limitations of the formalization.

## Python Implementation

The Python implementation evaluates selected mathematical
definitions from Lean and performs numerical checks of
the construction.

Install the required libraries using:
```
requirements.txt
```

Generate the polygon with:
```
python check_lean_model.py
```

The number of vertices, polygon radius and punch offset
can be changed at the beginning of the Python file.

## Authors

<a href="https://github.com/agandar1" target="_blank" rel="noopener noreferrer">Adan Gandarilla</a>, <a href="https://github.com/ggutie53" target="_blank" rel="noopener noreferrer">
 Gabby Gutierrez
</a>, <a href="https://github.com/markonbase" target="_blank" rel="noopener noreferrer">Mark Hernandez</a>,
and <a href="https://github.com/lopezkor000" target="_blank" rel="noopener noreferrer">Koriel Lopez</a>

Under the supervision of <a href="https://webapps.utrgv.edu/aa/dm/#/user/timothy.wylie" target="_blank" rel="noopener noreferrer">Dr. Wylie</a>

University of Texas Rio Grande Valley

CSCI 8324 Computational Geometry | Fall 2026

## Acknowledgments

AI assistance was used in developing and refining the
Lean formalization.
