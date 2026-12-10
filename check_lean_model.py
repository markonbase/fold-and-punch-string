"""
Numerical checks for Drawing Shapes Using a Single Hole Punch and String.

The formulas come from our Lean model. We use them to check examples of
our construction and draw the unfolded paper. These tests are numerical
checks, not a replacement for the formal proofs in Lean.
"""
# Function indicators:
# Lean check = numerical checks of the Lean model.
# Polygon construction = building and drawing the unfolded polygon.
# Both = used for numerical checks and polygon construction.

import math
import random

import numpy as np
import matplotlib.pyplot as plt

# Change these values to choose the polygon shown in the figure.
N = 6       # Number of vertices (at least 3)
R = 1.0     # Distance from the center to a vertex
U = 0.2     # Punch offset (between 0 and 1)

# Folding and geometry definitions from Lean
# Keep the original names so the two files are easy to compare.

# Used for: Both
# There are 2n equal sectors around the center, each with angle pi/n.
def accordionAlpha(n):
    return math.pi / n

# Used for: Lean check
# Convert a crease ray into 3D coordinates to describe its motion.
def axialRay(r, h, phi):
    return np.array([h, r * math.cos(phi), r * math.sin(phi)])

# Used for: Lean check
# Use the two bounding crease rays to locate a point in a sector.
def panelPoint(v, w, a, b):
    return a * v + b * w

# Used for: Lean check
# Find the radial component of a midpoint ray during gathering.
def gatherRad(r, s):
    return (r + s) / (1 + r * s)

# Used for: Lean check
# Find the axial component of the same ray. Together these formulas
# preserve the angle between neighboring creases.
def gatherAx(r, h, c, s):
    return c * h / (1 + r * s)

# Used for: Lean check
# Find crease i during gathering. Vertex and midpoint rays move differently.
def gatherRay(alpha, beta, i):
    if i % 2 == 0:
        return axialRay(math.cos(beta), math.sin(beta), i * alpha)
    return axialRay(gatherRad(math.cos(beta), math.sin(alpha)),
                    gatherAx(math.cos(beta), math.sin(beta),
                             math.cos(alpha), math.sin(alpha)),
                    i * alpha)

# Used for: Lean check
# Track a point on a sector during the first stage of folding.
def gatherPanel(alpha, beta, i, a, b):
    return panelPoint(gatherRay(alpha, beta, i), gatherRay(alpha, beta, i + 1), a, b)

# Used for: Lean check
# Find crease i as the fan closes. Only the midpoint rays rotate.
def closeRay(alpha, t, i):
    if i % 2 == 0:
        return np.array([1.0, 0.0, 0.0])
    return axialRay(math.sin(alpha), math.cos(alpha), (1 - t) * i * alpha)

# Used for: Lean check
# Track a point on a sector during the second stage of folding.
def closePanel(alpha, t, i, a, b):
    return panelPoint(closeRay(alpha, t, i), closeRay(alpha, t, i + 1), a, b)

# Used for: Lean check
# Find squared distance between two points in a sector. We use this as
# a reference to check that the paper does not stretch during folding.
def panelMetric(alpha, a, b, c, d):
    return (a - c) ** 2 + (b - d) ** 2 + 2 * (a - c) * (b - d) * math.cos(alpha)

# Used for: Lean check
# Locate the punch using two crease rays. The coefficients switch places
# in alternating sectors because their orientations reverse.
def punchCoefficients(alpha, R, u, i):
    if i % 2 == 0:
        return ((1 - u) * R, u * R * math.cos(alpha))
    return (u * R * math.cos(alpha), (1 - u) * R)

# Used for: Lean check
# Find the punched point on the original sheet before gathering begins.
def materialHole(alpha, R, u, i):
    return gatherPanel(alpha, 0.0, i, *punchCoefficients(alpha, R, u, i))

# Used for: Lean check
# Find the same material point in the final folded stack.
def foldedHole(alpha, R, u, i):
    return closePanel(alpha, 1.0, i, *punchCoefficients(alpha, R, u, i))

# Used for: Lean check
# Calculate the common punch location to check if all layers line up.
def commonPunch(alpha, R, u):
    return np.array([(1 - u) * R + u * R * math.cos(alpha) ** 2,
                     u * R * math.cos(alpha) * math.sin(alpha), 0.0])

# Used for: Both
# Place vertex k on a circle of radius R using equally spaced angles.
def polyVertex(n, R, k):
    return np.array([R * math.cos(2 * k * accordionAlpha(n)),
                     R * math.sin(2 * k * accordionAlpha(n))])

# Used for: Both
# Interpolate between points to locate holes and sample string segments.
def lerp(p, q, s):
    return (1 - s) * p + s * q

# Used for: Lean check
# Find the squared side length of the polygon using the cosine rule.
def sideSq(n, R):
    return 2 * R ** 2 * (1 - math.cos(2 * accordionAlpha(n)))

# Used for: Both
# Place two holes on each edge using the fractional offset u/2.
def stringHole(n, R, u, k):
    s = u / 2 if k % 2 == 0 else 1 - u / 2
    return lerp(polyVertex(n, R, k // 2), polyVertex(n, R, k // 2 + 1), s)

# Used for: Both
# Connect each hole to the next. Modulo connects the last hole to the
# first, representing the closed string loop assumed by the model.
def threadNext(n, k):
    return (k + 1) % (2 * n)

# Used for: Lean check
# Put a 2D point in the original sheet plane to compare with materialHole.
def toSheet(p):
    return np.array([0.0, p[0], p[1]])

# Used for: Both
# Use the final mountain and valley labels, including the closing crease c0.
# These labels do not independently establish a valid layer order.
def creaseKind(k):
    return "valley" if (k == 0 or k % 2 == 1) else "mountain"

# Used for: Polygon construction
# Use the intended threading model to distinguish front and back segments.
def segmentFace(k):
    return 1 if k % 2 == 0 else -1

# Distance calculations

# Used for: Lean check
# Find the squared distance from a point to a line segment. Restricting
# the projection to [0, 1] keeps the closest point on the segment.
def seg_dist_sq(p, a, b):
    ab = b - a
    length_sq = np.dot(ab, ab)
    if length_sq == 0:
        t = 0.0
    else:
        t = np.dot(p - a, ab) / length_sq
        t = max(0.0, min(1.0, t))
    d = p - (a + t * ab)
    return float(np.dot(d, d))

# Used for: Lean check
# Build the string path by connecting consecutive holes.
def string_segments(n, R, u):
    return [(stringHole(n, R, u, k), stringHole(n, R, u, threadNext(n, k)))
            for k in range(2 * n)]

# Used for: Lean check
# Build the intended polygon boundary to compare with the string.
def boundary_segments(n, R):
    return [(polyVertex(n, R, j), polyVertex(n, R, j + 1)) for j in range(n)]

# Used for: Lean check
# Sample the first set of segments and find its largest sampled distance
# to the second set. This is an estimate, not the exact maximum.
def one_sided_sq(segsA, segsB, samples=60):
    worst = 0.0
    for a, b in segsA:
        for s in np.linspace(0, 1, samples):
            p = lerp(a, b, s)
            nearest = min(seg_dist_sq(p, c, d) for c, d in segsB)
            worst = max(worst, nearest)
    return worst

# Used for: Lean check
# Check distances in both directions so we also detect missing parts
# of the polygon boundary.
def hausdorff_sq(n, R, u):
    S, B = string_segments(n, R, u), boundary_segments(n, R)
    return max(one_sided_sq(S, B), one_sided_sq(B, S))

# Numerical checks

TOL = 1e-9  # Allow for small floating-point rounding errors.
# Used for: Lean check
# Run the checks separately from drawing the polygon.
def check_model():
    results = []

    # Used for: Lean check
    # Store each result so failed checks can be reported at the end.
    def check(name, ok):
        results.append((name, ok))

    # Keep the random test points the same each time.
    random.seed(0)
    # Test the original range plus the polygon chosen above.
    for n in sorted(set(range(3, 13)) | {N}):
        alpha = accordionAlpha(n)
        for u in sorted({0.05, 0.2, 0.5, 0.9, U}):
            holes = [materialHole(alpha, R, u, k) for k in range(2 * n)]
            # materialHole_is_stringHole
            check(f"n={n} u={u}: punched points are the string holes",
                  all(np.allclose(holes[k], toSheet(stringHole(n, R, u, k)), atol=TOL, rtol=0)
                      for k in range(2 * n)))
            # all_punch_holes_align
            check(f"n={n} u={u}: all 2n holes land on the single punch",
                  all(np.allclose(foldedHole(alpha, R, u, k), commonPunch(alpha, R, u), atol=TOL, rtol=0)
                      for k in range(2 * n)))
            # material_hole_count: round to account for floating-point noise.
            pts = {tuple(np.round(h, 9)) for h in holes}
            check(f"n={n} u={u}: 2n distinct holes", len(pts) == 2 * n)
            # string_approximation_error: compare sampled distance to the Lean bound.
            bound = (u / 2) ** 2 * sideSq(n, R)
            check(f"n={n} u={u}: Hausdorff^2 <= (u/2)^2 * side^2",
                  hausdorff_sq(n, R, u) <= bound + 1e-9)

        # gatherPanel_metric / closePanel_metric: every sector stays undistorted
        ok_g = ok_c = True
        for _ in range(200):
            i = random.randrange(2 * n)
            a, b, c, d = (random.uniform(0, 2) for _ in range(4))
            beta, t = random.uniform(0, math.pi / 2), random.uniform(0, 1)
            target = panelMetric(alpha, a, b, c, d)
            dg = gatherPanel(alpha, beta, i, a, b) - gatherPanel(alpha, beta, i, c, d)
            dc = closePanel(alpha, t, i, a, b) - closePanel(alpha, t, i, c, d)
            ok_g = ok_g and abs(np.dot(dg, dg) - target) < TOL
            ok_c = ok_c and abs(np.dot(dc, dc) - target) < TOL
        check(f"n={n}: gathering keeps every sector rigid", ok_g)
        check(f"n={n}: closing keeps every sector rigid", ok_c)

        # Maekawa from the labels
        M = sum(creaseKind(k) == "mountain" for k in range(2 * n))
        V = sum(creaseKind(k) == "valley" for k in range(2 * n))
        check(f"n={n}: Maekawa M={M}, V={V}", (M, V) == (n - 1, n + 1))

    # Used for: Lean check
    # Test incorrect threading orders as well as the intended construction.
    # Try a different threading order to see whether the distance test detects it.
    def wrong_order_err(n, u, step):
        bad = [(stringHole(n, R, u, k), stringHole(n, R, u, (k + step) % (2 * n)))
               for k in range(2 * n)]
        return max(one_sided_sq(bad, boundary_segments(n, R)),
                   one_sided_sq(boundary_segments(n, R), bad))

    n, u = 6, 0.1
    bound6 = (u / 2) ** 2 * sideSq(n, R)
    check("mutation: k -> k+3 order breaks the bound", wrong_order_err(n, u, 3) > bound6)
    check("mutation: k -> k+n (across the polygon) breaks the bound",
          wrong_order_err(n, u, n) > bound6)
    # Skipping every other hole makes two loops that can still stay close to
    # the polygon. This shows why the threading assumption is needed.
    print(f"note: k -> k+2 order error^2 = {wrong_order_err(n, u, 2):.5f} "
          f"vs bound {bound6:.5f} (passes the distance test even though the order is wrong)")

    passed = sum(ok for _, ok in results)
    for name, ok in results:
        if not ok:
            print("FAIL ", name)
    print(f"{passed}/{len(results)} checks passed")


# Used for: Polygon construction
# Draw one polygon using the same formulas used in the numerical checks.
def draw_sheet(n, R, u):
    fig, ax = plt.subplots(figsize=(7, 7))
    alpha = accordionAlpha(n)

    # Draw the target polygon in gray so we can compare it with the string.
    vertices = np.array([polyVertex(n, R, k) for k in range(n + 1)])
    ax.plot(vertices[:, 0], vertices[:, 1], color="lightgray", linewidth=3,
            label="Polygon boundary", zorder=1)

    # Extend the crease rays past the polygon to represent the surrounding paper.
    # Solid lines represent mountains and dashed lines represent valleys.
    for k in range(2 * n):
        angle = k * alpha
        x = 1.2 * R * math.cos(angle)
        y = 1.2 * R * math.sin(angle)
        style = "-" if creaseKind(k) == "mountain" else "--"

        # Label each type once so the legend does not repeat entries.
        label = None
        if k == 0:
            label = "Valley crease"
        elif k == 2:
            label = "Mountain crease"
        ax.plot([0, x], [0, y], color="gray", linestyle=style,
                linewidth=0.8, label=label, zorder=2)

    # Show both faces of the string together. Blue is on the front along
    # each edge and dashed orange is on the back near each vertex.
    for k in range(2 * n):
        p = stringHole(n, R, u, k)
        q = stringHole(n, R, u, threadNext(n, k))
        if segmentFace(k) == 1:
            color, style = "tab:blue", "-"
            label = "String (front)" if k == 0 else None
        else:
            color, style = "tab:orange", "--"
            label = "String (back)" if k == 1 else None
        ax.plot([p[0], q[0]], [p[1], q[1]], color=color, linestyle=style,
                linewidth=2, label=label, zorder=3)

    # Draw the holes last so the dots remain visible over the lines.
    holes = np.array([stringHole(n, R, u, k) for k in range(2 * n)])
    ax.scatter(holes[:, 0], holes[:, 1], color="black", s=24,
               label="Punched hole", zorder=4)

    # Equal axis scaling keeps the polygon from looking stretched.
    ax.set_aspect("equal")
    ax.set_xlim(-1.3 * R, 1.3 * R)
    ax.set_ylim(-1.3 * R, 1.3 * R)
    ax.axis("off")
    ax.set_title(f"Regular polygon (n = {n}, u = {u})")
    ax.legend(loc="upper center", bbox_to_anchor=(0.5, -0.02),
              ncol=2, frameon=False)
    fig.tight_layout()
    fig.savefig("lean_model_check.png", dpi=300, bbox_inches="tight")
    plt.show()


if __name__ == "__main__":
    if not isinstance(N, int) or N < 3:
        raise ValueError("N must be an integer of at least 3.")
    if not math.isfinite(R) or R <= 0:
        raise ValueError("R must be positive and finite.")
    if not 0 < U < 1:
        raise ValueError("U must be between 0 and 1.")

    # test
    check_model()
    draw_sheet(N, R, U)
