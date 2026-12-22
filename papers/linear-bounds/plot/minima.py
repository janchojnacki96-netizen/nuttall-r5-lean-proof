"""Generate the evidence available for ranks 1 through 10,000."""
import csv
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

# Preprint, theorem on exact small orders (1–8), and real-axis certificate (9–50).
exact = [0,0,0,0,1,1,1,2,4,6,7,7,7,9,11,13,15,15,15,16,18,20,22,24,24,
         24,25,27,29,31,33,34,34,34,36,38,40,42,44,45,45,45,47,49,51,53,55,57,57,57]
# Strict wrong-sign witnesses and the preprint's bounds for 142 and 500.
lower_at = {64:79, 81:103, 100:132, 142:197, 500:768, 526:809, 576:892,
            641:998, 1738:2833, 1761:2847}
ranks = range(1, 10001)
low, high = [], []
floor = 0
out = Path(__file__).resolve().parent
with (out / "minima.csv").open("w", newline="") as f:
    writer = csv.writer(f)
    writer.writerow(["r", "exact_m", "lower_bound", "upper_bound"])
    for r in ranks:
        floor = max(floor, lower_at.get(r, 0))
        if r <= len(exact):
            floor = ceiling = exact[r-1]
        else:
            ceiling = 2*r
        low.append(floor)
        high.append(ceiling)
        writer.writerow([r, floor if floor == ceiling else "", floor, ceiling])

fig, (a,b) = plt.subplots(2, 1, figsize=(9,8), layout="constrained")
a.step(range(1,51), exact, where="post", color="#00796b")
a.scatter(range(1,51), exact, s=12, color="#00796b")
a.set(title="Dokładne minima do rzędu 50", ylabel="Liczba całkowań", xlabel="Rząd r")
b.fill_between(ranks, low, high, step="post", color="#cedfe5", label="Zakres dopuszczalny")
b.step(ranks, low, where="post", color="#147564", label="Dolne ograniczenie")
b.plot(ranks, high, color="#344e78", label="Górne ograniczenie")
b.set(title="Zakres do rzędu 10 000", xlabel="Rząd r", ylabel="Liczba całkowań")
b.legend()
fig.savefig(out / "minima.png", dpi=150)
