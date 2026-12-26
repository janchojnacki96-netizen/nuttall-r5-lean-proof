"""Reproduce the two proven ranges shown in Lambda XIII, with a linear detail."""
from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle
from check_lambda_XIII import ROWS

COL = 12_363_153_437_128   # VII c
OLD = 9_555_086_864_625    # DNR bez twierdzeń tensorowych, 25 XII
assert ROWS > OLD and ROWS-OLD == 16_690_108_061
navy, ink, light = '#102a45', '#445e75', '#eaf0f4'
blue, teal, bright = '#225aab', '#146e77', '#b6eadf'
plt.rcParams.update({'font.family': 'DejaVu Sans', 'font.size': 11,
                     'axes.edgecolor': '#a1b4c3', 'text.color': navy,
                     'xtick.color': ink, 'ytick.color': ink, 'axes.labelcolor': ink})
fig = plt.figure(figsize=(13, 7.5), dpi=144, facecolor='white')
def line(x, y, s, size, color=navy, weight='normal'):
    fig.text(x, y, s, fontsize=size, weight=weight, color=color, va='center')
line(.07, .942, 'ZROZUMIENIE    /    LAMBDA XIII                                      26 XII 2026     •     WERSJA DO RECENZJI', 10, teal, 'bold')
line(.07, .868, 'Do którego rzędu wszystkie kolumny są dodatnie?', 23, navy, 'bold')
line(.07, .804, 'Nowa granica to r = 9 571 776 972 686.  Dowód z XIII c pomija oba twierdzenia tensorowe.', 13, ink)
line(.096, .701, 'Dwa zakresy dodatniości D(n, r)', 14, navy, 'bold')
line(.644, .701, 'Powiększenie granicy wierszy', 14, navy, 'bold')
a = fig.add_axes([.096, .218, .467, .433], facecolor=light)
a.set_xscale('log')
a.set_yscale('log')
a.set(xlim=(1e10, 1e16), ylim=(1e10, 1e16))
a.add_patch(Rectangle((1e10, 1e10), 1e16-1e10, ROWS-1e10, fc=blue, ec='none'))
a.add_patch(Rectangle((1e10, ROWS), COL-1e10, 1e16-ROWS, fc=teal, ec='none'))
ticks = [10.**x for x in range(10, 17)]
a.set_xticks(ticks)
a.set_yticks(ticks)
a.minorticks_off()
a.tick_params(labelsize=10, length=0, pad=6)
a.set_xlabel('Kolumna n   ·   skala logarytmiczna', labelpad=9)
a.set_ylabel('Rząd r   ·   skala logarytmiczna', labelpad=6)
a.axhline(ROWS, color='white', lw=1.6)
a.text(3e11, 3e14, 'VII c    /    każdy r\nn ≤ 12 363 153 437 128', color='white',
       ha='center', va='center', fontsize=11, linespacing=1.6, weight='bold')
a.text(3.6e14, 3e14, 'Poza zakresem\ntych dwóch wyników', ha='center',
       va='center', color=ink, linespacing=1.5)
a.text(1e13, 3e11, 'XIII c    /    każde n ≥ 0\n1 ≤ r ≤ 9 571 776 972 686', color='white',
       ha='center', va='center', fontsize=13, weight='bold', linespacing=1.6)
b = fig.add_axes([.644, .218, .31, .433], facecolor=light)
b.set(xlim=(0, 1), ylim=(9.546, 9.582), xticks=[], yticks=[])
b.axhspan(9.546, OLD/1e12, color=blue)
b.axhspan(OLD/1e12, ROWS/1e12, color=bright)
b.axhline(ROWS/1e12, color=teal, lw=2)
b.axhline(OLD/1e12, color='white', lw=1.2)
b.text(.5, ROWS/1e12+.00325, 'XIII c    •    9 571 776 972 686', ha='center', weight='bold')
b.text(.5, OLD/1e12-.00435, '25 XII    •    9 555 086 864 625', ha='center', color='white', weight='bold')
b.text(.5, .5*(ROWS+OLD)/1e12+.00125, '+16 690 108 061', ha='center', color=teal,
       fontsize=19, weight='bold', va='center')
b.text(.5, .5*(ROWS+OLD)/1e12-.0025, 'pełnych wierszy', ha='center', color=teal, fontsize=12)
b.set_xlabel('Rząd r   ·   skala liniowa', labelpad=22)
line(.07, .074, 'Widok obejmuje fragment siatki. Oba pasy ciągną się bez końca w kierunku wskazanym w opisie.', 10, ink)
line(.07, .039, 'Źródła w projekcie obejmują VII c, XIII c i certyfikat w Pythonie. Oba wyniki korzystają z weryfikacji Platta i Trudgiana.', 9.5, ink)
fig.savefig(Path(__file__).with_name('Lambda_XIII_DNR.png'))
