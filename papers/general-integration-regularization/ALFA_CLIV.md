# Alfa CLIV · ścisły znak wyżej i dodatnie momenty nie wystarczają

17 grudnia 2026 · C · [Zejście](ALFA_CLIII.md) · [Test](check_alfa_cliv.py)

Przy $r=2$, $m=1$ połóżmy $x=t-1$, $\delta=1/1000$ i
$$
 g_2(t)=\exp(-10t-x^4-\delta x^2/2),\qquad
 b=10+4x^3+\delta x,\qquad
 g_1=b g_2,\qquad f=(b^2-b')g_2 .
$$
Mamy $g_1=If$, $g_2=I^2f$ przez różniczkowanie i zanik w nieskończoności. Na $-1\le x\le1$ zachodzi $b>5$, $b'<13$, dalej $b^2\ge16x^6>12x^2+\delta$. Zatem $f>0$ na całej półosi. Mamy
$$
 T_{2,2}/g_2^2=b'=12x^2+\delta>0,\qquad
 T_{2,1}/g_1^2=b'-24x/b+(b'/b)^2 .
$$
Wyższy poziom spełnia $SR_2$ ze ścisłym zapasem znaku w każdym skończonym punkcie. Na niższym oba wyznaczniki są dodatnie w zerze, a drugi również dla $x\ge1$ przez $24x/b\le6/x^2$. Jednak przy $x=1/20$ mamy $b'=31/1000$, $10<b<11$, więc prawa strona jest mniejsza niż $0.031-1.2/11+0.001<0$. Zatem $m_f(2)=2$. Z CLIII wynika istnienie zmiany znaku $T_{3,2}$ z minusa na plus z ujemną wartością $T_{2,1}$, bo $T_{3,2}/g_2^3=2(b')^3+(b'')^2-b'b'''$ jest dodatnie na ogonie.

Przy $\delta=0$ funkcja nadal jest dodatnia, a $T_{2,2}$ ma wewnętrzne zero podwójne. Wtedy $T_{2,1}/T_{2,2}\sim-20/x$ przy $x\downarrow0$, zgodnie z przeszkodą w CLIII.

To wyklucza ogólną regułę opartą wyłącznie na $SR_r$ poziom wyżej i dodatnich wartościach brzegowych wszystkich badanych rozmiarów. Przykład dotyczy klasy dodatnich funkcji analitycznych. Nie rozstrzyga konieczności punktów wewnętrznych w węższej rodzinie XLVII ani nie narusza (142.1).
