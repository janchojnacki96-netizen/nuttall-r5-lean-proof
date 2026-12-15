# Etap 86. Granica dokładności bez zaokrąglania

[PDF, 10 stron](Sra_etap86.pdf) · [Tekst na GitHubie](Sra_etap86.md) · [Źródło XeLaTeX](Sra_etap86.tex)

**Wniosek arytmetyczny.** Dla każdej rzeczywistej funkcji analitycznej $\mathcal A$ z $\mathcal A(0,0)>0$ piszemy $R=\log x,\ L=\log R,\ g(x)=x\mathcal A(1/L,L/R)/(RL)$. Na odcinkach o długości $\lceil1/g'(X)\rceil+1$ żaden ciąg całkowity nie może mieć ostatecznie maksymalnego błędu poniżej stałej mniejszej od $1/2$. Granica dolna błędu średniego wynosi co najmniej $1/4$. Obie stałe są optymalne.

W §§1–3 oraz 5–6 i 8 wystarcza analiza funkcji i całkowitość. W §4 identyfikacja jedynego kandydata na wzór przez zaokrąglenie zakłada [wynik etapu 83](../deficit-83/Sra_etap83.pdf). Wniosek §7 o rzeczywistych przyrostach na dłuższych odcinkach zakłada także [etap 85](../deficit-85/Sra_etap85.pdf). §9 podaje warunek wystarczający do zgodności z zaokrągleniem poza zbiorem o znikomej częstości. Nie wykazaliśmy spełnienia tego warunku dla rzeczywistego deficytu.

Skrypt round86.py sprawdza symboliczną regułę różniczkowania, 48 wymiernych przykładów funkcji wklęsłych i 12 siatek jednostajnych. Nie wykorzystuje danych o $m(r)$.

Tekst jest projektem do niezależnego audytu. Nie zakłada RH i nie dowodzi jej. Nie został sformalizowany w Lean. Testy obejmują wskazane elementy rachunku.

## Odtworzenie obliczeń

[round86.py](round86.py) · [Wynik](round86.log) · [Sumy kontrolne](SHA256SUMS)

Testowano w Pythonie 3.12 bez optymalizacji, w katalogu etapu.

~~~sh
python3 -m pip install sympy==1.14.0 mpmath==1.3.0
sha256sum -c SHA256SUMS
python3 round86.py | cmp - round86.log
~~~

PDF można ponownie złożyć przez dwukrotne uruchomienie XeLaTeX z fontami Lato i Liberation Serif.
