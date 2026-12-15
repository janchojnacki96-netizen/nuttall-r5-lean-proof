# Etap 84. Dokładne współczynniki przez odwrócenie zmiennych Tody

[PDF, 9 stron](Sra_etap84.pdf) · [Tekst na GitHubie](Sra_etap84.md) · [Źródło XeLaTeX](Sra_etap84.tex)

**Algorytm dla dowolnej pary indeksów.** W [etapie 83](../deficit-83/Sra_etap83.pdf) oznaczyliśmy przez $c_{n,j}$ współczynnik przy $v^n u^j$ w funkcji $\mathcal A$. W rozwinięciu znormalizowanego deficytu mnoży on $L^{n-j}/R^n$. Po odwróceniu zmiennych w równaniu Tody wszystkie ślady i normę otrzymujemy z tej samej średniej.

- §§1–4 wyprowadzają wzór i uzasadniają przejście do połowy stopnia współczynnik po współczynniku.
- §§5–6 dają dokładne $N_4$ i $H_3$ bez obcinania szeregu w stopniu. Skrypt hodo84.py sprawdza redukcję symboliczną. Wynik zgadza się z [innym wyprowadzeniem](../deficit-81/exact81.py).
- §7 opisuje zbiór stałych wystarczających do obliczeń w dowolnym rzędzie.
- §8 opisuje dwie interpolacje. Skrypt all84.py używa przedziałów Arb, domyślnie do $n=j=5$. Pierwsze dwa argumenty to indeksy, trzeci to precyzja w bitach. Przy zbyt szerokich przedziałach należy podnieść precyzję. Koszt rośnie z indeksami.

[Przekątna do 10 przy 520 bitach](diagonal10.txt) zawiera też $c_{10,10}=1917{,}90068106190296\ldots$. Są to współczynniki modelu. Ich interpretacja dla rzeczywistych znaków zależy od [etapów 81–82](../deficit-82/README.md).

Tekst jest projektem do niezależnego audytu. Nie zakłada RH i nie dowodzi jej. Nie został sformalizowany w Lean. Testy obejmują wskazane elementy rachunku.

## Odtworzenie obliczeń

[all84.py](all84.py) · [Wynik](all84.log) · [hodo84.py](hodo84.py) · [Wynik](hodo84.log) · [Sumy kontrolne](SHA256SUMS)

Testowano w Pythonie 3.12 bez optymalizacji, w katalogu etapu.

~~~sh
python3 -m pip install sympy==1.14.0 mpmath==1.3.0 python-flint==0.9.0
sha256sum -c SHA256SUMS
python3 all84.py | cmp - all84.log
python3 hodo84.py | cmp - hodo84.log
python3 all84.py 10 10 520 | cmp - diagonal10.txt
python3 all84.py 7 5 480
~~~

PDF można ponownie złożyć przez dwukrotne uruchomienie XeLaTeX z fontami Lato i Liberation Serif.
