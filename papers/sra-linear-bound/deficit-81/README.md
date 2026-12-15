# Etap 81. Jedno równanie dla progu znaków

[PDF, 17 stron](Sra_etap81.pdf) · [Tekst na GitHubie](Sra_etap81.md) · [Źródło XeLaTeX](Sra_etap81.tex)

**Pierwsza strona porównania.** Dla $S(s)=\Phi(\sqrt s)$ i minimum $m(r)$ z §1 wprowadzamy funkcję analityczną $\mathcal Q_0$ oraz jedno równanie określające $h_\star$. Przy założeniach pracy dla $\pi A e^{2A}=2(r-1)$ mamy $2r-m(r)\ge h_\star-O(A/\log A)$. Drugi kierunek jest w [etapie 82](../deficit-82/Sra_etap82.pdf).

- §§2–5 podają normę, w której ciągłe równanie Tody jest kontrakcją, i porównują rozwiązanie z danymi dyskretnymi. Przejście dyskretne wymaga m.in. argumentu blokowego z etapów 65 i 70.
- §§6–12 wyprowadzają próg. W §10 nierówność $x-1-\log x\ge0$ kontroluje różnicę faz w punkcie możliwej utraty znaku. Osobny wybór zapasu w §12 daje mocniejszą dolną granicę.
- §§13–16 dotyczą stałych modelu. Rachunek przedziałowy i rachunek symboliczny dają zgodne wartości $H_3$. [Etap 84](../deficit-84/Sra_etap84.pdf) podaje inną drogę do tej samej stałej.

Skrypt lower81.py sprawdza tożsamość w miejscu kontaktu, sześć przykładowych całek i dwa końce. Skrypt series81.py używa 610 wyrazów z oszacowaniem ogona i arytmetyki Arb. Skrypt exact81.py importuje z niego dane początkowe i sprawdza równania, funkcje pierwotne i wartości brzegowe jako tożsamości symboliczne.

Tekst jest projektem do niezależnego audytu. Nie zakłada RH i nie dowodzi jej. Nie został sformalizowany w Lean. Testy obejmują wskazane elementy rachunku.

## Odtworzenie obliczeń

[exact81.py](exact81.py) · [Wynik](exact81.log) · [lower81.py](lower81.py) · [Wynik](lower81.log) · [series81.py](series81.py) · [Wynik](series81.log) · [Sumy kontrolne](SHA256SUMS)

Testowano w Pythonie 3.12 bez optymalizacji, w katalogu etapu.

~~~sh
python3 -m pip install sympy==1.14.0 mpmath==1.3.0 python-flint==0.9.0
sha256sum -c SHA256SUMS
python3 exact81.py | cmp - exact81.log
python3 lower81.py | cmp - lower81.log
python3 series81.py | cmp - series81.log
~~~

PDF można ponownie złożyć przez dwukrotne uruchomienie XeLaTeX z fontami Lato i Liberation Serif.
