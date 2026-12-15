# Etap 78. Stały wyraz trzeciej grupy poprawek

[Suplement, 23 strony PDF](Sra_etap78.pdf) · [Tekst na GitHubie](Sra_etap78.md) · [Źródło XeLaTeX](Sra_etap78.tex)

**Wynik warunkowy.** Przy przesłankach [etapu 75](../deficit-75/README.md) oraz z wykorzystaniem [76](../deficit-76/README.md) i [77](../deficit-77/README.md) otrzymujemy granicę wyrażenia, dla którego poprzedni etap dawał ograniczoność.

$$R^2\left[D_r-4Lz(L-\log y_0)-\frac{4dL+\mathcal C(L)}R\right]-4dL^2-C_{77}L \longrightarrow 1{,}63998959864539\ldots$$

Używamy $R=\log r$, $L=\log R$ i $D_r=(2r-m(r))RL/r$. Stała składa się z dwóch części. Przeliczenie zmiennej daje 0,55487807022413…, a przesunięcie progu wnosi 16 razy 0,06781947052632….

## Jak powstały obie granice

- W §§1–7 rozwijamy równanie Tody i uwzględniamy zmianę położenia minimum. W §8 przeliczamy wynik na rząd $r$. W §9 obliczamy w postaci zamkniętej trzeci współczynnik logarytmu normy.
- W §§10–12 zachowujemy trzy ślady macierzy. W §§13–15 zmieniamy dodatnią wagę w transformacie Fouriera. Dzięki rozkładowi wielomianu kontrolujemy zmianę jej modułu po obrocie drogi całkowania.
- W §§16–19 nowa waga kompensuje poprawkę kwadratową i sześcienną w obu oszacowaniach. Paragrafy 20–22 dotyczą pozostałych zakresów oraz wykrycia sygnału theta.

To projekt dowodu wymagający niezależnego audytu analitycznego. Nie zakłada RH. Nie daje efektywnego progu ani dokładnego minimum dla zadanego rzędu. Nie jest sformalizowany w Lean.

## Kontrole odtwarzalne

| Obszar | Kod | Wynik |
|---|---|---|
| Siodło, gamma, współczynniki i 360 wyrazów szeregu w każdym z trzech wierszy | [next78.py](next78.py) | [next78.log](next78.log) |
| Zamknięte rozwiązania równania i funkcje pierwotne | [exact78.py](exact78.py) | [exact78.log](exact78.log) |
| Wielomian, obrót promienia i całka Gaussa | [window78.py](window78.py) | [window78.log](window78.log) |

W katalogu etapu w Pythonie 3.12 bez optymalizacji można wykonać

~~~sh
python3 -m pip install sympy==1.14.0 python-flint==0.9.0 mpmath==1.3.0
sha256sum -c SHA256SUMS
python3 next78.py | cmp - next78.log
python3 exact78.py | cmp - exact78.log
python3 window78.py | cmp - window78.log
~~~

Testy wielomianu obejmują 68 par stopni i 1360 dokładnych porównań nierówności. Dodatkowe cztery próby całek zespolonych są numeryczne. Wszystkie te kontrole dotyczą kroków rachunku. Dowód jednostajności wymaga analizy zamieszczonej w tekście. [Sumy kontrolne](SHA256SUMS) obejmują również PDF, który można odtworzyć przez dwukrotne uruchomienie XeLaTeX z fontami Lato i Liberation Serif.
