# Etap 77. Dwa wyrazy w skali kwadratu odwrotności logarytmu

[Suplement, 10 stron PDF](Sra_etap77.pdf) · [Tekst na GitHubie](Sra_etap77.md) · [Źródło XeLaTeX](Sra_etap77.tex)

**Wynik warunkowy.** W oznaczeniach i przy przesłankach [etapu 75](../deficit-75/README.md) oraz [etapu 76](../deficit-76/README.md) po odjęciu obu pełnych funkcji zostaje

$$R^2\left[D_r-4Lz(L-\log y_0)-\frac{4dL+\mathcal C(L)}R\right]=4dL^2+C_{77}L+O(1).$$

Tutaj $R=\log r$, $L=\log R$, $D_r=(2r-m(r))RL/r$, $y_0=\pi/\sqrt8$, $4d=0{,}44288293815836\ldots$ i $C_{77}=2{,}02047281434742\ldots$. W tym etapie dla pozostałej reszty dowodzimy ograniczoności. Jej zbieżność wymaga dalszego argumentu.

## Metoda

Kluczowy jest §1, wzór (2) na błąd w skali siodła. Paragraf 2 wzmacnia oszacowanie dolne. W §§3–6 przybliżamy macierz mnożenia blokami o stałych współczynnikach. Znikanie parzystych momentów na półsferze i oszacowanie średniej wartości singularnych odwrotności pozwalają zbliżyć prostą całkowania do osi urojonej. W §§7–8 kontrolujemy kolejność wyboru stałych. W §9 przeliczamy wynik.

Argument nie wymaga RH. Pozostaje projektem do niezależnej kontroli analitycznej, bez formalizacji w Lean i bez efektywnej wartości stałej w reszcie.

## Kontrole odtwarzalne

[Skrypt](sharp77.py) · [Wynik](sharp77.log) · [Sumy kontrolne](SHA256SUMS)

W katalogu etapu w Pythonie 3.12 bez optymalizacji można wykonać

~~~sh
python3 -m pip install sympy==1.14.0 python-flint==0.9.0
sha256sum -c SHA256SUMS
python3 sharp77.py | cmp - sharp77.log
~~~

Skrypt sprawdza 32 parzyste momenty od 2 do 64, wyznaczniki i ślady odwrotności dla 60 bloków oraz przeliczenie modelu dla ośmiu wartości parametru. Te testy nie rozstrzygają znaku przy nieznanym minimum. PDF można odtworzyć przez dwukrotne uruchomienie XeLaTeX na źródle z fontami Lato i Liberation Serif.
