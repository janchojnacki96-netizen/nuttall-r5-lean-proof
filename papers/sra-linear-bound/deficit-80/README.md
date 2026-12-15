# Etap 80. Mniejszy błąd dzięki parze sprzężonych czynników

[Suplement, 12 stron PDF](Sra_etap80.pdf) · [Tekst na GitHubie](Sra_etap80.md) · [Źródło XeLaTeX](Sra_etap80.tex)

**Warunkowe wzmocnienie [etapu 79](../deficit-79/README.md).** Dla jądra $S(t)=\Phi(\sqrt t)$ i minimum $m(r)$ z [etapu 75, §1](../deficit-75/Sra_etap75.pdf) piszemy $R=\log r$, $L=\log R$, $D_r=(2r-m(r))RL/r$, $y_0=\pi/\sqrt8$ i $d=y_0-1$. Przy założeniach analitycznych tamtej pracy oraz z wykorzystaniem etapów 76–79 otrzymujemy

$$D_r=4Lz(L-\log y_0)+\frac{4dL+\mathcal C(L)}R+\frac{4dL^2+C_{77}L+\mathcal D(L)}{R^2}+O(R^{-5/2}).$$

Do obliczania pełnych funkcji służą [§§1 i 15 etapu 79](../deficit-79/Sra_etap79.pdf). Przy samym minimum odpowiada to błędowi rzędu $r/((\log r)^{7/2}\log\log r)$. Ta skala rośnie, mimo że jej stosunek do głównego wyrazu maleje. Wynik nie pozwala zaokrąglać przybliżenia do dokładnego minimum.

## Które kroki są nowe

| Fragment | Argument |
|---|---|
| §§1–3 | Dodatnia waga z dwóch sprzężonych czynników, oszacowanie normalizacji przez styczną i kontrola wariancji |
| §4 oraz niezależnie §11 | Przeniesienie pochodnych przed obrotem promienia lub wprowadzenie pomocniczej zmiennej dodatniej |
| §§5–6 | Znikanie czwartego współczynnika logarytmu i wklęsłość w kwadracie części urojonej |
| §§7–9 | Zachowanie ujemnego wyrazu kwadratowego i rozdzielenie zakresów zależnie od stopnia i modułu |
| §10 | Sprzeczność z dolną granicą energii transformaty oraz powrót do rzędu fizycznego |

Jest to projekt dowodu wymagający niezależnego audytu wraz z wcześniejszymi zależnościami. Nie zakłada RH i nie rozstrzyga jej prawdziwości. Nie został sformalizowany w Lean. Otwarte pozostają jawna stała w błędzie, efektywny próg i następna grupa współczynników.

## Kontrole odtwarzalne

[Para sprzężona](pair80.py) · [Wynik](pair80.log) · [Całka pomocnicza](subordination80.py) · [Wynik](subordination80.log) · [Sumy kontrolne](SHA256SUMS)

W katalogu etapu w Pythonie 3.12 bez optymalizacji można wykonać

~~~sh
python3 -m pip install sympy==1.14.0 mpmath==1.3.0
sha256sum -c SHA256SUMS
python3 pair80.py | cmp - pair80.log
python3 subordination80.py | cmp - subordination80.log
~~~

Skrypty sprawdzają symbolicznie kalibrację i wklęsłość, wykonują 51 kontroli momentów oraz porównują numerycznie cztery całki zespolone z §11. To kontrole elementów rachunku. Jednostajność oszacowań wymaga argumentu analitycznego. PDF można zbudować przez dwukrotne uruchomienie XeLaTeX z fontami Lato i Liberation Serif.
