# Tempo zbieżności m(r)/r do 2

Projekt Jana Chojnackiego · 4 grudnia 2026 · **Manuskrypt do niezależnej recenzji**

[Obie części w jednym PDF-ie, 28 stron](Tempo_Nuttalla.pdf) · [Pełne materiały ZIP](Tempo_Nuttalla_materialy.zip) · [Instrukcja odtworzenia](Instrukcja.txt)

Proponowany wynik dla minimalnej liczby całkowań jądra theta ma postać

$$
\frac{2r}{2r-m(r)}=\log r-\log\log r+1-\log\pi+o(1).
$$

Wynikałoby stąd, że $(2-m(r)/r)\log r\to 2$. Logarytmy są naturalne. Argument wymaga weryfikacji obu części. Nie podaje jawnego progu dla skończonych rzędów.

## Kolejność czytania

- [Część I](Dowod_deficytu.pdf) przedstawia dolne ograniczenie deficytu $2r-m(r)$. [Źródło LaTeX](Dowod_deficytu.tex)
- [Część II](Tempo.pdf) proponuje ograniczenie przeciwne. W §§7–9 wyprowadza zmianę znaku, wybierając spośród pięciu sąsiednich rzędów. §11 wskazuje miejsca wymagające niezależnej kontroli. [Źródło LaTeX](Tempo.tex)
- W wydaniu łącznym najnowsza część II znajduje się na początku. Wcześniejsza część I zaczyna się na stronie 14 i zachowuje własną numerację.

[Test modelu dwóch punktów](test_tempo.py) oraz [wyniki](wyniki.txt) służą do kontroli rachunków. Nie certyfikują znaku pełnego wyznacznika. Dowód nie został sformalizowany w Lean. Pliki można sprawdzić poleceniem `sha256sum -c SHA256SUMS`.

## English

This Polish research draft proposes a two-sided asymptotic estimate for the minimum integration order of the Riemann theta kernel. Both parts await independent review. The numerical checks concern the reduced model. See the [earlier limit paper and supplements](../limit-two/README.md) for background.
