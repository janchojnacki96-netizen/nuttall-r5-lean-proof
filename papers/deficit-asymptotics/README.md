# Liczba całkowań jądra theta i tempo zbieżności m(r)/r do 2

Projekt Jana Chojnackiego · 4 grudnia 2026 · **Cztery części do niezależnej recenzji**

[Najnowsza część IV (PDF)](Prog.pdf) · [Wszystkie części, źródła i testy (ZIP)](Prog_materialy.zip) · [Program prognozujący](prognoza.py)

Niech $m(r)$ oznacza minimalną liczbę całkowań dla pełnego jądra, a $m_{12}(r)$ tę samą wielkość po zachowaniu tylko składników $n=1,2$. Część IV proponuje ograniczenie

$$
|m(r)-m_{12}(r)|\le 2
$$

dla wszystkich dostatecznie dużych rzędów oraz równość poza zbiorem gęstości zero. Argument zależy od oszacowań z części I–III. Nie znamy jawnego progu ważności. Wyniki nie zostały sformalizowane w Lean.

## Kolejność czytania

| Część | Zakres | Materiały |
|---|---|---|
| [I (PDF)](Dowod_deficytu.pdf) | Dolne ograniczenie deficytu $2r-m(r)$ | [LaTeX](Dowod_deficytu.tex) · [Testy](Czytaj_PL.txt) |
| [II (PDF)](Tempo.pdf) | Ograniczenie przeciwne i proponowana asymptotyka z poprawką drugiego rzędu | [LaTeX](Tempo.tex) · [Instrukcja](Instrukcja.txt) |
| [III (PDF)](Reszta.pdf) | Tempo zaniku reszty, porównanie dwóch jąder i test związku z zerami dzeta | [LaTeX](Reszta.tex) · [Instrukcja](Instrukcja_III.txt) |
| [IV (PDF)](Prog.pdf) | Przedział trzech liczb całkowitych i wzór zaokrąglający dla prawie wszystkich rzędów | [LaTeX](Prog.tex) · [Instrukcja](START.txt) |

W [wydaniu łącznym części I–II](Tempo_Nuttalla.pdf) część II jest na początku. Część I zaczyna się na stronie 14. Proponowany wspólny wniosek ma postać

$$
\frac{2r}{2r-m(r)}=\log r-\log\log r+1-\log\pi+o(1).
$$

Logarytmy są naturalne. Kolejne części rozwijają pytania pozostawione otwarte we wcześniejszych wersjach.

## Obliczenia

Programy wymagają Pythona 3 i pakietu `mpmath`. Dla części I potrzebny jest też `sympy`. Testy sprawdzają wybrane wzory i zachowanie modelu. Nie certyfikują minimalnej liczby całkowań dla konkretnego rzędu.

- [Model z części II](test_tempo.py) · [Wyniki](wyniki.txt)
- [Krzywe progowe z części III](test_reszta.py) · [Wyniki](res_test.txt)
- [Przeniesienie znaku z części IV](test_prog.py) · [Wyniki](prog1.txt)
- [Sprawdzenie programu prognozującego](check_predict.py) · [Wyniki](pred.txt)

Polecenie `sha256sum -c SHA256SUMS` sprawdza pliki w tym katalogu. Archiwa [I–II](Tempo_Nuttalla_materialy.zip), [I–III](Reszta_materialy.zip) i [I–IV](Prog_materialy.zip) zawierają kolejne wersje materiałów. W najnowszym archiwum wcześniejsze pakiety są zagnieżdżone.

## English

These Polish research drafts concern the minimum integration order of the Riemann theta kernel. Part IV proposes a uniform difference of at most two between the full and two-term kernels for sufficiently large orders, with equality of the minima on a set of natural density one. All four parts await independent review. See the [earlier limit paper and supplements](../limit-two/README.md) for background.
