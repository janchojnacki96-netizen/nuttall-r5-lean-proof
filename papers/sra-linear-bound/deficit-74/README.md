# Etap 74. Drugi wyraz z równania Tody i próg znaków

[Suplement, 12 stron PDF](Sra_etap74.pdf) · [Tekst na GitHubie](Sra_etap74.md) · [Dziennik obliczeń](checks74.log)

**Wynik częściowy.** Przy przesłankach etapu 73 wyznaczamy poprawkę do logarytmu normy oraz do śladu macierzy mnożenia. Dają one $N=(1-3\log 2)/2$ i $g=1/2+\log 2$. Z tych wielkości definiujemy w §6 próg porównawczy.

W normalizacji $D_r$ współczynnik przy $1/\log r$ dla tego progu wynosi **1,36565198348689…**. Dla rzeczywistego minimum pozostaje hipotezą. Paragrafy 9–10 wskazują konkretną stratę przy szacowaniu przez maksimum modułu, także po doborze osobnego okręgu dla każdego stopnia. W §11 podajemy dwa testy znaków potrzebne do potwierdzenia kandydata.

## Co zostało ustalone

Przy założeniach [etapu 73](../deficit-73/README.md) oraz jego wcześniejszych zależności otrzymujemy wzory (4)–(5) dla jądra Sry. W [wersji odniesienia](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/tree/08118643037aa3b2806cd692d1f2eb1050684cab/papers/sra-linear-bound) te wyrazy mieściły się w reszcie. Kluczowe są [etap 65, część III](../upper-bound/Sra_dowod.pdf) i [etap 70, §§5 i 13](../audit-70/Sra_etap70.pdf).

| Wielkość | Wartość przybliżona | Znaczenie |
|---|---:|---|
| $C_{\rm sk}$ | 0,3824048990 | Wkład samej zmiany skali w §1 |
| $N$ | −0,5397207708 | Drugi wyraz logarytmu normy w §5 |
| $g$ | 1,1931471806 | Pierwsza poprawka względna do śladu w §5 |
| $H_*$ | 0,1229058856 | Przesunięcie progu porównawczego w §6 |
| $C_{\rm por}$ | 1,3656519835 | Kandydat po przeliczeniu do skali z etapów 71–73 |

Brakuje dowodu, że $\Delta(r)-\widehat\Delta=o(U/\ell)$. Nie ustalono istnienia poszukiwanej granicy dla rzeczywistego minimum. Wniosek o ograniczeniu metody dotyczy majorant (7)–(8). Argument wymaga niezależnej recenzji, nie został sformalizowany w Lean i nie zakłada RH.

## Odtwarzanie kontroli

[Źródło XeLaTeX](Sra_etap74.tex) · [Kod Python](check74.py) · [Dziennik obliczeń](checks74.log) · [Sumy kontrolne](SHA256SUMS)

Użyto Pythona 3.12 na Linuksie bez optymalizacji. W katalogu suplementu można wykonać

~~~sh
python3 -m pip install sympy==1.14.0 python-flint==0.9.0
sha256sum -c SHA256SUMS
python3 check74.py | cmp - checks74.log
(cd ../deficit-73 && sha256sum -c SHA256SUMS && python3 check73.py | cmp - checks73.log)
~~~

Skrypt sprawdza rachunek symboliczny i przedziały dla stałych. Osobno rozwija rekurencję (2) przy danych z samej fazy siodłowej. Zamiast wstawiać rozwiązanie ciągłe, buduje współczynniki po kolei dla każdego indeksu. Przy wzroście poziomu z 64 do 16 384 różnica względem $N$ spada z około 0,005405 do 0,00002047. Ta próba dotyczy współczynnika normy. Nie oblicza $m(r)$ ani znaków na nieznanych poziomach.

PDF można odtworzyć przez dwukrotne uruchomienie XeLaTeX na Sra_etap74.tex z fontami Lato i Liberation Serif.
