# Etap 70. Jak szybko deficyt Sry zbliża się do granicy?

[PDF, 22 strony](Sra_etap70.pdf) · [Tekst na GitHubie](Sra_etap70.md) · [Źródło XeLaTeX](Sra_etap70.tex) · [Skrypt weryfikujący](verify70.sh)

**Audyt wewnętrzny i projekt dowodu warunkowego.** Niech $m(r)$ będzie minimalną liczbą całkowań jądra $S(t)=\Phi(\sqrt t)$ z §1. Przy wynikach wcześniejszych prac wymienionych poniżej otrzymujemy

$$
\frac{(2r-m(r))\log r\,\log\log r}{r}=
\sqrt2\,\pi-4+
O\left(\frac{\log\log\log r}{\log\log r}\right).
$$

Oznacza to, że dla wszystkich dostatecznie dużych rzędów odległość od granicy jest ograniczona przez stałą razy podany iloraz logarytmów. Wzór (1) w PDF rozdziela oszacowania z dołu i z góry. Nie znamy progu liczbowego, optymalnej wielkości błędu ani znaku kolejnej poprawki. Dowód nie zakłada RH. Pozostaje do niezależnej recenzji, bez formalizacji w Lean.

## Co sprawdzono

| Zagadnienie | Wynik audytu |
|---|---|
| Pochodna przy przejściu od części III [etapu 65](../upper-bound/Sra_dowod.pdf) do H+ | §§5–7 i 11–14 rozdzielają błąd na stałym dysku oraz wykładniczo małe poprawki. Otrzymujemy oszacowania także dla rosnącego odcinka. |
| Pełna dolna granica z [etapu 66](../audit-66/Sra_etap66.pdf) | §§2–12 kontrolują kurczący się zapas. Wybór $\lambda=d-1/\log A$ pozwala uzyskać (8) przy wszystkich dużych rzędach. |
| Górna granica [etapu 69](../deficit-69/Sra_etap69.pdf) | §§14–19 zachowują dodatkowy poziom na brzegu i wyprowadzają oszacowanie na rosnącym prostokącie. Do sprzeczności wystarcza jeden składnik theta wykryty w zwężającym się paśmie. |

Nowy tekst przyjmuje z etapu 65 wyniki części I i II dla ograniczonego $z$, lokalną analizę siodła, konstrukcję rozwiązania pomocniczego i porównanie pierwszego konturu w części III oraz kryterium wrońskianowe z IV §4. Z etapu 69 korzysta z przekształceń algebraicznych, parzystości jądra i transformacji theta. Pełny wzór na gęstość widmową z etapu 69 nie jest potrzebny. Odniesieniem jest [wersja 6c4883c](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/tree/6c4883cf9b2ac0f2ad6a1d3104a4a2ef6930e517/papers/sra-linear-bound).

## Nowe certyfikaty

- [angles70.py](angles70.py) sprawdza III (11) alternatywną metodą przy użyciu wyłącznie biblioteki standardowej Pythona. [bernstein70.csv](bernstein70.csv) zawiera dokładne wartości 91 współczynników w bazie Bernsteina. [angles70.log](angles70.log) podaje ścisłe dolne granice. Przy zwykłym uruchomieniu program porównuje ułamki z zapisanym plikiem.
- [packet70.py](packet70.py) korzysta z arytmetyki przedziałowej Arb. [packet70.log](packet70.log) dokumentuje oszacowanie z §§20–21 na ciągłym zakresie parametrów, z ograniczeniem ogona sumy. Próg $N_*\ge 2^{24}$ odnosi się tylko do lokalnego iloczynu skalarnego. Nie jest progiem dla $r$.
- [SHA256SUMS](SHA256SUMS) obejmuje wszystkie pozostałe pliki tego katalogu.

## Jak odtworzyć sprawdzenia

Użyto Pythona 3.12 na Linuksie. W katalogu niniejszego suplementu wystarczą poniższe polecenia.

~~~sh
python3 -m pip install python-flint==0.9.0
bash verify70.sh
~~~

Pełna kontrola wymaga trzech sąsiednich katalogów z tej samej wersji repozytorium i narzędzi wymienionych w [instrukcji etapu 65](../upper-bound/README.md), w tym kompilatora g++.

~~~sh
python3 -m pip install sympy==1.14.0
bash verify70.sh --full
~~~

Pełny przebieg porównuje oba strumienie wyjścia programu etapu 65 z jego dziennikiem oraz wyniki check66.py i check69.py z opublikowanymi logami. Testy są kontrolą rachunków. Nie zastępują dowodu jednostajności ani niezależnego audytu analizy zespolonej.

Skład PDF można ponowić w osobnym katalogu z plikiem TeX, uruchamiając dwukrotnie **xelatex Sra_etap70.tex** z fontami Lato i Liberation Serif.
