# Etap 88. Usunięcie wyrazu sześciennego z fazy

[PDF, 13 stron](Sra_etap88.pdf) · [Tekst na GitHubie](Sra_etap88.md) · [Źródło XeLaTeX](Sra_etap88.tex)

**Dalsze wzmocnienie przy przesłankach etapów 81–82.** Przy $R=\log r,\ L=\log R$ i $D_r=(2r-m(r))RL/r$ w §12 proponujemy dla pewnego $c_*>0$ oszacowanie

$|D_r-\mathcal A(1/L,L/R)|=O(\exp(-c_* R^{3/4})).$

Dotyczy ono całej funkcji z [etapu 83](../deficit-83/Sra_etap83.pdf). Dla samego minimum osłona po pomnożeniu przez $r/(RL)$ rośnie. W szczególności nie rozstrzyga kwestii zaokrąglania z [etapu 86](../deficit-86/Sra_etap86.pdf).

- W [etapie 87](../deficit-87/Sra_etap87.pdf) uzyskaliśmy wykładnik $2/3$. W §§1–8 wydzielamy z fazy wyraz sześcienny za pomocą pary czynników wymiernych i dochodzimy do $69/100$. W §5 korzystamy z obrotu w zmiennej wagi, żeby utrzymać wymagany zakres argumentu jądra.
- W §§9–10 stosujemy siatkę kątów dla dowolnego ustalonego wykładnika między $2/3$ a $3/4$. Po zaokrągleniu krotności zachowujemy dokładnie skorygowany wyraz liniowy.
- W §§11–12 liczba kątów rośnie. Krytyczne miejsca do audytu to oddalenie biegunów od obracanej drogi, stałe przy błędach pochodnych i kolejność wyboru parametrów. Nie wyznaczamy progu liczbowego.

Skrypt angles88.py sprawdza rachunek symboliczny i pięć przykładów sum kątowych w arytmetyce Arb. Obejmuje siatki od 4 do 374 kątów. Nie testuje znaków wszystkich minorów. Główne twierdzenie o istnieniu rozwinięcia z etapu 83 nie wymaga tego wzmocnienia.

Tekst jest projektem do niezależnego audytu. Nie zakłada RH i nie dowodzi jej. Nie został sformalizowany w Lean. Testy obejmują wskazane elementy rachunku.

## Odtworzenie obliczeń

[angles88.py](angles88.py) · [Wynik](angles88.log) · [Sumy kontrolne](SHA256SUMS)

Testowano w Pythonie 3.12 bez optymalizacji, w katalogu etapu.

~~~sh
python3 -m pip install sympy==1.14.0 mpmath==1.3.0 python-flint==0.9.0
sha256sum -c SHA256SUMS
python3 angles88.py | cmp - angles88.log
~~~

PDF można ponownie złożyć przez dwukrotne uruchomienie XeLaTeX z fontami Lato i Liberation Serif.
