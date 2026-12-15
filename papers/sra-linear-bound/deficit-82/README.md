# Etap 82. Ten sam próg dla wszystkich rzędów rozwinięcia

[PDF, 18 stron](Sra_etap82.pdf) · [Tekst na GitHubie](Sra_etap82.md) · [Źródło XeLaTeX](Sra_etap82.tex)

**Górna strona porównania.** Dla każdego ustalonego całkowitego $J\ge4$ i $\pi A e^{2A}=2(r-1)$ otrzymujemy przy założeniach §1

$$2r-m(r)=h_\star+O_J\left(\frac{2(r-1)}{A^{J+1}\log A}\right).$$

Funkcję $h_\star$ określa [etap 81, §12](../deficit-81/Sra_etap81.pdf). Jest wspólna dla wszystkich dokładności. Przejście do wzoru w zmiennej $r$ daje [etap 83](../deficit-83/Sra_etap83.pdf).

- §§1–3 porównują normy i dobierają funkcję do wyznacznika ze znanego poziomu.
- §§4–6a ograniczają wielomian i sumę pochodnych potrzebną po obrocie drogi całkowania.
- §§7–10 dowodzą dodatniości w centralnej części wagi i dokładnej tożsamości z minimum w fazie dolnej.
- §§11–16 obejmują zmianę stopnia, osłony poza obszarem głównym i sprzeczność z dolną granicą energii z [etapu 73](../deficit-73/Sra_etap73.pdf).

Skrypt check82.py sprawdza symbolicznie zmianę konturu i kluczową tożsamość. Dla dwóch wielomianów testowych sprawdza też osłony na wybranych punktach w arytmetyce Arb. To przykłady ze zmienioną skalą, bez wyznaczników rzeczywistego jądra.

Tekst jest projektem do niezależnego audytu. Nie zakłada RH i nie dowodzi jej. Nie został sformalizowany w Lean. Testy obejmują wskazane elementy rachunku.

## Odtworzenie obliczeń

[check82.py](check82.py) · [Wynik](check82.log) · [Sumy kontrolne](SHA256SUMS)

Testowano w Pythonie 3.12 bez optymalizacji, w katalogu etapu.

~~~sh
python3 -m pip install sympy==1.14.0 mpmath==1.3.0 python-flint==0.9.0
sha256sum -c SHA256SUMS
python3 check82.py | cmp - check82.log
~~~

PDF można ponownie złożyć przez dwukrotne uruchomienie XeLaTeX z fontami Lato i Liberation Serif.
