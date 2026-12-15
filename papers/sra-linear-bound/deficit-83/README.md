# Etap 83. Czy istnieje wzór do dowolnego rzędu?

[PDF, 13 stron](Sra_etap83.pdf) · [Tekst na GitHubie](Sra_etap83.md) · [Źródło XeLaTeX](Sra_etap83.tex)

**Główna odpowiedź na pytanie o istnienie wzoru.** Przy przesłankach [etapu 81](../deficit-81/Sra_etap81.pdf) i [etapu 82](../deficit-82/Sra_etap82.pdf) dla $R=\log r,\ L=\log R$ istnieje jeden analityczny model $\mathcal A(u,v)$. Dla każdego z góry wybranego $N\ge0$

$$\frac{(2r-m(r))RL}{r}=\sum_{n=0}^N \left(\frac LR\right)^n f_n(1/L)+O_N((L/R)^{N+1}),\qquad f_n(u)=[v^n]\mathcal A(u,v).$$

W §1 są dwa równania wyznaczające model. §2 dowodzi jednoznaczności, a §3 daje dwa pierwsze współczynniki każdej grupy. W szczególności każde $f_n(0)=\pi\sqrt2-4$. W §§4–5 jest 28 współczynników. Pełne wcześniejsze grupy muszą pozostać w oszacowaniu. Sama tabela ich nie zastępuje.

§§6–9 dają dodatkową osłonę różnicy między wynikiem znormalizowanym a całym modelem. Ten fragment można pominąć przy sprawdzaniu głównego twierdzenia. [Etap 85](../deficit-85/Sra_etap85.pdf) i [etap 87](../deficit-87/Sra_etap87.pdf) badają silniejsze wersje. [Etap 86](../deficit-86/Sra_etap86.pdf) rozstrzyga osobne pytanie o błąd przed zaokrągleniem.

Skrypt physical83.py sprawdza pierwszą pochodną, tożsamość dla drugiej poprawki i 28 współczynników przez podstawianie szeregów skończonych z użyciem Arb. [Algorytm z etapu 84](../deficit-84/all84.py) pozwala wybrać inne indeksy.

Tekst jest projektem do niezależnego audytu. Nie zakłada RH i nie dowodzi jej. Nie został sformalizowany w Lean. Testy obejmują wskazane elementy rachunku.

## Odtworzenie obliczeń

[physical83.py](physical83.py) · [Wynik](physical83.log) · [Sumy kontrolne](SHA256SUMS)

Testowano w Pythonie 3.12 bez optymalizacji, w katalogu etapu.

~~~sh
python3 -m pip install sympy==1.14.0 mpmath==1.3.0 python-flint==0.9.0
sha256sum -c SHA256SUMS
python3 physical83.py | cmp - physical83.log
~~~

PDF można ponownie złożyć przez dwukrotne uruchomienie XeLaTeX z fontami Lato i Liberation Serif.
