# Ile całkowań wystarcza dla jądra Sry?

[Pełny tekst po polsku, PDF, 50 stron](Sra_dowod.pdf) · [Czytaj na GitHubie](Sra_dowod.md) · [Źródło do składu](Sra_dowod.tex) · [Dziennik obliczeń](checks/replay.log)

**Projekt dowodu do niezależnego audytu.** Dla jądra $S(t)=\Phi(\sqrt t)$ proponowane oszacowanie dla wszystkich dostatecznie dużych całkowitych $r$ ma postać

$$
m_{\rm Sra}(r)\le 2r-\left\lfloor\frac{r}{16\log r\,\log\log r}\right\rfloor.
$$

Symbol $m_{\rm Sra}(r)$ oznacza najmniejszą liczbę całkowań od zmiennej dolnej granicy do nieskończoności, po której wszystkie minory jądra sumy do rzędu $r$ mają wymagany słaby znak. Dla rzędu $j$ mnożnik znaku to $(-1)^{j(j-1)/2}$. Dowód prowadzi do ścisłych znaków na ściśle rosnących ciągach węzłów.

Oszczędność względem $2r$ rośnie bez ograniczenia, a jej udział w $r$ dąży do zera. Wniosek $m_{\rm Sra}(r)\le 2r-2$ dla dużych $r$ można uzyskać już bez rozszerzenia z części IV §§1–2. Logarytmy są naturalne. Próg początkowy pozostaje nieznany.

Tekst łączy argumenty z etapów 50–52, 61, 64 i 65. Wprowadza osobny dowód jednostajności przy $z\to0$ i wspólny sposób przenoszenia błędów. Do lektury wystarcza ten katalog. Wcześniejsze prace o dolnym ograniczeniu i deformacjach potęgowych są odrębne. W tym dowodzie nie zakłada się RH i nie ustala wartości granicy ilorazu $m_{\rm Sra}(r)/r$.

## Jak czytać dowód

Podział wynika ze zmiennej $z=m/(\pi e^{4\sqrt t})$. Dla ustalonego $m$ odległemu końcowi półosi odpowiada $z\to0$, a punktowi $t=0$ odpowiada $z=m/\pi$. Numery paragrafów i równań są lokalne w każdej części.

| Strony PDF | Co trzeba wykazać | Gdzie sprawdzić |
|---|---|---|
| 1–2 | Definicja całki, kondensacja i rekurencja dla ilorazów | Wprowadzenie |
| 3–17 | Dodatniość do rzędu większego niż $m/2$ o stały ułamek na każdym ustalonym $[96,B]$ | I §§2–9 o fazie i promieniach, I §§10–15 o stabilności |
| 18–19 | Jeden próg na $m$ przy $z$ dowolnie bliskim zeru | II §§1–2 |
| 20–29 | Znaki do $1+\lfloor0{,}5001m\rfloor$ na pozostałym zakresie $z\le96$ | II §§3–7 i cztery certyfikaty w II §§8–12 |
| 30–46 | Znaki do $1+\lfloor m/2\rfloor$ dla dużego $z$, również w zerze | III §§2–17 |
| 47–48 | Dodatkowe rzędy dzięki zmianie skali i silniejszemu oszacowaniu fazy | IV §§1–2 |
| 49–50 | Wspólny próg, zaokrąglenie i przejście do wszystkich minorów | IV §§3–4 |

Najpierw wybiera się stałą $A_0$ z obszaru dużego $z$. Dopiero potem ustala się $B=\max(96,A_0 e^{2A_0})$ w części I. Dzięki temu stałe zależne od $B$ nie muszą działać dla nieograniczonego $B$.

## Jak odtworzyć obliczenia

Sprawdzono na Linuksie z Pythonem 3.12.16, Bash i GCC 14.2.0. Potrzebny jest kompilator g++ z C++17, typem `__int128` i obsługą UBSan. Po pobraniu katalogu lub rozpakowaniu archiwum uruchom w katalogu zawierającym ten plik poniższe polecenia.

~~~sh
sha256sum -c SHA256SUMS
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r checks/requirements.txt
bash check_all.sh
~~~

[check_all.sh](check_all.sh) wykonuje testy w katalogu tymczasowym i usuwa tylko tę kopię. Wyłącza optymalizację Pythona, żeby asercje pozostały aktywne. Pełny przebieg kończy się wierszem „All checks finished successfully.” Plik SHA256SUMS obejmuje źródła, dokument, kod i dzienniki. Pomija samo archiwum i własną sumę.

| Fragment | Program | Zakres kontroli |
|---|---|---|
| I §§3–9 | [radius.py](checks/radius.py), [initial.py](checks/initial.py), [phase.py](checks/phase.py) | Nierówności dla promienia, konturu i ruchomego końca w arytmetyce Arb przy 96 i 180 bitach |
| I i IV | [algebra65.py](checks/algebra65.py) | Wybrane tożsamości, normalizacje i zmiana siatki |
| II A–D | [50](checks/earlier/50/check.cpp), [51](checks/earlier/51/check.cpp), [52](checks/earlier/52/check.cpp), [61](checks/earlier/61/strip/extend.cpp) | Arytmetyka przedziałowa na liczbach całkowitych dla czterech przedziałów, z dodatkowymi skryptami algebra.py |
| III §§9, 16–17 | [constants.py](checks/earlier/64/constants.py) | Osłony na całych przedziałach kątów w arytmetyce Arb |
| III §§11–15 | [algebra.py](checks/earlier/64/algebra.py), [endpoint.py](checks/earlier/64/endpoint.py) | Tożsamości i osobny test punktowy 54 855 przypadków. Test punktowy nie służy do interpolacji |

Dla części I uzyskano przy obu precyzjach 2079 przedziałów dla pierwszego konturu oraz 82 007 i 14 788 dla dwóch części testu końca. Wynik rozstrzygają porównania przedziałowe w kodzie. Liczby dziesiętne w dzienniku i CSV są do odczytu. Niektóre skrypty kontrolują również dodatkowe tożsamości z wcześniejszych etapów, które nie są przesłankami tego oszacowania.

## Skład dokumentu i granice weryfikacji

Do kompilacji potrzebny jest XeLaTeX z pakietami wymienionymi w źródle oraz fonty Liberation Serif i Lato. Dwa przebiegi tworzą zakładki PDF.

~~~sh
xelatex -interaction=nonstopmode -halt-on-error Sra_dowod.tex
xelatex -interaction=nonstopmode -halt-on-error Sra_dowod.tex
~~~

Programy zakończyły się poprawnie. Nadal wymagają recenzji przejście do pojedynczego wiersza w I §14, jednostajność reszt w II §§1–2, deformacje konturów i przejścia graniczne w III §§10–15 oraz nierówność IV (15). Ten katalog nie zawiera formalizacji w Lean. Nie ma tu twierdzenia o każdym małym rzędzie ani dowodu hipotezy Riemanna.
