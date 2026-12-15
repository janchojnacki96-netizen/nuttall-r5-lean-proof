# Jądro Sry i granica liczby całkowań

## Etapy 89–100. Kiedy można zaokrąglić wynik?

**Projekt dowodu warunkowego dla jądra Sry.** Najkrótsza lektura to [etap 100, strona 1 i §§8–11](deficit-100/Sra_etap100.pdf). Badamy najmniejszą liczbę całkowań $m(r)$ potrzebną do zachowania wymaganych znaków wszystkich minorów do rzędu $r$ dla $S(s)=\Phi(\sqrt s)$. Definicja i wcześniejsze przesłanki są w [etapie 81 §1](deficit-81/Sra_etap81.pdf).

**Najważniejsze wnioski przy przyjętych założeniach**

- Samo zaokrąglenie funkcji z etapu 83 zawyża $m(r)$ o wielkość rosnącą do nieskończoności. W [etapie 95 §13](deficit-95/Sra_etap95.pdf) po podzieleniu tej różnicy przez $\log r/\log\log r$ otrzymujemy na zbiorze gęstości 1 granicę $3/4$. Pełny zbiór punktów skupienia to $[3/4,5/4]$.
- Po uwzględnieniu fazy i parzystości [etap 99](deficit-99/Sra_etap99.pdf) daje wzór $m(r)=2(r-1)-\lfloor g_{j_0}(r)\rfloor$ poza zbiorem o liczności do $R$ ograniczonej przez $O(R^{2/3}(\log R)^C)$ dla pewnej stałej $C$. Obie gałęzie definiuje [etap 98 A1](deficit-98/Sra_etap98.pdf). Wyłączenia dotyczą gwarancji tego wzoru. Nie ustalamy, na ilu wyłączonych rzędach jego wynik faktycznie jest błędny.
- Dla **każdego dostatecznie dużego rzędu** [etap 100](deficit-100/Sra_etap100.pdf) zawęża odpowiedź do trzech kolejnych liczb. Ponadto $0\le m(r+1)-m(r)\le4$. W granicy połowa kroków ma wielkość 0 i połowa ma wielkość 4. Krok o 3 występuje rzadziej, lecz jego liczba rośnie do nieskończoności. Dokładniejsze częstości podaje §10.

### Jak czytać dowód

| Etap | Gdzie sprawdzić dany krok |
|---|---|
| [89](deficit-89/Sra_etap89.pdf) | Poprawka $11L/4$ do logarytmu normy i jej stała |
| [90](deficit-90/Sra_etap90.pdf) i [91](deficit-91/Sra_etap91.pdf) | Wykluczenie zwykłego zaokrąglania i zysk z oscylacji |
| [92](deficit-92/Sra_etap92.pdf) | Odrębny argument potęgowy rozwijający etap 88. Dalsza droga go nie wymaga |
| [93](deficit-93/Sra_etap93.pdf) | Dwa wyrazy rozwinięcia zmiany macierzy, w tym pierwszy składnik przy zanikającej sumie Gaussa |
| [94](deficit-94/Sra_etap94.pdf) i [95](deficit-95/Sra_etap95.pdf) | Wybór złego znaku w zerze, kontrola całej półosi i wzór z błędem ograniczonym |
| [96](deficit-96/Sra_etap96.pdf) | Prostsze zaokrąglanie dla zbioru gęstości 1 i rozkład reszty |
| [97](deficit-97/Sra_etap97.pdf) | Dwie funkcje jednej zmiennej, kryterium z marginesem i przypadek nierozstrzygnięty |
| [98](deficit-98/Sra_etap98.pdf) i [99](deficit-99/Sra_etap99.pdf) | Dokładniejsze progi, krzywizna i liczba wyjątków |
| [100](deficit-100/Sra_etap100.pdf) | Trzy możliwości, zachowanie parami i górna granica każdego dużego przyrostu |

**Granice weryfikacji.** To propozycja do niezależnego audytu analitycznego. Najpierw należy sprawdzić przeniesienie z danych pomocniczych do punktu zatrzymania, osłonę reszty w częściach B–D etapu 93, jej jednostajność w etapie 95 i przeniesienie znaków w etapie 97. Dopiero potem można oceniać dalsze wnioski. Brak efektywnego progu stosowalności dla konkretnego $r$. Nie ma tu formalizacji w Lean ani dowodu RH.

Każdy z dwunastu katalogów zawiera PDF, TeX, Markdown, instrukcję odtworzenia obliczeń, skrypty, logi i sumy SHA-256. Łącznie 17 skryptów testuje tożsamości i wybrane przypadki modelowe. Nie weryfikują one ogólnych oszacowań reszty.

## Etapy 81–88. Czy istnieje wzór do dowolnego rzędu?

**Wynik warunkowy dla jądra Sry.** Przy przesłankach z §1 etapów 81 i 82 otrzymujemy jeden analityczny model, z którego można wyznaczyć każdą kolejną grupę współczynników. Warto zacząć od [pierwszych sześciu stron etapu 83](deficit-83/Sra_etap83.pdf). Dla $S(s)=\Phi(\sqrt s)$, minimalnej liczby całkowań $m(r)$, $R=\log r$ i $L=\log R$ przy każdym ustalonym $N\ge0$ proponowane twierdzenie ma postać

$$D_r=\frac{(2r-m(r))RL}{r}=\sum_{n=0}^N \left(\frac LR\right)^n f_n(1/L)+O_N((L/R)^{N+1}).$$

W §§1–3 etapu 83 do tego wniosku wystarczą etapy 81 i 82. Wszystkie $f_n$ są analityczne w zerze, jednoznaczne i mają wspólną wartość $f_n(0)=\pi\sqrt2-4$. Model jest zbieżny w dwóch zmiennych w otoczeniu zera. Związek z rzeczywistym minimum jest asymptotyczny. Argument wymaga niezależnego audytu analitycznego wraz z wejściami z etapów 65–80 w wersji 6274071. Nie zakłada RH, nie stanowi dowodu RH i nie został sformalizowany w Lean.

| Etap | Co sprawdzić | Materiały |
|---|---|---|
| 81 | Analityczność modelu Tody, oszacowanie od dołu i dokładna nierówność w miejscu kontaktu w §10 | [PDF](deficit-81/Sra_etap81.pdf) · [Testy](deficit-81/README.md) |
| 82 | Górna granica każdego ustalonego rzędu, koncentracja wagi i wspólne minimum w §§7–10 | [PDF](deficit-82/Sra_etap82.pdf) · [Testy](deficit-82/README.md) |
| 83 | Dwa równania dla wszystkich grup, jednoznaczność i tabela 28 współczynników | [PDF](deficit-83/Sra_etap83.pdf) · [Testy](deficit-83/README.md) |
| 84 | Odwrócenie zmiennych, dokładne $H_3$ i [algorytm dla dowolnej pary indeksów](deficit-84/all84.py) | [PDF](deficit-84/Sra_etap84.pdf) · [Instrukcja](deficit-84/README.md) |
| 85 | Silniejsza osłona przez zmianę środka rozwinięcia Taylora | [PDF](deficit-85/Sra_etap85.pdf) · [Testy](deficit-85/README.md) |
| 86 | Granice dokładności bez zaokrąglania, części ułamkowe i przyrosty | [PDF](deficit-86/Sra_etap86.pdf) · [Testy](deficit-86/README.md) |
| 87 | Waga z odwrotnej transformaty Laplace’a i osłona błędu modelu dla $D_r$ przez $O(\exp(-cR^{2/3}))$ z pewnym $c>0$ | [PDF](deficit-87/Sra_etap87.pdf) · [Testy](deficit-87/README.md) |
| 88 | Siatka kątów i proponowane wzmocnienie do $O(\exp(-c_*R^{3/4}))$ w §12 | [PDF](deficit-88/Sra_etap88.pdf) · [Testy](deficit-88/README.md) |

**Czy można z tego odczytać dokładną liczbę całkowań?** Nadal nie. Osłona po pomnożeniu przez $r/(RL)$ rośnie. Niezależnie od przesłanek o znakach etap 86 dowodzi, że dla modelu tej klasy błąd przed zaokrągleniem nie może dążyć do zera. Na krótkich odcinkach opisanych w §1 jego maksymalna wartość musi sięgać co najmniej $1/2-o(1)$. Pozostaje otwarte, czy właściwa reguła zaokrąglania lub dalsza poprawka wystarczy do odzyskania minimum.

## Etapy 75–80. Próg znaków i trzy grupy poprawek

**Projekt dowodu warunkowego.** Dla jądra Sry przechodzimy od kandydata z etapu 74 do dwustronnych oszacowań na rzeczywiste minimum $m(r)$. Przy przesłankach §1 etapu 75, w oznaczeniach $R=\log r$, $L=\log R$, $y_0=\pi/\sqrt8$, $d=y_0-1$ i $D_r=(2r-m(r))RL/r$, uzyskujemy

$$D_r=4Lz(L-\log y_0)+\frac{4dL+\mathcal C(L)}R+\frac{4dL^2+C_{77}L+\mathcal D(L)}{R^2}+O(R^{-5/2}).$$

[Etap 79, §§1 i 15](deficit-79/Sra_etap79.pdf) podaje wzory na pełne funkcje. [Etap 80](deficit-80/Sra_etap80.pdf) wzmacnia oszacowanie błędu. Poniższa tabela prowadzi przez argument od przeszkody opisanej w etapie 74. Historyczne podsumowania dalej na stronie zachowują stan wiedzy z danego etapu.

| Etap | Wynik | Materiały |
|---|---|---|
| 75 | Dolna i górna granica prowadzą do tej samej stałej 1,36565198348689… | [PDF](deficit-75/Sra_etap75.pdf) · [Kod i założenia](deficit-75/README.md) |
| 76 | Pełna funkcja $\mathcal C(L)$ z dalszą poprawką 0,04832270799733… / L | [PDF](deficit-76/Sra_etap76.pdf) · [Kod](deficit-76/README.md) |
| 77 | Dwa wyrazy rosnące po pomnożeniu reszty przez $R^2$, w tym $C_{77}=2{,}02047281434742\ldots$ | [PDF](deficit-77/Sra_etap77.pdf) · [Kod](deficit-77/README.md) |
| 78 | Stały wyraz 1,63998959864539… i zamknięty wzór na trzecią poprawkę normy | [PDF](deficit-78/Sra_etap78.pdf) · [Kod](deficit-78/README.md) |
| 79 | Pełna funkcja $\mathcal D(L)$ z dalszą poprawką −1,11661102615901… / L | [PDF](deficit-79/Sra_etap79.pdf) · [Kod](deficit-79/README.md) |
| 80 | Dwa sprzężone czynniki i błąd $O(R^{-5/2})$ w $D_r$ | [PDF](deficit-80/Sra_etap80.pdf) · [Kod](deficit-80/README.md) |

Wynik pozostawia dla liczby całkowań błąd skali $r/(R^{7/2}L)$. Ta skala nadal rośnie. Nie wyznaczyliśmy dokładnego minimum dla poszczególnych dużych rzędów ani jawnego progu stosowalności. Prace nie zakładają RH i nie dowodzą jej. Wymagają niezależnego audytu analitycznego wraz z zależnościami. Kontrole rachunkowe w Pythonie obejmują wybrane kroki. Brakuje formalizacji w Lean.

## Etap 74. Drugi wyraz z równania Tody i próg znaków

[Suplement, 12 stron PDF](deficit-74/Sra_etap74.pdf) · [Tekst na GitHubie](deficit-74/Sra_etap74.md) · [Kod i wyniki](deficit-74/README.md)

**Wynik częściowy.** Przy przesłankach etapu 73 wyznaczamy poprawkę do logarytmu normy oraz do śladu macierzy mnożenia. Dają one $N=(1-3\log 2)/2$ i $g=1/2+\log 2$. Z tych wielkości definiujemy w §6 próg porównawczy.

W normalizacji $D_r$ współczynnik przy $1/\log r$ dla tego progu wynosi **1,36565198348689…**. Dla rzeczywistego minimum pozostaje hipotezą. Paragrafy 9–10 wskazują konkretną stratę przy szacowaniu przez maksimum modułu, także po doborze osobnego okręgu dla każdego stopnia. W §11 podajemy dwa testy znaków potrzebne do potwierdzenia kandydata.

## Etap 73. Pierwsza poprawka poza szeregiem etapu 72

[Suplement, 26 stron PDF](deficit-73/Sra_etap73.pdf) · [Tekst na GitHubie](deficit-73/Sra_etap73.md) · [Kod i wyniki](deficit-73/README.md)

**Projekt dowodu warunkowego.** Niech $R=\log r$, $L_r=\log R$, $X_r=L_r-\log(\pi/(2\sqrt{2}))$. Przy założeniach z §1 suplementu i dla pełnej funkcji $z$ z etapu 72 otrzymujemy

$$
2r-m_{\rm Sra}(r)=\frac{4r}{R}z(X_r)+(\sqrt{2}\,\pi-4)\frac{r}{R^2}
+O\left(\frac{r}{R^2 L_r}\right).
$$

Dla dostatecznie dużych rzędów pełny model etapu 72 zaniża oszczędność o około $0{,}442883\,r/R^2$. W skali $D_r=(2r-m_{\rm Sra}(r))R L_r/r$ nowy wyraz jest proporcjonalny do $L_r/R$. Współczynnik przy samym $1/R$ pozostaje otwarty.

W §§11–19 zmieniamy jednocześnie stopień i poziom całkowania oraz wykorzystujemy zamknięty okrąg w zmiennej Laplace’a. W §§23–24 wyprowadzamy regułę obcinania szeregu. Wynik wymaga niezależnego audytu analitycznego. Brakuje jawnego progu dla $r$ i formalizacji w Lean. Nie zakładamy RH.

## Etap 72. Rozwinięcie deficytu Sry do dowolnego rzędu w potęgach 1/log log r

[Suplement, 25 stron PDF](deficit-72/Sra_etap72.pdf) · [Tekst na GitHubie](deficit-72/Sra_etap72.md) · [Współczynniki](deficit-72/coefficients72.csv) · [Kod i wyniki](deficit-72/README.md)

**Projekt dowodu warunkowego.** Niech $L_r=\log\log r$, $y_0=\pi/(2\sqrt{2})$, $X_r=L_r-\log y_0$. Przy wynikach wcześniejszych prac wymienionych w §1 suplementu otrzymujemy

$$
\frac{(2r-m_{\rm Sra}(r))\log r}{4r}
=z(X_r)+O\left(\frac{1}{(\log r)^{1/40}L_r}\right),
$$

gdzie $z(X)$ jest jedynym dodatnim rozwiązaniem $Xz=\sqrt{y_0^2+z^2}-1-z\operatorname{arsinh}(z/y_0)$ dla $X>0$.

Samo przesunięcie w mianowniku odtwarza dwa pierwsze wyrazy. Trzeci współczynnik w skali etapu 71 wynosi $C_2=-0{,}017190469218145\ldots$. Tę samą poprawkę dają ruch punktu krytycznego konturu i uśrednianie po kwadracie częstotliwości. W §§22–23 wyprowadzamy ogólny wzór na współczynniki oraz promień zbieżności funkcji modelowej.

Wynik dla rzeczywistego minimum zachowuje osobną resztę. Próg liczbowy pozostaje otwarty. Projekt nie zakłada RH i wymaga niezależnej recenzji, w tym audytu przesłanek analitycznych i obliczeniowych. Brak formalizacji w Lean.

## Etap 71. Drugi wyraz deficytu Sry

[Suplement, 22 strony PDF](deficit-71/Sra_etap71.pdf) · [Tekst na GitHubie](deficit-71/Sra_etap71.md) · [Kod i wyniki](deficit-71/README.md)

**Projekt dowodu warunkowego.** Przy wynikach wcześniejszych prac wymienionych w §1 suplementu otrzymujemy dla $L_r=\log\log r$

$$
\frac{(2r-m_{\rm Sra}(r))\log r\,L_r}{r}
=C_0+\frac{C_1}{L_r}+o(1/L_r),
\quad C_0=\sqrt{2}\,\pi-4,\quad C_1=C_0\log\frac{\pi}{2\sqrt{2}}.
$$

Poprawka ma dodatni współczynnik $C_1=0{,}046506745388\ldots$. To precyzuje wielkość i znak błędu pozostawione otwarte w etapie 70. Dolna granica wykorzystuje zmianę miejsca przejścia między odcinkami konturu. Dla górnej obniżamy poziom początkowy wielomianów i uśredniamy transformatę reszty po częstotliwościach.

Wniosek dotyczy dostatecznie dużych rzędów. Próg liczbowy pozostaje otwarty. Projekt wymaga niezależnej recenzji, w tym weryfikacji wcześniejszych założeń analitycznych i obliczeniowych. Nie zakłada RH i nie został sformalizowany w Lean.

## Etap 70. Audyt i tempo zbieżności

[Suplement, 22 strony PDF](audit-70/Sra_etap70.pdf) · [Tekst na GitHubie](audit-70/Sra_etap70.md) · [Kod i certyfikaty](audit-70/README.md)

**Projekt dowodu warunkowego.** Przy wynikach wcześniejszych prac wskazanych w §1 otrzymujemy dla jądra Sry

$$
\frac{(2r-m_{\rm Sra}(r))\log r\,\log\log r}{r}=
\sqrt2\,\pi-4+
O\left(\frac{\log\log\log r}{\log\log r}\right).
$$

W §§2–13 sprawdzamy obie przesłanki etapu 69 i wyprowadzamy mocniejsze oszacowania. W §§14–19 wykorzystujemy pojedynczy składnik theta na zwężającym się paśmie częstotliwości. Nowy certyfikat dla trzech nierówności kątowych z części III etapu 65 wykorzystuje 91 współczynników wymiernych.

Wynik określa górną granicę błędu. Jego dokładny rząd i próg liczbowy pozostają otwarte. To audyt wewnętrzny. Argumenty analityczne i zgodność certyfikatów z ich przesłankami wymagają niezależnej recenzji.

## Etap 69. Stała graniczna deficytu Sry

[Suplement, 21 stron PDF](deficit-69/Sra_etap69.pdf) · [Tekst na GitHubie](deficit-69/Sra_etap69.md) · [Kod i wyniki](deficit-69/README.md)

**Projekt dowodu warunkowego.** Przy oszacowaniach H+ z §3, opartych na części III etapu 65, oraz pełnej dolnej granicy z etapu 66 uzyskujemy

$$
\lim_{r\to\infty}
\frac{(2r-m_{\rm Sra}(r))\log r\,\log\log r}{r}=\sqrt2\,\pi-4=0{,}442882938158\ldots
$$

Wzór (19) na rozkład energii szeregu theta pozwala ograniczyć zakres jednoczesnych znaków. W §18 wykorzystujemy oszacowanie dla mniejszego rzędu, aby obie granice miały tę samą stałą. Nie zakładamy RH. Oszacowania analityczne wymagają niezależnej recenzji. Próg dla konkretnych rzędów pozostaje nieznany.

**Uzupełnienie do §6 etapu 68.** Do znaku na brzegu potrzeba jednego dodatkowego poziomu indukcji. Poprawkę podano w §§6–7 etapu 69. Dalsze wpisy opisują stan z chwili sporządzenia poszczególnych suplementów.

## Etap 68. Rząd deficytu Sry

[Suplement, 20 stron PDF](deficit-68/Sra_etap68.pdf) · [Tekst na GitHubie](deficit-68/Sra_etap68.md) · [Kod i wyniki](deficit-68/README.md)

**Projekt dowodu warunkowego.** Nowa górna granica deficytu opiera się na założeniu H w §3, wyprowadzanym z części III etapu 65. W połączeniu z wcześniejszą dolną granicą z etapu 65 i jej wzmocnieniem z etapu 66 daje dla dostatecznie dużych rzędów

$$
0{,}44\le\frac{(2r-m_{\rm Sra}(r))\log r\,\log\log r}{r}\le C .
$$

Przy tych wynikach czynnik $\log\log r$ jest konieczny. Argument wykorzystuje przybliżenia wymierne i transformację theta. Nie wymaga wyniku o dużych minorach z etapu 35. Dokładna stała, istnienie granicy i próg liczbowy pozostają otwarte. Część analityczna wymaga niezależnej recenzji.

## Etap 67. Górna granica deficytu i przybliżanie jądra

[Suplement, 20 stron PDF](deficit-67/Sra_etap67.pdf) · [Tekst na GitHubie](deficit-67/Sra_etap67.md) · [Kod i wyniki](deficit-67/README.md)

Przy założeniach analitycznych z etapów 35 i 65 porównanie kolejnych przybliżeń wymiernych daje proponowaną granicę $m_{\rm Sra}(r)\ge 2r-Cr/\log r$. Dla liczby zaoszczędzonych całkowań, łącznie z etapem 66, otrzymujemy dla dostatecznie dużych rzędów

$$
0{,}44\,\frac{r}{\log r\,\log\log r}\le 2r-m_{\rm Sra}(r)\le C\frac{r}{\log r}.
$$

Na etapie 67 konieczność czynnika $\log\log r$ w lewej granicy pozostawała otwarta. Paragrafy 15–17 dają osobne oszacowanie błędu przy odtwarzaniu jądra z całek. Testy obejmują dokładną algebrę i obliczenia przedziałowe dla pełnego jądra. Projekt wymaga niezależnej recenzji.

## Etap 66. Audyt i wzmocnienie oszacowania deficytu

[Suplement, 11 stron PDF](audit-66/Sra_etap66.pdf) · [Tekst na GitHubie](audit-66/Sra_etap66.md) · [Kod i wyniki](audit-66/README.md)

Przy poprawności lematów etapu 65 zmiana konturu pozwala zwiększyć współczynnik z $1/16$ do $0{,}44$ dla dostatecznie dużych rzędów. Paragrafy 8–9 suplementu podają odrębne ograniczenie dla metody przy ustalonych warunkach na dysk i propagację błędu. Dokładna asymptotyka deficytu i próg liczbowy pozostają otwarte. Jest to audyt wewnętrzny i projekt do recenzji.

## Oszacowanie poniżej 2r dla dużych rzędów

[Pełny projekt dowodu po polsku, PDF, 50 stron](upper-bound/Sra_dowod.pdf) · [Czytaj na GitHubie](upper-bound/Sra_dowod.md) · [Kod i instrukcja](upper-bound/README.md) · [Cały pakiet ZIP](upper-bound/Sra_dowod.zip)

Dla samego jądra Sry argument oparty na równaniu Tody i metodzie siodła prowadzi do proponowanej nierówności

$$
m_{\rm Sra}(r)\le 2r-\left\lfloor\frac{r}{16\log r\,\log\log r}\right\rfloor
$$

dla wszystkich dostatecznie dużych całkowitych $r$. Łączy ona oszacowania na całej półosi, łącznie z $t=0$. Tekst obejmuje potrzebne lematy z etapów 50–52, 61 i 64–65. Nie korzysta z poniższych argumentów dla dolnej granicy ani dla deformacji potęgowych. Próg początkowy jest nieznany. Programy przedziałowe i kontrole algebraiczne przeszły pomyślnie. Część analityczna wymaga recenzji. Brak formalizacji w Lean.

## Wcześniejszy projekt dowodu granicy

**Projekt dowodu do niezależnego audytu.** Dla jądra Sry połączenie dolnej granicy z etapu 35 z górną granicą z etapu 42 daje proponowany wynik

$$
\lim_{r\to\infty}\frac{m_{\rm Sra}(r)}r=2.
$$

Oba argumenty są niezależne od hipotezy Riemanna i czekają na weryfikację. Nie zostały sformalizowane w Lean. Wniosek asymptotyczny pozostawia otwartą kwestię, czy $m_{\rm Sra}(r)\le 2r$ dla każdego r.

## Górna granica 2 dla deformacji potęgowych

[Dowód po polsku (PDF, 9 stron)](Sra_gorna_granica_etap42.pdf) · [Źródło (Markdown)](Sra_gorna_granica_etap42.md) · [Źródło, kod i wyniki (ZIP)](Sra_gorna_granica_etap42.zip)

Etap 42 dotyczy $\limsup_{r\to\infty}m_\alpha(r)/r\le 2$ dla każdego ustalonego $0<\alpha<1$. W obszarze przejściowym argument wykorzystuje iloraz dwustronnych transformat Laplace’a, faktoryzację Laxa dla wag i oszacowanie najmniejszej wartości osobliwej. Nota uwzględnia poprawioną wagę $b^{-1/2}$ w zapisie przesuniętych składników theta.

### Kontrole etapu 42

Z tego katalogu lub po rozpakowaniu archiwum uruchom skrypt w Pythonie 3 z pakietem SymPy.

~~~sh
python3 sra_round42/check42.py
~~~

[Skrypt](sra_round42/check42.py) sprawdza na skończonych przykładach normalizację, rachunek z biegunem, wzory Tody i wagę przesunięcia. [Zapis wyników](sra_round42/check42.log) pozwala porównać przebieg testu. Oszacowania asymptotyczne wymagają osobnego sprawdzenia.

## Dolna granica dla jądra Sry

[Dowód po polsku (PDF, 14 stron)](Sra_theta_modul.pdf) · [Źródło (Markdown)](Sra_theta_modul.md) · [Noty, kod i wyniki (ZIP)](Sra_theta_modul.zip)

Dla $S(t)=\Phi(\sqrt{t})$ proponowany dowód wykorzystuje rozdzielenie częstotliwości $m^2$ w szeregu theta oraz krzywiznę brzegu obszaru analityczności. Pozwala wybrać duży minor główny macierzy pochodnych w zerze. Indeksy mogą mieć luki. Po rozszerzeniu eliminacji na takie minory otrzymujemy

$$
m_{\rm Sra}(r)\ge 2r-O\left(\frac{r}{\log\log r}\right),
\qquad \liminf_{r\to\infty}\frac{m_{\rm Sra}(r)}r\ge 2.
$$

Dla innych potęg niż $\alpha=1/2$ ten argument nie daje analogicznej dolnej granicy.

### Kontrole etapu 35

Skrypty wymagają Pythona 3 oraz pakietów SymPy, NumPy i SciPy. Polecenia można uruchomić w tym katalogu lub po rozpakowaniu nowego archiwum.

```sh
python3 sra_round35/minors.py
python3 sra_round35/gauge.py
python3 sra_round35/spectrum.py
```

Pierwsze dwa skrypty sprawdzają dokładne tożsamości na małych przykładach. Ostatni wykonuje pomocniczą kwadraturę zmiennoprzecinkową i zapisuje [wyniki w CSV](sra_round35/spectrum.csv). Te testy nie rozstrzygają wniosku asymptotycznego.

## Liniowa granica górna dla deformacji potęgowych

[Dowód analityczny po polsku](Sra_rownanie_Laxa_i_faktoryzacja.md) · [Noty, kod i certyfikaty (ZIP)](Sra_granica_liniowa_i_R100.zip)

Dowód daje $m_\alpha(r)\le C_\alpha r$ dla każdej ustalonej deformacji potęgowej $0<\alpha<1$. Jądro Sry odpowiada $\alpha=1/2$. Etap 42 powyżej proponuje ostrzejsze oszacowanie asymptotyczne.

Archiwum zawiera wcześniejsze noty, na których opiera się dowód, oraz kontrole wybranych tożsamości algebraicznych. Certyfikaty dla rzędu 100 na poziomie 180 obejmują $[0,0{,}8945]\cup[1{,}500625,\infty)$. Świadek na poziomie 179 daje $m_{1/2}(100)\ge180$. Rozstrzygnięcie równości wymaga jeszcze pokrycia środkowej luki.

Po rozpakowaniu archiwum można uruchomić kontrole lokalnej algebry i scalenia przedziałów.

```sh
python sra_round15/check_local_path_algebra.py
python sra_round15/verify_coverage.py tail_1225.log
```
