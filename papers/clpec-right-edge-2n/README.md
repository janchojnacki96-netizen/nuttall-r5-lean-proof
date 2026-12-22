# Dodatniość D(n, r) powyżej 2n i prawy brzeg CLPEC

**22 XII 2026 · PR #248 · projekt dowodu do niezależnego audytu**

## Rozszerzenie metodą Schura

[Nowa nota](Schur_powyzej_2n.md) · [PDF z wykresem i tabelą](Schur_powyzej_2n.pdf) · [Wykres w SVG](Schur_mapa.svg) · [Skrypt kontrolny](Schur_kontrola.py)

Projekt dowodu bez zakładania RH obejmuje $D(n,r)>0$ dla całkowitych $n\ge1$ i $1\le r\le 4{,}30n$. Dla każdego ustalonego $0<\varepsilon<1$ proponowany argument asymptotyczny obejmuje również $r\le (1-\varepsilon)n\log n$ od pewnego $n$ zależnego od $\varepsilon$. Wzory (B) i (C) oraz tabela w nocie podają szczegóły. Oba wyniki wymagają niezależnej weryfikacji.

![Porównanie wcześniejszego obszaru z proponowanym rozszerzeniem do r = 4,30n](Schur_mapa.png)

Jasny niebieski pokazuje proponowane rozszerzenie. Ciemny niebieski obejmuje klin z poprzedniej noty oraz wcześniejszy pas sektorowy. Kolor rozróżnia zakresy. Obie noty o metodzie Schura czekają na audyt.

- Dla prostej $4{,}30n$ wystarczą §§1–3, §5 z $A=12$ i §6 nowej noty. Przejście do rosnącego $r/n$ wymaga dodatkowo §4 i wariantu $A=200$ w §5.
- Przykład w §7 dotyczy sztucznych danych o zerach. Nie wyznacza granicy dodatniości dla funkcji Riemanna. Nadal pozostają nieobjęte punkty przy ustalonym $n$.
- W §8 zebrano zakres testów i miejsca do audytu. Oznaczenie K odsyła do [wcześniejszej noty](Klin_Schura.md).

## Poprzedni zakres do r = 2n

[Pełny argument dla wyznacznika D(n, r)](Klin_Schura.md) obejmuje wszystkie całkowite $n\ge1$ i $1\le r\le 2n$, łącznie z granicą. Rachunek pozostawia dwa dodatkowe rzędy, do $2n+2$. Dla $n=0$ macierz jest trójkątna. W dowodzie nie zakładamy RH.

![Mapa obszaru D(n, r) > 0 do r = 2n z wyróżnieniem nowego zakresu](mapa_2n.svg)

Mapa dotyczy wyłącznie klina. Ciemny niebieski pokazuje [dolny trójkąt z N05](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/66525a6bb7012ca5a43a94122e648d4c9df37919/papers/alpha-publication-plan/audit/E_NUTTALL.md) i [jawny zakres sektorowy](../linear-bounds/PL/main.tex). Jasny niebieski oznacza część pokrytą w nowym projekcie poza tymi dwoma jawnymi zakresami. Na rysunku pominięto dodatkowy pas asymptotyczny bez jawnego początku i dwa rzędy zapasu. Szare pole nie ocenia wyników poza klinem.

## Przejście od CLPEC do funkcji Schura dla r ≤ 2n

W pierwotnej indukcji dla $r=2n$ potrzeba już $D(n-1,2n-1)$, a ponadto całej rodziny pomocniczych minorów. Nowy argument liczy znak wyznacznika bez tej indukcji. Wyraża go przez prostokątną funkcję Schura na zmiennych z iloczynu Hadamarda dla $\xi$. Dla możliwych zer poza prostą kontroluje ryzyko zmiany znaku i wielkość wkładu dodatniego na tej samej skali. Dla dowolnie dużych przesunięć przywraca niskie zera przy użyciu reguły Pieriego.

| Pytanie | Stan po dodaniu argumentu Schura |
| --- | --- |
| Czy otrzymujemy znak $D(n,r)$ w całym klinie? | Tak w projekcie dowodu, §§1–6. Pozostaje niezależna weryfikacja. |
| Co z $D(\lceil r/2\rceil-1,r)$ i mianownikiem na granicy? | Oba przypadki obejmuje zapas dwóch rzędów. |
| Czy dowodzi to (10) dla wszystkich głębokości? | Dla $d=0$ otrzymujemy znak. Dla $d>0$ G01–G03 nadal dotyczą silniejszego celu CLPEC. |
| Czy potrzebujemy progu DI* z G04? | Nowa droga do $D$ korzysta z osobnego podziału na jawne zakresy. |
| Czy to daje RH lub monotoniczność całego drzewa? | G05 i G06 pozostają poza wnioskiem. |

## Jak sprawdzić obie noty

Dla rozszerzenia pierwszeństwo mają (12)–(14), (22)–(25) i §6, a dla rosnącego współczynnika również (15)–(21). W poprzednim argumencie należy sprawdzić (7), (15)–(17) i (21)–(23) w [nocie o funkcji Schura](Klin_Schura.md). Każda nota ma własną numerację wzorów.

~~~sh
python3 papers/clpec-right-edge-2n/Schur_kontrola.py
python3 papers/clpec-right-edge-2n/check_schur.py
python3 papers/clpec-right-edge-2n/check_constants.py
python3 papers/clpec-right-edge-2n/check_edge_identities.py
~~~

Skrypty korzystają ze standardowej biblioteki Pythona. Skrypt dla rozszerzenia sprawdza m.in. 14 wierszy tabeli, 87 350 poziomych pasków i 48 porównań wzoru (26) z wyznacznikiem. W pozostałych skryptach wykonano 11 750 sprawdzeń na skończonych przykładach, 46 kontroli liczbowych stałych i 3056 wcześniejszych testów tożsamości Karlina. Żaden z tych przebiegów sam nie uzasadnia wniosku dla nieskończenie wielu par.

---

## Pierwotna nota o prawym brzegu CLPEC

W §§1–8 poniżej zachowujemy oddzielny, warunkowy argument dotyczący całej rodziny $X$. Rejestr luk w §7 odnosi się do tej metody. Dodatniość wszystkich sześciu minorów wpisu jest silniejsza od dodatniości $D$.

## 1. Definicje i konwencja drzewa

Dla jądra Nuttalla
\[
\Phi(u)=e^u\sum_{j\ge1} X_j(2X_j-3)e^{-X_j},\qquad X_j=\pi j^2e^{4u}
\]
definiujemy
\[
 b_i=\int_0^\infty \Phi(u)\frac{u^i}{i!}\,du\quad (i\ge0),\qquad
 b_i=(-1)^{i+1}\Phi^{(-i-1)}(0)\quad (i<0).
\]
Niech \(\beta_j=b_{2j}\) dla \(j\ge0\), \(\beta_j=0\) dla \(j<0\), oraz
\[
 D(n,r)=\det[\beta_{n+j-i}]_{0\le i,j<r}.
\]
W oryginalnej konwencji Nuttalla kolumnie n odpowiada przesunięcie 2n.

Dla \(0\le d<R\) i \(2t\in\mathbb Z\) wprowadzamy
\[
 B_R(d,t)=\det[b_{2j+o_i}]_{0\le i,j<R},\qquad
 o_i=2t-\begin{cases}d+i,&i<d,\\2i,&i\ge d.\end{cases} \tag{1}
\]
W szczególności \(B_R(0,t)=D(t,R)\) dla całkowitego \(t\ge0\).
Wpis ST2 ma współrzędne \(0\le d\le r-2\), \(0\le s\le\lfloor d/2\rfloor\) oraz \(t=n+s\). Liczymy od końca drzewa: rosnące d, w każdej warstwie malejące s. Wpis jest dodatni wtedy i tylko wtedy, gdy wszystkie sześć jego minorów jest dodatnich. \(\ell_r(n)\) oznacza maksymalną długość takiego końcowego ciągu; może wynosić zero. Pełne drzewo zawiera \(\lfloor r^2/4\rfloor\) wpisów.

Ta kolejność jest jawnie przyjętą rekonstrukcją ST2 z pracy Nuttalla; nie twierdzimy, że odczytaliśmy oryginalny program rhcomb.

## 2. Tożsamość Karlina i geometria przesunięcia

Dla \(r\ge d+3\) sześć minorów wpisu spełnia dokładnie
\[
 \begin{split}
 B_r(d,t)B_{r-1}(d+1,t)
 &=B_r(d+2,t+1)B_{r-1}(\max(d-1,0),t-1)\\
 &\quad+B_r(d+1,t)B_{r-1}(d,t).
 \end{split} \tag{2}
\]
Dla najwyższej warstwy \(r=d+2\) trzeba zastąpić drugi czynnik po lewej przez \(B_{r-1}(d,t-1/2)\), a pierwszy czynnik po prawej przez \(B_r(d+1,t+1/2)\). Nie wolno używać w tym przypadku zwykłej postaci (2).

Dowód (2): w macierzy ST2 \([b_{2n+2j-i}]\) wybieramy wiersze
\[
 d-2s,\ldots,2d-1-2s,\quad 2d-2s,2d+2-2s,\ldots,2r-2-2s
\]
na pierwszych r kolumnach. Niech I będzie wspólnym zbiorem po usunięciu skrajnych wierszy x,z, a y pierwszym pominiętym wierszem pomiędzy nimi. Relacja Plückera
\[
 [Ixz]_r[Iy]_{r-1}=[Ixy]_r[Iz]_{r-1}+[Iyz]_r[Ix]_{r-1}
\]
daje (2) po uporządkowaniu wierszy. Można ją otrzymać eliminując wspólne wiersze I i stosując dwuwymiarową tożsamość wyznaczników; przez wielomianowość obejmuje także bloki osobliwe. W najwyższej warstwie jest tylko jeden pominięty wiersz, co daje wskazane przesunięcia o pół jednostki.

Wpisy wspólne są dokładnie identyczne:
\[
 J_r(n+1;d,s)=J_r(n;d,s+1)
 \quad\text{dla }0\le s<\lfloor d/2\rfloor. \tag{3}
\]
Nowy wpis jest tylko jeden na warstwę: \(s=\lfloor d/2\rfloor\). Liczba wpisów przed warstwą d wynosi
\[
 K_d=\sum_{i=0}^{d-1}(1+\lfloor i/2\rfloor)=\lfloor(d+1)^2/4\rfloor.
\]
W przyjętym porządku jest to indeks nowego wpisu liczony od zera. Wspólny wpis w nowym drzewie odpowiada pozycji o jeden wcześniejszej w starym. Stąd ścisła równoważność
\[
 \ell_r(n+1)\ge\ell_r(n)
 \quad\Longleftrightarrow\quad
 \forall d:\ K_d<\ell_r(n),\
 J_r(n+1;d,\lfloor d/2\rfloor)\text{ jest dodatni}. \tag{4}
\]
Gdy stary łańcuch ma długość zero warunek jest pusty. Nie wynika stąd dodatniość nowych wpisów. Obserwacje numeryczne o monotoniczności nie są przesłanką żadnego dowodu w tej nocie.

## 3. Dwa równania prawego brzegu

Oznaczmy
\[
 X_R^n(d)=B_R(d,n+\lfloor d/2\rfloor).
\]
Dopuszczamy \(0\le d<R\), także \(d=R-1\), który jest pomocniczym minorem, a nie osobnym wpisem ST2.
Dla \(r\ge d+3\), \(d=2k\), \(k\ge1\) z (2) mamy
\[
 X_r^n(2k)X_{r-1}^n(2k+1)
 =X_r^n(2k+2)X_{r-1}^n(2k-1)
   +X_r^n(2k+1)X_{r-1}^n(2k).
 \tag{5}
\]
Przy \(k=0\) czynnik \(X_{r-1}^n(-1)\) w tym schemacie zastępujemy przez \(X_{r-1}^{n-1}(0)=D(n-1,r-1)\).
Dla \(d=2k+1\):
\[
 X_r^n(2k+1)X_{r-1}^{n-1}(2k+2)
 =X_r^n(2k+3)X_{r-1}^{n-1}(2k)
   +X_r^{n-1}(2k+2)X_{r-1}^n(2k+1).
 \tag{6}
\]
Dowód: podstawiamy \(t=n+k\) do (2), w przypadku (5) używamy \(\lfloor(2k-1)/2\rfloor=k-1\), w (6) \(\lfloor(2k+2)/2\rfloor=k+1\). Różnice indeksów określają dokładnie kolumnę n lub n−1. Równania nie wymagają żadnego założenia o znakach.

## 4. Deficyt I jako dodatnia kotwica

Używamy **warunkowo** wcześniejszego wyniku projektu o ścisłych wrońskianach:
\[
 \begin{gathered}
 f_\delta(x)=x+\frac{x}{\log x-\log\log x-\log\pi+\delta},
 \qquad b_\delta(x)=\lfloor f_\delta(x)\rfloor,\\
 W_{p,2q}(u)>0\quad
 (q\ge q_0(\delta),\ 1\le p\le b_\delta(q),\ u\ge0).
 \end{gathered} \tag{DI}
\]
Przez W rozumiemy podpisane wrońskiany \(I^{2q}\Phi\) z wcześniejszej teorii. Istotna jest ścisłość i jednoczesność wszystkich znaków, nie tylko słabe oszacowanie m(r).

Potrzebna konsekwencja (DI*) jest mocniejsza od dodatniości samego D: dla dostatecznie dużego t i \(R\le b_\delta(t)\) wszystkie minory ST2 na R i R−1 pierwszych kolumnach i dowolnych odpowiednich wierszach są dodatnie. W szczególności \(B_R(d,t)>0\) dla \(0\le d<R\). Uzasadnienie: test kolejnych minorów stosujemy dwukrotnie, najpierw do wierszy, potem po transpozycji wypełniając luki między parzystymi kolumnami. Dla a=R lub R−1, N=t+a−R, wymagana liczba całkowań jest co najmniej \(2N+1-a+p\) dla \(1\le p\le a\). Bierzemy \(q=N-\lfloor(a-p)/2\rfloor\); wtedy \(2q\le 2N+1-a+p\). Zmniejszając parametr DI do \(\delta/2\), dla dużych t mamy \(a\le b_{\delta/2}(N)\) i \(p\le b_{\delta/2}(q)\) przez \(1<f'_{\delta/2}<2\). Znaki przechodzą na wyższe poziomy całkowania poprzez układ Czebyszewa i całkowanie ogonowe. Tak uzyskuje się DI* z wcześniejszej noty CLPEC. W niniejszym PR nie przeprowadzamy ponownego audytu ani kompilacji Lean wejścia DI.

Niech \(q_\delta(r)\) będzie najmniejszym całkowitym q powyżej wspólnego progu DI*, takim że \(r\le b_\delta(q)\); dla dużych q funkcja b jest niemalejąca. Dla
\[
 a=\max(0,q_\delta(r)-n)
\]
każdy główny minor \(X_r^n(d)\) z \(d\ge2a\), \(d<r\), jest dodatni przez DI*, ponieważ jego efektywna kolumna wynosi \(n+\lfloor d/2\rfloor\). Również całe wpisy ST2 o tych parametrach są dodatnie, jeśli istnieją.

Gdy \(2a+1<r\), istnieją dwie kolejne kotwice \(X_r^n(2a)>0\) i \(X_r^n(2a+1)>0\). Dla ustalonego δ:
\[
 q_\delta(r)=r-\frac r{\log r}
       +O_\delta\!\left(\frac{r\log\log r}{\log^2r}\right).
\]
Warunek istnienia obu kotwic zachodzi dla dostatecznie dużych n w zakresie \(r\le 2n+(4-\varepsilon)n/\log n\), \(\varepsilon>0\). Jest to tylko zakres dostępności kotwic, **nie nowy obszar udowodnionej dodatniości**. Dla \(r\le2n\) i dużego r warunek zachodzi jednolicie dla n≥ceil(r/2).

## 5. Dokładne sumy teleskopowe

Dla ustalonych r,n i \(a\ge1,\ 2a+1<r\) oznaczmy
\[
 \begin{array}{lll}
 A_k=X_r^n(2k),& C_k=X_r^n(2k+1),&P_k=X_r^{n-1}(2k),\\
 a_k=X_{r-1}^n(2k),&c_k=X_{r-1}^n(2k+1),&p_k=X_{r-1}^{n-1}(2k).
 \end{array}
\]
Konwencja \(c_{-1}=p_0\). Małe a z indeksem to minor, bez indeksu a to odległość od kotwicy.

Dla niezerowych mianowników równania (5)–(6) dają
\[
 \frac{C_k}{p_k}-\frac{C_{k+1}}{p_{k+1}}
 =\frac{P_{k+1}c_k}{p_kp_{k+1}},\qquad
 \frac{A_k}{c_{k-1}}-\frac{A_{k+1}}{c_k}
 =\frac{C_k a_k}{c_{k-1}c_k}.
\]
Po zsumowaniu dla \(0\le k<a\):
\[
 \boxed{\frac{C_k}{p_k}=\frac{C_a}{p_a}
       +\sum_{j=k}^{a-1}\frac{P_{j+1}c_j}{p_jp_{j+1}}} \tag{7}
\]
\[
 \boxed{\frac{A_k}{c_{k-1}}=\frac{A_a}{c_{a-1}}
       +\sum_{j=k}^{a-1}\frac{C_j a_j}{c_{j-1}c_j}}. \tag{8}
\]
Te wzory są dokładne. Nie wolno dzielić przez nieudowodnione niezerowe minory.

**Lemat (wystarczający zapas względny).** Jeżeli kotwice \(A_a,C_a\) oraz wszystkie użyte \(a_j,c_j,p_j,c_{-1}\) są dodatnie, a ponadto
\[
 \boxed{\sum_{j=0}^{a-1}
   \frac{c_j\max(0,-P_{j+1})}{p_jp_{j+1}}
          <\frac{C_a}{p_a}}, \tag{9}
\]
to wszystkie \(C_k,A_k\) dla \(0\le k\le a\) są dodatnie. Dowód: każda podsuma w (7) ma ujemny wkład nie większy od lewej strony (9). Stąd \(C_k>0\); (8) jest już sumą dodatnią. W szczególności \(A_0=D(n,r)>0\).

Wystarcza nawet, by każda z sum końcowych w (7) przekraczała \(-C_a/p_a\); (9) pomija możliwą dodatnią kompensację. Jeżeli wszystkie \(P_{j+1}>0\), warunek (9) jest automatyczny. Przy pełnej osłonie mianowników i poprzedniego brzegu jest to ścisły mechanizm propagacji. Dla (9) z dopuszczonymi ujemnymi P nie otrzymujemy automatycznie sześciu dodatnich czynników wpisu, a więc nie deklarujemy pełnej dodatniości CLPEC.

Długość \(\ell_r(n-1)\ge a(a+1)+1\) wystarcza do dodatniości \(P_{k}\) dla \(0\le k\le a\) i odpowiadających im \(p_k\) (pierwszy wpis warstwy \(2k\) zawiera oba minory). Jeżeli odpowiedni wpis byłby wyjątkową najwyższą warstwą, należy odczytać go według (2); w używanym tu zakresie \(2a+1<r\) najwyższy przypadek nie wpływa na obecność tych dwóch czynników. Nie mamy ogólnej dolnej granicy długości o tej wartości dla wszystkich n,r.

## 6. Poprawiona, warunkowa indukcja w klinie r ≤ 2n

Definiujemy
\[
 N(r)=\lceil r/2\rceil,\qquad
 \mathcal P(r,n):\quad X_r^n(d)>0\ (0\le d<r).
\]
To dodatniość głównych minorów prawego brzegu, łącznie z pomocniczym minorem \(d=r-1\), nie całego drzewa.
Na lewym brzegu klina wprowadzamy osobną osłonę
\[
 \mathcal E(r):\quad
 X_r^{N(r)-1}(2k)>0\quad(0\le 2k<r). \tag{10}
\]
Osłona wymaga jedynie parzystych głównych minorów. Jest to **otwarta przesłanka**, nie wynik DI. W części dużych głębokości jest ona już objęta DI* po przesunięciu efektywnej kolumny.

**Twierdzenie warunkowe.** Wybieramy rząd bazowy \(r_*\) dostatecznie duży, aby dla wszystkich \(r>r_*\), \(n\ge N(r)\), gdy a>0, zachodziło \(2a+1<r\), a DI* dawał obie kotwice. Jeżeli:

* \(\mathcal P(r_*,n)\) zachodzi dla każdego \(n\ge N(r_*)\);
* \(\mathcal E(r)\) zachodzi dla każdego \(r\ge r_*\);

to \(\mathcal P(r,n)\) zachodzi dla każdego \(r\ge r_*, n\ge N(r)\), a zatem \(D(n,r)>0\) w tym klinie.

Dowód: zakładamy poprzedni rząd r−1. W aktualnym rzędzie idziemy od n=N(r) w prawo. Przy a=0 całość daje DI*. Przy a>0 znaki \(a_j,c_j\) pochodzą z \(\mathcal P(r-1,n)\), ponieważ \(N(r-1)\le N(r)\le n\). Dla \(p_j\) trzeba rozróżnić:
* jeżeli \(n-1\ge N(r-1)\), korzystamy z \(\mathcal P(r-1,n-1)\);
* w przeciwnym razie (tylko na skraju przy parzystym r) mamy \(n-1=N(r-1)-1\), korzystamy z \(\mathcal E(r-1)\).

Dla \(P_j\) w pierwszej kolumnie rzędu używamy \(\mathcal E(r)\), a w następnych \(\mathcal P(r,n-1)\) z wewnętrznej indukcji. Zatem wszystkie czynniki w (7)–(8) mają właściwe znaki. Pozostałe głębsze minory są dodatnie z DI*. Kończy to indukcję. Nie ma potrzeby przyjmować znaków rzędu r w aktualnej kolumnie przed ich wyprowadzeniem.

Dodatniość standardowych sześciu czynników na prawym brzegu wynika z tych samych założeń (5)–(6). Wyjątkowa najwyższa warstwa \(d=r-2\) ma \(t=n+\lfloor(r-2)/2\rfloor\ge r-1\); dla dużych r należy do DI*. Zatem (4) daje również monotoniczność \(\ell_r(n)\ge\ell_r(n-1)\) w objętym indukcją zakresie. Nie wynika dodatniość wszystkich wewnętrznych wpisów ST2.

**Istotna poprawka do wcześniejszego skrótu:** nie wystarczy kontrolować wyłącznie minorów P z aktualnego rzędu. Przy \(r=2n\) czynnik \(D(n-1,r-1)\) znajduje się poza klinem, bo \(r-1=2(n-1)+1\). Potrzebna jest dodatkowa osłona mianowników w poprzednim rzędzie, np. (10). Bez niej indukcja nie jest domknięta.

Dla każdego konkretnego r_* DI* pokrywa ogon n≥qδ(r_*); pozostaje skończona baza między N(r_*) i qδ(r_*). Nie znamy jawnego progu DI* ani certyfikatu tej bazy. Mniejsze rzędy trzeba objąć wcześniejszymi niezależnymi wynikami lub sprawdzić osobno. Warunek (9) może zastąpić część wymagań na P w danym kroku, ale sam nie zapewnia znaków przyszłych mianowników p. Żeby go użyć zamiast pełnej osłony E, trzeba podać osobny niezmiennik dla tych mianowników.

## 7. Rejestr luk w metodzie CLPEC

- [ ] **G01 — osłona E na linii r≈2n.** Wykazać (10) lub wystarczający słabszy warunek, bez zakładania RH. W szczególności nie wolno przyjąć \(D(N(r)-1,r)>0\), jeśli wynikałoby to dopiero z docelowego rozszerzenia.
- [ ] **G02 — względny budżet (9).** Kontrola ujemnej części na tej samej skali co \(C_a/p_a\). Sama dodatniość kotwicy lub absolutnie mały błąd nie wystarcza. Potrzebny mechanizm używający rzeczywistej funkcji theta, nie wyłącznie tożsamości determinantowych.
- [ ] **G03 — osłona mianowników.** Jeżeli zastępujemy E budżetem (9), wykazać dodatkowy niezmiennik zapewniający dodatniość \(p_j,c_j,a_j\) we wszystkich następnych krokach, w tym przy parzystych r. Nie przyjmować wniosku za przesłankę.
- [ ] **G04 — progi i skończona baza.** Zweryfikować wejście DI i transport znaków do DI*, ustalić wystarczający próg r_*, objąć wszystkie brakujące mniejsze rzędy. Bez jawnego progu wynik jest co najwyżej asymptotyczny i warunkowy.
- [ ] **G05 — przekroczenie klina.** Nawet pełny dowód r≤2n nie daje RH. Dla ustalonego n i r→∞ kotwice DI przestają być dostępne. Osobno zbadać jądro dualne i względne oszacowania spektralne, bez zakładania rzeczywistości wszystkich biegunów.
- [ ] **G06 — audyt i odtwarzalność danych theta.** Ewentualne numeryczne obserwacje o pierwszym załamaniu, monotoniczności i długościach CLPEC traktować jako hipotezy do sprawdzenia. W tym PR nie deklarujemy ich ponownej weryfikacji ani certyfikacji przedziałowej.

### Dalsze badania nad pełną rodziną minorów

1. Najpierw G01/G02 na rzeczywistym jądrze, w zakresie \(n=N(r)-1\), \(0\le 2k\le2(q_\delta(r)-N(r))+O(1)\). Sprawdzić możliwość wykorzystania wielokrotnej reprezentacji momentowej, kongruencji Toeplitza i oszacowania względnej części ujemnej. Nie liczyć ponownie całego drzewa.
2. Przy uzyskaniu (9) rozliczyć G03 przed zastosowaniem indukcji do $X$. Pełny dodatni E jest wystarczający, ale nie jest jedyną możliwą osłoną.
3. Potem G04. Certyfikację oddzielić od analitycznego dowodu; przygotować odtwarzalny kod zamiast traktować długi eksperyment jako dowód.
4. G05 wymaga osobnego argumentu. Twierdzenie dla całej rodziny $X$ wymaga dowodu wszystkich swoich przesłanek.

## 8. Kontrola algebraiczna i źródła

Plik check_edge_identities.py wykonuje deterministyczne sprawdzenia w arytmetyce całkowitej (wyznaczniki Bareissa) i wymiernej (sumy teleskopowe). Polecenie: python papers/clpec-right-edge-2n/check_edge_identities.py. W aktualnym przebiegu: 1120 zwykłych relacji Karlina, 400 wyjątków najwyższej warstwy, 320 relacji parzystych, 256 nieparzystych, 960 sum teleskopowych; 0 pominięć z powodu zerowych mianowników. Łącznie 3056 sprawdzeń. To testy indeksów i znaków algebraicznych na sztucznych ciągach momentów, nie dowód (DI), certyfikat rzeczywistej theta ani dowód RH.

Źródła:
* J. Nuttall, [A Moment Determinantal Framework to Study the Riemann Hypothesis and Related Questions](https://publish.uwo.ca/~jnuttall/frame.pdf), §§3–4.
* Projekt, [DeficitIComplexWindowActualStoppedAssemblySecondOrder.lean](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc76e193b908d82aaafc6f998927f4d00d29c5ff/Nuttall/DeficitIComplexWindowActualStoppedAssemblySecondOrder.lean) i [DeficitISecondOrderSignBridge.lean](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc76e193b908d82aaafc6f998927f4d00d29c5ff/Nuttall/DeficitISecondOrderSignBridge.lean), rewizja przytaczana w nocie CLPEC_Nuttall §5. Nie ponawiano formalizacji.
* Projekt, noty CLPEC_Nuttall, CLPEC_odwrocenie, CLPEC_stabilizacja i CLPEC_ograniczenie, w szczególności definicje drzewa, wcześniejszy pas DI i reprezentacje spektralne. Wyniki tych not wymagające niezależnego audytu pozostają tak oznaczone. Niniejsza nota odtwarza potrzebną algebrę i jawnie oddziela wejście DI od nowego otwartego kroku.

**Zakres pierwotnej noty.** Rekurencje są dokładne. Indukcja dla całej rodziny $X$ pozostaje warunkowa. Dla samego wyznacznika $D$ zobacz [osobny projekt dowodu](Klin_Schura.md).
