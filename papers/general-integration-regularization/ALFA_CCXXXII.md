# Alfa CCXXXII · decyzja dla wszystkich rzędów i certyfikat ograniczonych mianowników

17 grudnia 2026 · [C7](PLAN_ABC_PO_CXCVIII.md) · [Progi](ALFA_CXCVII.md) · [Asymptotyka](ALFA_CCXXX.md) · [Weryfikator i pełna lista par](check_alfa_c_228_232.js)

**Wynik dla konkretnej rodziny.** Dla $r\in\{2,3,4,5\}$, $a>0$ wymiernego o mianowniku po skróceniu co najwyżej $10^6$ i
$$
 f_a(t)=e^{-rt}(r-\tfrac32+ae^t)\exp(-ae^t)
$$
tabela poniżej wyznacza dokładne minimum na całej półosi. Licznik jest dowolny. Funkcja zmienia się z $r$. To zastosowanie (197.2), niezależne od aproksymacji CCXXX, warunków C6 i otwartych problemów przestępności momentów.

## 1. Jak odczytać wynik

W kolumnie wybranego $r$ czytamy od góry. Zwracamy **pierwszy** poziom $m$, na którym $a$ jest większe od wpisanego ułamka lub mu równe. Dla każdego niższego rozmiaru tej samej funkcji minimum wynosi 0. Każdy wpis to najmniejsza waga o dopuszczalnym mianowniku leżąca ściśle powyżej progu.

| Poziom $m$ | $r=2$ | $r=3$ | $r=4$ | $r=5$ |
|---:|---:|---:|---:|---:|
| 0 | $195025/941664$ | $47567/362489$ | $96033/999305$ | $35201/464251$ |
| 1 | $55323/592100$ | $47565/827417$ | $12477/300725$ | $31226/962239$ |
| 2 | $41132/952407$ | $3329/127851$ | $12469/669950$ | $14409/995417$ |
| 3 | $17693/870644$ | $6789/562633$ | $5773/674096$ | $4132/622893$ |
| 4 | $2841/293239$ | $523/92027$ | $1059/264005$ | $1123/362572$ |
| 5 | $3993/855985$ | $1895/699519$ | $1831/961896$ | $867/591361$ |
| 6 | $1191/526196$ | $237/181843$ | $628/688301$ | $531/757201$ |
| 7 | $503/455191$ | $302/478105$ | $305/691932$ | $110/325249$ |
| 8 | $127/234222$ | $223/724096$ | $49/228624$ | $101/615119$ |
| 9 | $5/18714$ | $150/994049$ | $23/219541$ | $43/536456$ |
| 10 | $118/893115$ | $49/659977$ | $19/369378$ | $37/941224$ |
| 11 | $5/76296$ | $24/654659$ | $19/749471$ | $16/826673$ |
| 12 | $3/92048$ | $5/275367$ | $1/79775$ | $7/732097$ |
| 13 | $11/677090$ | $5/554483$ | $1/160879$ | $4/844333$ |
| 14 | $2/246469$ | $2/445557$ | $3/970891$ | $2/849865$ |
| 15 | $2/492559$ | $1/446606$ | $1/649594$ | $1/853493$ |
| 16 | $2/982777$ | $1/893656$ | $1/1000000$ | $1/1000000$ |
| 17 | $1/979025$ | $1/1000000$ | — | — |
| 18 | $1/1000000$ | — | — | — |

Dla przykładu $r=2$ i $a=1/979026$ dają 18, a $1/979025$ daje 17. Obie liczby są dokładnymi sąsiadami granicy rozstrzygnięcia w tej klasie mianowników. Przy $a=1/10^6$ minima w kolejnych kolumnach wynoszą $18,17,16,16$.

## 2. Dlaczego wystarcza 138 znaków

W każdym z 67 wierszy danych przed ostatnim wpisem danej kolumny skrypt przechowuje $a_-/b_-<a_+/b_+$ oraz sprawdza
$$
 a_+ b_- -a_- b_+=1,\quad b_-+b_+>10^6,\quad
 T_{r,m}(0;a_-/b_-)<0<T_{r,m}(0;a_+/b_+). \tag{232.1}
$$
Żaden wymierny $u/v$ o $v\le10^6$ nie leży ściśle pomiędzy nimi. Istotnie
$$
 v=b_+(ub_--va_-)+b_-(va_+-ub_+)\ge b_++b_-
$$
dla ułamka we wnętrzu. Przez jednoznaczność i znak progu z [CXCVII §§1–3](ALFA_CXCVII.md) położenie po lewej oznacza porażkę, po prawej sukces. W ostatnim wierszu sprawdzamy tylko ścisły znak dodatni dla $1/10^6$. Każda dopuszczalna dodatnia waga jest co najmniej tak duża. Weryfikator nie ewaluuje funkcji w $a=0$. Mamy łącznie $2\cdot67+4=138$ sprawdzeń i 71 prawych końców. Ponieważ progi maleją ściśle, również żaden późniejszy próg nie może być dopuszczalną wagą.

Dla kontroli skali po ograniczeniu również licznika do $10^6$ otrzymujemy $2\sum_{d=1}^{10^6}\varphi(d)-1=607\,927\,104\,783$ różnych dodatnich ułamków. Każdy jest objęty wszystkimi czterema kolumnami. To liczba przypadków wynikających z dowodu przez podział, a nie liczba uruchomień kwadratury.

## 3. Rachunek wymierny

[Skrypt JavaScript](check_alfa_c_228_232.js) korzysta z całkowitych końców przedziałów w skali $S=2^{2496}$, precyzji odcięcia $P=272$ oraz z (198.1). W części certyfikującej nie ma porównywania przybliżeń dziesiętnych. Szczegóły odtwarzania są następujące.

1. Dla $m>0$ wybieramy $B=j/8$ tak, by $ae^B\ge2P$, oraz całkowitą górną granicę $U$ na $ae^B$. W wykładniczej dodatniego argumentu sumujemy nieujemne przedziały szeregu aż ilorazy kolejnych wyrazów są najwyżej $1/2$ i ostatni górny koniec jest $\le4/S$. Dodanie podwojonego ostatniego końca z góry wystarcza. Dla wykładniczej ujemnej odwracamy dodatni przedział.
2. Przy indeksie $l$ trzymamy przedziały dla $V=a^l/l!$ i $W=e^{-rB}(ae^B)^l/l!$, aktualizując je na zewnątrz. Z $d=l-r\ne0$ całka z (198.1) pomnożona przez $V$ wynosi $J_0=(W-V)/d$ i $J_k=(WB^k/k!-J_{k-1})/d$ dla $k\ge1$. Dla $d=0$ używamy $VB^{k+1}/(k+1)!$. Współczynniki sumujemy z czynnikiem $(-1)^l(2r-3-2l)$ i na koniec dzielimy przez 2.
3. Dla $x=r-3/2$ kończymy po $L\ge4U$, gdy $(x+L+1)U^{L+1}/(L+1)!\le2^{-P}$. To reszta dwóch rozwinięć $x e^{-y}$ oraz $y e^{-y}$ na $0\le y\le U$. Powyżej $B$ mamy $(x+y)e^{-y}\le(x+2)2^{-P}$. Łączny błąd w całce $g_j(0)$ ma moduł $\le(x+3)2^{-P}/r^j$. Dodajemy go symetrycznie, poza kosztami zaokrągleń.
4. Dla indeksów niedodatnich stosujemy $Q_0=x+s$, $Q_{k+1}=(r+s)Q_k-sQ_k'$ do $(-\partial_t)^k f_a(0)=e^{-a}Q_k(a)$. Wyznacznik ma wpisy $g_{m-i-j}(0)$ z tym przedłużeniem na ujemne indeksy. Mnożymy przez $\epsilon_r$, zachowując wspólną dodatnią skalę $S^r$. Wymagamy wykluczenia 0. Sprawdzamy też 11 przykładów [CXCVIII](ALFA_CXCVIII.md), w tym osobno wagę $1/5000000$ poza tabelą.

Uruchomienie dla całej tabeli i dla przykładowej wagi, z argumentami $r$, licznik, mianownik, w środowisku Node.js z obsługą BigInt i Array.at

~~~bash
node check_alfa_c_228_232.js
node check_alfa_c_228_232.js 2 1 979026
~~~

Sekcje pomocnicze skryptu sprawdzają 540 współczynników z §1 CCXXVIII, 675 przykładów zliczania pierwiastków CCXXIX, 12 prób rozwinięcia (230.5) i 2420 próbek nierówności lokalnych CCXXXI. Dwie ostatnie kontrole są zmiennoprzecinkowe. Żadna nie wchodzi do certyfikatu (232.1).

## 4. Dowolny limit mianownika w rodzinie (197.2)

Dla dowolnego ustalonego $r$ i całkowitego $H\ge1$ szukamy $M$ ze ściśle dodatnim $T_{r,M}(0;1/H)$ przez przeplatanie testów kolejnych poziomów i precyzji. To kończy się przez CXCVII §4. Możemy zachować $M=O_r(1+\log H)$, stosując w (230.1) górny koniec przy $U=\log H$ i dodając jeden poziom dla ścisłości. Dla ograniczonego początkowego zakresu $H$ wystarczy jeden próg dla jego największego mianownika lub mniejszej wagi. Stałe z CCXXX są obliczalne, choć duże.

Dla każdego $m<M$ obejmujemy $s_m$ otwartym przedziałem długości $<1/H^2$ ze ściśle przeciwnymi znakami na wymiernych końcach, jak w CXCVIII §2. Wewnątrz może pozostać najwyżej jeden ułamek o mianowniku do $H$, gdyż różne takie ułamki dzieli co najmniej $1/H^2$. Przedziały zawężamy też do rozłączności i zachowujemy ich kolejność przez ścisłe różnice progów. Nie wymaga to testu równości. Zostaje co najwyżej $O_r(1+\log H)$ nierozstrzygniętych wag, każda z dwiema sąsiednimi możliwościami. Dla konkretnego $H=10^6$ i czterech powyższych rzędów nie pozostała żadna dzięki (232.1). Przy dowolnym $H$ trzeba jeszcze rozpoznać ewentualne trafienie w sam próg, aby zawsze uzyskać wynik dokładny. Znalezienie przykładowej wagi o zadanym minimum jest łatwiejsze przez otwarty przedział z (197.2).

## 5. Połączenie małych i dużych rzędów w C7

Dla wszystkich skończonych dodatnich danych CLXXX z $0<k\le1$ przyjmujemy następujące rozwiązania zależne od dostępu do danych. Ustalenie któregokolwiek $r$ nie wymaga wiedzy, od którego rzędu działa CLXII.

| Model | Gwarancja zakończenia i wynik |
|---|---|
| Dane i dokładne porównania CLXXXI | Eliminacja (181.1) i odcięcie CLXXX rozstrzygają każdy poziom. Z [CCI](ALFA_CCI.md) przeszukiwanie od 0 kończy się przy pierwszym sukcesie. |
| Dane wymierne i test zerowania wielomianów w (229.1) | [CCIX](ALFA_CCIX.md) daje przedział, [CCXXIX](ALFA_CCXXIX.md) kończy decyzję na każdym poziomie. Potrzeba najwyżej $\lceil\log_2 r\rceil$ takich decyzji. |
| Dane wymierne z samym C4 dla współczynników rozwinięć | CCIX §4 daje dwie sąsiednie możliwości lub dokładny wynik. Ostatnie rozróżnienie może wymagać C5. |
| Dane wymierne bez dodatkowych operacji | Bezwarunkowy przedział CCIX. Dokładne minimum, gdy rozstrzygają testy szczególne, np. [CXCV](ALFA_CXCV.md), lub powyższa tabela. W pełnej klasie problem otwarty. |
| Programy zwracające tylko przybliżenia rzeczywistych współczynników | [CLXXXII](ALFA_CLXXXII.md) wyklucza uniwersalny algorytm, nawet dla dwóch możliwych odpowiedzi. |

W każdym algorytmie z dokładną decyzją można użyć krótszej ścieżki dla dużego rzędu, **jeśli** potwierdzono warunki [CCXXXI](ALFA_CCXXXI.md). Startując ze znanego górnego poziomu, schodzimy po jednym w oknie z potwierdzonymi hipotezami. Poza nim lub przy braku kontroli stosujemy pełną decyzję dla danego modelu. Po pierwszej porażce dziedziczenie CXCIX wyklucza wszystkie niższe poziomy. Przy sukcesie w 0 kończymy od razu. Format świadectwa podaje CCIII. Brak efektywnego progu C6 nie blokuje tej pełnej ścieżki. C7 obejmuje złożenie decyzji przy zadeklarowanych operacjach. Nie rozwiązuje samodzielnie C4 ani C5 na dowolnym wymiernym wejściu.
