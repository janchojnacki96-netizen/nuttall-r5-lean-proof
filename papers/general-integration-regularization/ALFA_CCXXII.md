# Alfa CCXXII · drugi moment i podział bez założeń o znakach niższych rozmiarów

17 grudnia 2026 · [C4–C5](PLAN_ABC_PO_CXCVIII.md) · [Pierwsza całka](ALFA_CCIV.md) · [Równości](ALFA_CCXXI.md) · [Kontrola](check_alfa_ccxxii.py)

**Wynik.** Przy $f=e^{-s}P(s)$, $s=ae^t$, $a>0$ wymiernym, $P\in\mathbb Q[s]$ dodatnim na $[a,\infty)$, podział dla drugiej całki można zbudować wyłącznie z wielomianów i pierwszej całki. Porównania drugiego momentu są potrzebne tylko w punktach podziału, również gdy nie wszystkie niższe rozmiary na poprzednim poziomie mają właściwy znak. Dla dowolnego poziomu mamy analogiczną rekurencję. Poniżej podajemy jej koszt oraz dokładną postać nadal otwartych testów równości.

## 1. Różniczkowanie względem kofaktora

Przy oznaczeniach z CC i $m\ge2$, $p\ge1$ mamy tożsamość
$$
 T'_{p,m}T_{p-1,m-2}-T_{p,m}T'_{p-1,m-2}
       =-T_{p,m-1}T_{p-1,m-1} . \tag{222.1}
$$
Pochodna jest po czasie. Przy $p=1$ wynika to z $g_m'=-g_{m-1}$. Nie zakładamy niezerowości żadnego z wyznaczników.

Dla $p\ge2$ w macierzy $[g_m^{(i+j)}]$ bierzemy wiersze od $0$ do $p$ i kolumny od $0$ do $p-1$. Niech $X$ będzie listą wierszy $1,\ldots,p-2$, a $a_0,b_0,c_0$ wierszami $0,p-1,p$. Piszemy $[uv]=\det(X,u,v)$ oraz $[u]$ dla wyznacznika $(X,u)$ bez kolumny 0. Mamy
$$
 [a_0c_0][b_0]-[a_0b_0][c_0]=[b_0c_0][a_0].
$$
To relacja w dwóch wymiarach po wyłączeniu wspólnych wierszy, bezpośrednio przez rozwinięcie, także przy zależności wierszy przez ciągłość. Różniczkowanie zmienia tylko ostatni wiersz kolejnej listy. Zatem lewa strona po pomnożeniu przez $(-1)^{p-2}$ jest lewą stroną (222.1) bez znaków $\epsilon_p\epsilon_{p-1}$. Na prawej $(-1)^{p-2}[a_0]$ ma również wiersze w naturalnej kolejności. Obie macierze prawej strony mają łączne przesunięcie indeksu pochodnej o jeden każda, co daje $(-1)^p(-1)^{p-1}=-1$ po zmianie poziomu. Wprowadzamy znaki $\epsilon_p\epsilon_{p-1}$ i otrzymujemy (222.1).

Na odcinkach bez zer $C=T_{p-1,m-2}$ mamy więc dla $D=T_{p,m}$ oraz $U=T_{p,m-1}T_{p-1,m-1}$
$$
 (D/C)'=-U/C^2 . \tag{222.2}
$$
W (200.1) mianownik ma poziom $m-1$, tutaj $m-2$. Ten drugi wybór pozwala przy $m=2$ użyć **wielomianowego** mianownika po wyjęciu wykładniczej.

## 2. Zera, krotności i koszt

Przy dodatnim ogonie CLXXX żaden wyznacznik nie jest identycznie zerowy. Na każdym otwartym odcinku wydzielonym zerami $C,U$ iloraz jest ściśle monotoniczny z niezerową pochodną. Każde zero na odcinku jest proste. Do sprawdzenia znaku $D$ wystarczą znaki jednostronne oraz wartości w punktach podziału, gdyż $C$ ma na każdym odcinku stały znak. Dla ostatniego rozmiaru dopuszczamy zero wewnętrzne z dwoma dodatnimi znakami, dla niższych wymagamy ścisłości. Na brzegu wystarcza znak na prawo. W nieskończoności znamy znak. Gdy potrzebujemy samych zer do kolejnego poziomu, na odcinku ze zmianą znaku jest dokładnie jedno i można je izolować.

Niech $e=\operatorname{ord} C$, $j=\operatorname{ord} U$ w skończonym punkcie podziału, z rzędem 0 dla niezerowej wartości. Z (222.1)
$$
 \operatorname{ord}D\in\{e,j+1-e\} \tag{222.3}
$$
po odrzuceniu ujemnych liczb. Rzeczywiście przy różnym rzędzie $d$ licznika i $e$ mianownika wyraz wiodący ma czynnik $d-e$ i rząd $d+e-1$. Wystarczy badać pochodne najwyżej do $\max(e,j+1-e)$. W szczególności gdy $e=0$ i $D=0$, otrzymujemy dokładnie $j+1$. Działa to również przy równoczesnym zerze obu czynników $U$. Dla każdego poziomu liczba różnych zer wewnętrznych spełnia
$$
 Z_{p,m}\le 2Z_{p-1,m-2}+Z_{p,m-1}+Z_{p-1,m-1}+1 . \tag{222.4}
$$
To twierdzenie Rolle'a dla $D/C$ na składowych dopełnienia zer $C$, z osobnym doliczeniem tych zer. Końcowych punktów skończonych do zbadania, wliczając brzeg, jest najwyżej $1+Z_{p-1,m-2}+Z_{p,m-1}+Z_{p-1,m-1}$. Jest to ograniczenie liczby miejsc, a nie koszt arytmetyczny ich wyznaczenia.

## 3. Jawna lista momentów

Niech $Q_0=P$, $c_j=Q_j(0)$ i $Q_{j+1}$ będzie obrazem $Q_j$ przez operator wielomianowy z CCIV §2, który pomija wyraz stały. Kładziemy $R_0=1$, $R_i=e^s I^i(e^{-s})$ dla $i\ge1$. Mamy
$$
 R_i'=R_i-R_{i-1}/s,\qquad
 H_m=Q_m+\sum_{i=1}^m c_{m-i}R_i \quad(m\ge1), \tag{222.5}
$$
tym razem z pochodną po $s$. Wynika to przez całkowanie każdego wyrazu i $I(e^{-s}R_i)=e^{-s}R_{i+1}$. W (204.1) mamy $R=R_1$. Definiujemy $F_{p,m}=e^{ps}T_{p,m}$, $F_{0,m}=1$. Wstawiamy (222.5) oraz $H_{-l}$ z CCIV §4 do podpisanego wyznacznika. Wielomian $F_{p,m}$ ma stopień w $R_i$ co najwyżej $\min(p,m-i+1)$, bo tylko pierwsze $m-i+1$ wierszy mogą zawierać ten moment. W szczególności
$$
 F_{p,m}=V_{p,m}(s,R_1,\ldots,R_{m-1})
       +(-1)^{p-1}c_0 F_{p-1,m-2}R_m \quad(m\ge2).\tag{222.6}
$$
Dla $m=2$ to
$$
 F_{p,2}=A+B R_1+C_2 R_1^2+E R_2,\qquad
 E=(-1)^{p-1}c_0 F_{p-1,0},\qquad A,B,C_2,E\in\mathbb Q[s]. \tag{222.7}
$$
Dla przykładu $F_{2,2}=(Q_1+c_0R_1)^2-P(Q_2+c_1R_1+c_0R_2)$. Pochodne w $s$ po usunięciu mianowników zachowują postać (222.7). Przy ustalonej wartości $s>0$ czynnik wykładniczy i zamiana $D_t=s\partial_s$ nie zmieniają znaku pierwszego niezerowego wyrazu.

## 4. Dokładne brakujące porównania na drugim poziomie

Dla $j=p-1,p$ wyznaczamy zera $F_{j,1}=A_j+B_j R_1$ przez CCIV §3. Dla $j=0$ nie ma zer. Przy $B_j\not\equiv0$ wystarczy $Z_{j,1}\le2\deg B_j+\deg K_j+1$ z (204.2) i Rolle'a. Przy $B_j\equiv0$ wystarcza stopień $A_j$. Trzecia lista to zera wielomianu $F_{p-1,0}$. Nie trzeba sortować przez nieograniczone czekanie na rozdzielenie dwóch przybliżeń.

- Każde zero na liście pierwszego poziomu jest algebraicznym punktem podziału CCIV albo jedynym zerem na wskazanym odcinku z algebraicznymi końcami, gdzie $B_j\ne0$. Dopuszczamy prawy koniec nieskończony. Można wtedy szukać skończonego końca przez znany znak ogona.
- Do porównania z punktem algebraicznym sprawdzamy przynależność do odcinka i równanie pierwszego poziomu w tym punkcie. Dla dwóch zer zadanych na odcinkach porównujemy funkcje wymierne $-A_j/B_j$. Przy różnicy nietożsamościowej wspólne zero może leżeć tylko w skończonej liście algebraicznych zer licznika różnicy. Sprawdzamy przynależność do obu odcinków i równanie. Przy identycznych funkcjach wystarczy zbadać, czy pierwsze zero leży też w drugim odcinku, przez porównanie z jego końcami. Po wykluczeniu równości rozdzielamy przedziały.
- W każdym otrzymanym punkcie algebraicznym $\alpha$, w tym na brzegu, potrzebujemy znaku $A(\alpha)+B(\alpha)R_1(\alpha)+C_2(\alpha)R_1(\alpha)^2+E(\alpha)R_2(\alpha)$ oraz w razie zera analogicznych pochodnych do (222.3). Przy $E=0$ wystarczają porównania $R_1$ z liczbami algebraicznymi przez rozkład trójmianu.
- W pozostałych punktach $\alpha$ mamy $R_1(\alpha)=-A_j(\alpha)/B_j(\alpha)$. Wstawiamy tę wartość **po różniczkowaniu**. Pozostaje porównanie $R_2(\alpha)$ z funkcją wymierną w $\alpha$ lub znak wielomianu w $\alpha$. Ten ostatni sprawdzamy przez zestawienie z jego algebraicznymi zerami jak wyżej. Jeżeli $c_0=0$, znika potrzeba badania $R_2$ na całej liście.

To redukcja z dowodem zakończenia **przy** rozstrzyganiu wymienionych porównań, łącznie z równością. Dla nierówności ścisłych wystarcza obliczanie przedziałowe. Przy danych wymiernych wciąż potrzebny jest ogólny test zera dla pierwszego momentu w punktach algebraicznych, dla (222.7) w tych punktach i dla $R_2(\alpha)$ minus funkcja wymierna przy $R_1(\alpha)$ zadanym przez równanie pierwszego poziomu. [CCXXI](ALFA_CCXXI.md) pokazuje konieczność rozpoznawania przynajmniej pierwszego z tych problemów dla argumentów i kandydatów wymiernych, jeśli celem jest uniwersalny algorytm minimum. Nie dowodzi konieczności niezależnego rozstrzygania każdej formalnie możliwej kombinacji w (222.7).
