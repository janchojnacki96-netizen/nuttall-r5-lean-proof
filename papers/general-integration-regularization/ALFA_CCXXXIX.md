# Alfa CCXXXIX · dokładne minimum z wielokrotnym zerem dla każdego rzędu od 3

17 grudnia 2026 · [C4–C5](PLAN_ABC_PO_CXCVIII.md) · [Przykład liczbowy](ALFA_CCXXXVIII.md) · [Test](check_alfa_c45.py)

**Twierdzenie konstrukcyjne do audytu.** Dla dowolnych liczb całkowitych
$$
 r\ge3,\qquad M\ge1,\qquad e\ge2\ \text{parzystego}
$$
można efektywnie podać dodatnie dane wymierne CLXXX z jedną wagą i $k=1$ takie, że $m_f(r)=M$. Na pierwszym poprawnym poziomie $T_r$ ma na domkniętej półosi dokładnie jedno zero, krotności **dokładnie $e$**. Można je umieścić na brzegu lub w dodatnim czasie. Przy $q=\max(0,M-r+2)$ już całka numer $q+1\le M$ wychodzi poza klasę (195.1).

To rozstrzyga nieskończone rodziny z równością. Nie daje decyzji dla dowolnej zadanej funkcji. W §§1–4 najpierw rozwiązujemy łatwiejszy przypadek styku wewnętrznego bez narzucania jego krotności. §5 daje pełną konstrukcję dla obu położeń i każdej żądanej parzystej krotności. Używamy skończonych rzędów i (67.1).

## 1. Funkcja z wysokim zerem i dodatnią prawą stroną

Piszemy $s=Ae^t$, $D=s\partial_s$, $x=\log(s/a)$. Operatory $D$ i $\partial_x$ są równe. Zaczynamy od
$$
 h(s)=e^{-s}(s-a)^d,\qquad d\ge r+1,\quad d-r+1\text{ parzyste}.
$$
Potrzebujemy $T_p(h)>0$ dla $s>a$ i $1\le p\le r$. Dla każdej konkretnej pary $a,d$ jest to test wielomianowy po usunięciu $e^{-ps}$. Uzasadnimy, że dla $a=d$ wszystkie dostatecznie duże $d$ działają, więc wyliczanie par z tym testem kończy się. Mniejsze przykłady można znajdować osobno.

Niech $\ell=\log h$, $y=a/s\in(0,1)$, $\sigma^2=-D^2\ell=s+dy/(1-y)^2$. Dla $j\ge3$ mamy
$$
 |D^j\ell|\le s+d\sum_{n\ge1}n^{j-1}y^n
 \le s+(j-1)!\,d\,y/(1-y)^j .
$$
Druga nierówność wynika z $n^{j-1}\le(j-1)!\binom{n+j-2}{j-1}$. Przy $a=d$ zachodzi $\sigma^2\ge d$ oraz $\sigma^2(1-y)^2\ge d((1-y)^2+y)\ge3d/4$. Zatem dla $3\le j\le 2r-2$ ilorazy $|D^j\ell|/\sigma^j$ są jednostajnie $O_r(d^{1-j/2})$.

W każdym punkcie normalizujemy funkcję zmiennej $z$ do
$$
 h(se^{z/\sigma})\,h(s)^{-1}\exp(-zD\ell(s)/\sigma).
$$
Jej logarytm ma wartość i pierwszą pochodną 0, drugą pochodną $-1$ oraz dalsze potrzebne pochodne dążące jednostajnie do 0. Pochodne samej funkcji do rzędu $2r-2$ dążą więc jednostajnie do pochodnych $e^{-z^2/2}$ w zerze przez wielomianowe reguły różniczkowania. Zmiana skali i mnożenie przez wykładniczą liniową zachowują znak każdego wyznacznika przez dwie trójkątne zmiany bazy. Graniczne podpisane wyznaczniki to $\prod_{i=0}^{p-1}i!>0$, co widać po wyłączeniu czynników jednozmiennych z $e^{-(z+w)^2/2}$. To kończy dowód istnienia.

## 2. Kolejne całki i dokładna krotność

Dla $N\ge0$ wprowadzamy
$$
 J_N b(s)=s^{-N}\int_s^\infty u^{N-1}b(u)\,du,\qquad
 (D+N)J_N b=-b,\qquad J_0=I .
$$
Niech $b_0=h$, $b_j=J_{N_j}b_{j-1}$, gdzie pierwsze $l=r-1-m$ indeksów to ściśle rosnące dodatnie liczby całkowite, a następne $m$ są zerowe. Bierzemy $F=b_l$ oraz $G=b_{r-1}=I^mF$. Każde $b_j$ dla $1\le j\le l$ ma postać $s^{-N_j}e^{-s}Q_j(s)$ z wymiernym wielomianem, bo pod całką pozostają nieujemne potęgi razy $e^{-u}$. Z równania dla $J_N$ wyraz stały w szeregu Laurenta $F$ przy $s=0$ wynosi
$$
 [s^0]F=(-1)^l(-a)^d/(N_1\cdots N_l)\ne0.
$$
Zatem $IF$ wymaga członu logarytmicznego przy zerze i nie ma postaci (195.1), jak w [CCXXXVIII §3](ALFA_CCXXXVIII.md).

Dla każdego $j$ mamy ścisłe znaki do rozmiaru $r$ na $s>a$. Przy $J_N$ stosujemy [wzór (196.2)](ALFA_CXCVI.md) do $s^N b_{j-1}$ i jego całki, po czym mnożymy przez $s^{-N}$. Czynniki te są wykładniczymi liniowymi w czasie. Na etapach z $N>0$ warunek w nieskończoności wynika z [CC §2](ALFA_CC.md) dla wielomianów Laurenta, a na etapach $N=0$ z tego samego wyniku dla kolejnych całek $F$. Na brzegu $s=a$ mamy ponadto
$$
 T_p(b_j)(a)>0\quad(1\le p\le j,\ j\le r-1).
$$
Istotnie dla $p=1$ całka jest dodatnia. Dla $p\le j$ mianownik rozmiaru $p-1$ z poprzedniego etapu w (196.2) jest dodatni w $a$ przez indukcję. Sam iloraz ma ściśle dodatnią dolną granicę od całkowania po dowolnym ustalonym przedziale wewnętrznym na prawo od $a$. Ciągłość daje tezę.

Dla $1\le j\le r-1$ w wyznaczniku rozmiaru $j+1$ zastępujemy ostatnią kolumnę, odpowiadającą $D^j$, kolumną odpowiadającą monicznemu operatorowi $\prod_{i=1}^j(D+N_i)$. Jej wpisy to $(-1)^jD^i h$, $0\le i\le j$. Współczynnik przy dolnym wpisie po uwzględnieniu obu znaków to $T_j(b_j)$, bo $\epsilon_{j+1}/\epsilon_j=(-1)^j$. W zmiennej $x$ mamy $h=e^{-a}a^d x^d+O(x^{d+1})$. Wszystkie pozostałe wpisy kolumny znikają co najmniej o rząd szybciej. Dlatego
$$
 T_{j+1}(b_j)
 =T_j(b_j)(a)e^{-a}a^d\frac{d!}{(d-j)!}\,x^{d-j}
   +O(x^{d-j+1}). \tag{239.1}
$$
Krotność jest dokładna także przy obecności wielu niewyliczonych momentów.

## 3. Styk we wnętrzu i minimalność

Wybieramy wymierne $A<a$ dostatecznie bliskie $a$. Na krótkim odcinku z lewej $F>0$ i wszystkie niższe rozmiary dla $G$ są dodatnie przez §2. Ostatni jest dodatni poza $a$ przez parzystość $d-r+1$ w (239.1). Można skutecznie wybrać $A$, sprawdzając kolejno mniejsze przedziały z osłonami na pochodne i dzieląc ostatni wyznacznik przez znaną potęgę. Dla tego dzielenia wystarcza dodatniość pochodnej rzędu $d-r+1$ na krótkim przedziale, bo niższe pochodne w $a$ znikają z tożsamości. Działamy po $x$ lub po $s$.

Według (67.1) poziom $m$ działa. Na poziomie $m-1$ wyznacznik rozmiaru $r-1$ znika we wnętrzu w $s=a$ na mocy (239.1) z $j=r-2$. W tym rozmiarze wymagana jest ścisłość. Co więcej, wykładnik $d-r+2$ jest nieparzysty, więc na lewo mamy odcinek ujemnego znaku. Dziedziczenie wyklucza wszystkie wcześniejsze poziomy. Otrzymaliśmy $m_F(r)=m$.

## 4. Dowolnie duże minimum przy styku wewnętrznym

W §2 bierzemy $l=1$, $N_1=N$ i $m=r-2$. Dla zadanego $q\ge1$ zastępujemy wejście przez $f=(-D)^qF$. Wystarczy wziąć odpowiednio duże całkowite $N$, bo
$$
 (-D)^q F=N^q F+\sum_{j=0}^{q-1}N^{q-1-j}(-D)^j h .
$$
Dla dostatecznie dużego stałego $S>a$ na całym $s\ge S$ wszystkie składniki są dodatnie dla każdego $N$, przez dodatnie wyrazy wiodące wielomianów po wyjęciu $e^{-s}$. Na $[a,S]$ całkowanie w $J_N$ po $[2S,3S]$ daje $F\ge c2^N$ z $c>0$ niezależnym od $s,N$. Suma po prawej ma tam moduł $O_q(N^{q-1})$. Dodatniość można sprawdzać dokładnie wielomianowo, zwiększając $N$. Następnie wybieramy $A$ jak w §3, także z $f>0$ po lewej. Przez zanik w nieskończoności $I^q f=F$. Sukces i porażka są na tych samych dwóch funkcjach co poprzednio. Wobec tego
$$
 \boxed{m_f(r)=q+r-2.}
$$
Pierwszy poziom wychodzący poza (195.1) to $q+1$.

## 5. Dwie potęgi przy jednej wadze

Przesunięcie lewego końca do $A=a$ w §3 nie wystarcza do dowodu minimalności. Dla $F$ z tamtej konstrukcji już poziom 0 jest poprawny na $s>a$. Teraz wymusimy porażkę poprzedniego poziomu na prawo od styku.

Przy danych twierdzenia wybieramy
$$
 m=\min(M,r-2),\quad q=M-m,\quad l=r-1-m,\quad
 k_0=r-2,\quad d=r-1+e,\quad Q=d-k_0 .
$$
Indeks $k_0$ jest rozmiarem bloku, potęga czasu nadal wynosi 1. Wybieramy $n>d$ tej samej parzystości co $d$, tak duże, by dla $P=n-k_0$ zachodziło
$$
 (P-Q)^2>2(P+Q),\qquad T_p(e^{-s}(s-a)^n)>0\quad(s>a,\ 1\le p\le r).
 \tag{239.2}
$$
Możemy wziąć $a=n$ i zwiększać $n$ przez §1. Użyjemy oznaczenia $(j)_{\underline i}=j!/(j-i)!$ dla $j\ge i$. Przy małym dodatnim wymiernym $\eta$ kładziemy
$$
 \varepsilon=
 a^{n-d}\frac{(n)_{\underline{k_0}}}{(d)_{\underline{k_0}}}\eta^{n-d},
 \qquad h_\varepsilon=e^{-s}\big((s-a)^n+\varepsilon(s-a)^d\big).
 \tag{239.3}
$$
Stosujemy listę operatorów §2 do $h_\varepsilon$. Piszemy $F_\varepsilon=b_l$, $U_\varepsilon=b_{r-2}$, $G_\varepsilon=b_{r-1}$ i bierzemy wejście $f_\varepsilon=(-D)^qF_\varepsilon$. Zatem $I^Mf_\varepsilon=G_\varepsilon$ i $I^{M-1}f_\varepsilon=U_\varepsilon$. Wyraz stały w $F_\varepsilon$ wynosi $(-1)^l h_\varepsilon(0)/(N_1\cdots N_l)\ne0$, gdzie argument 0 oznacza $s=0$. Obie potęgi mają tę samą parzystość. Gdy $q>0$, mamy $l=1$ i wcześniej wybieramy $N$ z §4 dla $h_0=e^{-s}(s-a)^n$. Gdy $q=0$, wystarczą $N_i=i$.

**Sukces na poziomie $M$.** Przy $\varepsilon=0$ wszystkie potrzebne znaki na $s>a$ są ścisłe przez (239.2) i §2, a wejście jest dodatnie łącznie z $a$. Na zwartym odcinku z dala od $a$ znaki utrzymują się dla małych $\varepsilon$. Na ogonie obowiązuje wspólne odcięcie [CLXXX](ALFA_CLXXX.md) dla $0\le\varepsilon\le1$. Wyraz najwyższej potęgi wejścia pochodzi z potęgi $n$ i nie zależy od $\varepsilon$, bo $J_N$ obniża stopień wiodący po wyjęciu $e^{-s}$ o jeden, a $-D$ podnosi o jeden. Wszystkie inne współczynniki mają wspólne osłony.

Przy $s=a$ dla $\varepsilon=0$ niższe rozmiary dla $G_0$ są ściśle dodatnie, w tym $T_{r-1}(G_0)(a)$. Na stałym małym przedziale $0\le x\le x_0$ te ścisłe znaki i dodatniość wejścia utrzymują się jednostajnie po małej zmianie. Rozwijamy ostatnią kolumnę jak w (239.1) dla $j=r-1$. Dokładnie otrzymujemy
$$
 T_r(G_\varepsilon)
 = T_{r-1}(G_\varepsilon) D^j h_\varepsilon
   +\sum_{i<j}C_i(x,\varepsilon)D^i h_\varepsilon .
$$
Współczynniki w sumie są ograniczone. Dla $b=n,d$ pochodna rzędu $j$ funkcji $e^{-s}(s-a)^b$ ma wyraz wiodący $e^{-a}a^b(b)_{\underline j} x^{b-j}$, a pochodne niższe mają co najmniej jedną dodatkową potęgę $x$. Zmniejszając $x_0$, otrzymujemy dolną granicę $c(x^{n-j}+\varepsilon x^{d-j})$ dla $0<x\le x_0$ z $c>0$ niezależnym od małego $\varepsilon\ge0$. Przy $\varepsilon>0$ krotność w 0 wynosi dokładnie $d-j=e$.

**Porażka na poziomie $M-1$.** W wyznaczniku $T_r(U_\varepsilon)$ zastępujemy dwie ostatnie kolumny przez kolumny monicznych operatorów
$$
 L=\prod_{i=1}^{k_0}(D+N_i),\qquad DL.
$$
Są to trójkątne zmiany z przekątną 1. W wierszu $i$ wpisy nowych kolumn to $(-1)^{k_0}D^i h_\varepsilon$ oraz $(-1)^{k_0}D^{i+1}h_\varepsilon$. Obliczamy w **dodatnim czasie względem styku** $x=\eta$. Dla $C=e^{-a}a^n(n)_{\underline{k_0}}>0$ z doboru (239.3) mamy
$$
 \begin{split}
 D^{k_0}h_\varepsilon&=C\eta^P(2+O(\eta)),\\
 D^{k_0+1}h_\varepsilon&=C\eta^{P-1}(P+Q+O(\eta)),\\
 D^{k_0+2}h_\varepsilon&=C\eta^{P-2}(P(P-1)+Q(Q-1)+O(\eta)).
 \end{split}
$$
Dolne dwa wiersze dają w rozwinięciu przez te kolumny podpisany czynnik
$$
 T_{k_0}(U_\varepsilon)
 \big((D^{k_0+1}h_\varepsilon)^2-D^{k_0}h_\varepsilon D^{k_0+2}h_\varepsilon\big)
$$
przez $\epsilon_{k_0+2}/\epsilon_{k_0}=-1$. Każda inna para wierszy kosztuje dodatkową potęgę $\eta$, bo wpis pochodnej rzędu $i$ jest $O(\eta^{n-i})$ przy $x=\eta$ dla $i\le k_0+2$. Wszystkie dopełnienia pozostają ograniczone. Z §2 mamy $T_{k_0}(U_0)(a)>0$. Ostatecznie
$$
 \frac{T_r(U_\varepsilon)|_{x=\eta}}{C^2\eta^{2P-2}}
 \longrightarrow
 T_{k_0}(U_0)(a)\big[2(P+Q)-(P-Q)^2\big]<0.
 \tag{239.4}
$$
To daje świadectwo porażki bez korzystania z wartości w samym styku. Dla $A=a$ dostajemy minimum $M$ z zerem na brzegu. Przy ustalonym małym $\eta>0$ wybieramy ewentualnie wymierne $A<a$ jak w §3. Teraz parzystość $e$ gwarantuje sukces po obu stronach, a ujemny punkt z (239.4) pozostaje na półosi. Otrzymujemy to samo minimum z zerem wewnętrznym.

**Efektywność.** Dla kolejnych $\eta=1/j$ uruchamiamy próby równolegle. Dla każdej próby wyznaczamy ogon CLXXX i sprawdzamy ścisłe znaki z [CCII](ALFA_CCII.md) na zwartym odcinku. Przy $a$ niższe pochodne do rzędu $e-1$ znikają na mocy zmiany kolumny. Potwierdzamy dodatniość pochodnej rzędu $e$ w małym otoczeniu. Sprawdzamy też ujemny znak w $x=\eta$. Wszystkie testy są ścisłe i dla dostatecznie małych $\eta$ się zakończą. Koszt może być duży. Dla konkretnego niewielkiego przykładu (238.2) wystarczy [CCXXXVIII §3](ALFA_CCXXXVIII.md).

**Zakres kontroli.** [Skrypt](check_alfa_c45.py) odtwarza przykłady §1, tożsamości operatorowe i krotności na formalnych danych dla wybranych rzędów, współczynnik (239.4) oraz pełny przykład (238.3). Nie wykonuje szukania $\eta$ w §5 dla dowolnego rzędu.
