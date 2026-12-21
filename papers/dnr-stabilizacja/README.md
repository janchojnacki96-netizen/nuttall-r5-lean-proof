# Stabilizacja znaku w kolumnach D(n,r) a hipoteza Riemanna

Projekt „Zrozumienie” · 21 grudnia 2026 · Nota do niezależnego audytu

**Wynik.** W kryterium wyznacznikowym wystarczy wymagać, aby dla każdego ustalonego $n$ znaki wyznaczników od pewnego rzędu były ściśle dodatnie albo od pewnego rzędu ściśle ujemne. Próg i wybór znaku mogą zależeć od $n$. Wystarczą nawet dowolnie długie wspólne odcinki stałego ścisłego znaku dla każdej skończonej liczby początkowych kolumn. W §8 podajemy dwa warunki porównujące wielkości wyznaczników w jednym wspólnym rzędzie. Każdy z nich jest równoważny RH. Bezwarunkowe wykazanie stabilizacji pozostaje otwarte.

## 1. Normalizacja i twierdzenie

Przyjmujemy $\xi(s)=s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)/2$ oraz konwencję z [pracy o liniowych ograniczeniach, dodatek o sektorze](../linear-bounds/PL/main.tex). Niech

$$
F(z)=\frac{\xi(1/2+\sqrt z)}{\xi(1/2)}
=\sum_{j\ge0}e_jz^j,\qquad
e_j=\frac{4^j\beta_j}{\beta_0},\qquad \beta_0=\xi(1/2)/8>0.
$$

Funkcja $F$ jest cała dzięki parzystości względem środka. Nie zależy od wyboru pierwiastka. Definiujemy

$$
H(z)=\frac1{F(-z)}=\sum_{j\ge0}h_jz^j,\qquad
D(n,r)=\det[\beta_{n+j-i}]_{0\le i,j<r}.
$$

Szereg dla $H$ jest lokalny w zerze. Współczynniki o ujemnych indeksach przyjmujemy za zero. Na wykresie kolumna oznacza ustalone $n$, a $r$ rośnie w górę.

**Twierdzenie.** Następujące warunki są równoważne.

1. Zachodzi RH.
2. Dla każdych całkowitych $n,r\ge1$ mamy $D(n,r)>0$.
3. Dla każdego $n\ge1$ istnieją $R_n\ge1$ i $\sigma_n\in\{-1,1\}$ takie, że $\sigma_nD(n,r)>0$ dla każdego całkowitego $r\ge R_n$.
4. Dla każdego niezerowego $P\in\mathbb R[z]$ ciąg $[z^r]P(z)H(z)$ ma skończenie wiele zmian znaku po pominięciu wyrazów zerowych.
5. **Wspólne odcinki.** Dla każdych całkowitych $m,L\ge1$ istnieją całkowite $R\ge1$ i znaki $\sigma_1,\ldots,\sigma_m\in\{-1,1\}$ takie, że
   $\sigma_n D(n,r)>0$ dla wszystkich $1\le n\le m$ i wszystkich całkowitych $R\le r<R+L$.
6. **Jeden rząd, próg $1/r$.** Dla każdego całkowitego $m\ge1$ istnieje całkowite $r\ge m$ takie, że $r\,|D(n-1,r)D(n+1,r)|<D(n,r)^2$ jednocześnie dla $1\le n\le m$.
7. **Jeden rząd, próg $1/m$.** Dla każdego całkowitego $m\ge1$ istnieje całkowite $r\ge m$ takie, że $m\,|D(n-1,r)D(n+1,r)|<D(n,r)^2$ jednocześnie dla $1\le n\le m$.

W punkcie 5 początek odcinka jest wspólny dla wszystkich $m$ kolumn. Znaki mogą zależeć od kolumny i wybranego odcinka. Brak wymagań poza odcinkiem. W punkcie 3 zera na końcowym odcinku są wykluczone. W punkcie 4 są dozwolone. Dla $n=0$ zawsze mamy $D(0,r)=\beta_0^r$.

## 2. Dwie reprezentacje wyznacznika

Iloczyn Hadamarda funkcji $F$ ma postać

$$
F(z)=\prod_{\Im\rho>0}(1+x_\rho z),\qquad
x_\rho=-(\rho-1/2)^{-2},\qquad \sum_\rho |x_\rho|<\infty .
$$

Zera nietrywialne liczymy z krotnościami. W zmiennej $z$ rząd funkcji jest co najwyżej $1/2$, więc w iloczynie rodzaju zero normalizacja $F(0)=1$ ustala stałą. Wówczas $e_j$ i $h_j$ są odpowiednio elementarnymi i zupełnymi jednorodnymi funkcjami symetrycznymi tych zmiennych. Obie tożsamości Jacobiego–Trudiego dla prostokąta o $n$ wierszach długości $r$ dają

$$
\frac{4^{nr}}{\beta_0^r}D(n,r)
=\det[e_{n+j-i}]_{0\le i,j<r}
=s_{(r^n)}(x)
=\det[h_{r+j-i}]_{0\le i,j<n}. \tag{1}
$$

Pierwsza równość wynika z wyłączenia potęg 4 z wierszy i kolumn. Pozostałe można najpierw zastosować do skończonych list, a potem przejść do granicy współczynników dzięki bezwzględnej sumowalności.

Przy RH wszystkie $x_\rho$ są dodatnie. W rozwinięciu Schura po tablicach półstandardowych występuje dodatni jednomian $(x_1\cdots x_n)^r$ z tablicy o stałym wpisie $i$ w wierszu $i$. Pozostałe wyrazy są nieujemne. To daje 1 ⇒ 2. Implikacja 2 ⇒ 3 jest natychmiastowa.

## 3. Lemat o zmianach znaku na dyskretnej półosi

Niech $f_0,\ldots,f_k$ będą rzeczywistymi funkcjami całkowitego argumentu $m\ge M$. Załóżmy, że dla każdego $1\le p\le k+1$ wyznacznik

$$
C_p(m)=\det[f_j(m+i)]_{0\le i,j<p}
$$

ma stały niezerowy znak na tej półosi. Wtedy każda kombinacja liniowa tych funkcji ma tam najwyżej $k$ zmian znaku po usunięciu zer.

**Dowód.** Dla $k=0$ wystarcza znak $f_0$. W kroku indukcyjnym dzielimy kombinację przez $f_0$ i stosujemy $\Delta u(m)=u(m+1)-u(m)$. Pozostają funkcje $g_j=\Delta(f_j/f_0)$ dla $1\le j\le k$. Dla $1\le p\le k$ mamy dokładnie

$$
\det[g_j(m+i)]_{0\le i<p,\ 1\le j\le p}
=\frac{C_{p+1}(m)}{\prod_{i=0}^p f_0(m+i)}. \tag{2}
$$

Istotnie, dzielimy każdy wiersz przez jego pierwszy wpis, od dołu odejmujemy wiersz poprzedni i rozwijamy względem pierwszej kolumny. Zatem układ różnic spełnia założenia indukcji.

Jeśli iloraz miałby $k+1$ zmian znaku, wybieramy $k+2$ rosnących indeksów z naprzemiennymi niezerowymi wartościami. Na każdym z kolejnych rozłącznych odcinków kroków suma różnic ma znak wartości końcowej. Wybieramy po jednej różnicy tego znaku. Otrzymujemy co najmniej $k$ zmian znaku różnic, podczas gdy indukcja dopuszcza najwyżej $k-1$. Dzielenie przez $f_0$ zachowuje liczbę zmian znaku. To kończy dowód.

**Wersja na odcinku skończonym.** Wystarczy, by każdy $C_p$ miał stały ścisły znak dla tych $m$, dla których wszystkie indeksy $m,\ldots,m+p-1$ mieszczą się w odcinku. Dowód działa bez zmiany, gdyż po każdym różnicowaniu odcinek skraca się o jeden krok z prawej, a (2) potrzebuje dokładnie tych indeksów. Dla odcinka o długości co najwyżej $k+1$ wniosek jest natychmiastowy.

## 4. Od kolumn do wielomianu

Załóżmy 3. Dla $P(z)=\sum_{j=0}^k c_jz^j$ wybieramy $M=\max(k,1,R_1,\ldots,R_{k+1})$ i $f_j(m)=h_{m-j}$. Macierz $[h_{m+i-j}]$ jest transpozycją ostatniej macierzy w (1) dla $n=p,r=m$. Zatem

$$
C_p(m)=4^{pm}D(p,m)/\beta_0^p .
$$

Lemat daje dla $m\ge M$ najwyżej $k$ zmian znaku ciągu

$$
[z^m]P(z)H(z)=\sum_{j=0}^k c_jh_{m-j}.
$$

Początkowy odcinek jest skończony. Otrzymaliśmy 3 ⇒ 4. Wspólny próg jest potrzebny tylko dla pierwszych $k+1$ kolumn.

## 5. Od wielomianu do RH

Załóżmy, że RH jest fałszywa. Bieguny $H$ to liczby $-(\rho-1/2)^2$ z dodatnich wysokości, liczone z krotnościami. Zera na prostej dają dodatnie bieguny rzeczywiste, a zera poza nią dają bieguny nierzeczywiste. Korzystamy tu również ze standardowego faktu, że $\xi$ nie ma zer rzeczywistych.

Niech $M_*$ będzie najmniejszym modułem bieguna nierzeczywistego. Istnieje on dzięki dyskretności zbioru biegunów i regularności w zerze. Wypiszmy wszystkie rzeczywiste bieguny $a_1,\ldots,a_k$ o module **co najwyżej** $M_*$, z powtórzeniami według krotności. Połóżmy

$$
P_*(z)=\prod_{j=1}^k(1-z/a_j),\qquad G(z)=P_*(z)H(z).
$$

Dla $k=0$ iloczyn wynosi 1. Funkcja $G$ ma promień zbieżności $M_*$ w zerze, bo na okręgu pozostał co najmniej jeden nierzeczywisty biegun. Jest jednak holomorficzna w dodatnim punkcie $M_*$. To wyklucza warunek 4 na mocy następującego argumentu Pringsheima.

Gdyby współczynniki zmieniały znak tylko skończenie wiele razy, po ewentualnej zmianie globalnego znaku i odjęciu wielomianu pozostałby szereg $B(z)=\sum b_m z^m$ o $b_m\ge0$, z tym samym promieniem $M_*$ i regularnością w $M_*$. Dla każdego $j\ge0$ przez monotoniczne przejście $x\uparrow M_*$ dostajemy

$$
\frac{B^{(j)}(M_*)}{j!}
=\sum_{m\ge j}\binom mj b_m M_*^{m-j}.
$$

Wybierzmy $t>0$ wewnątrz promienia rozwinięcia w punkcie $M_*$. Nieujemność pozwala zamienić kolejność sumowania, więc

$$
\infty>\sum_{j\ge0}\frac{B^{(j)}(M_*)}{j!}t^j
=\sum_{m\ge0} b_m(M_*+t)^m .
$$

Jest to sprzeczne z promieniem zbieżności. Dowodzi to 4 ⇒ 1 i zamyka dowód równoważności punktów 1–4.

### 5.1. Kryterium wspólnych odcinków

Z punktu 3 wynika punkt 5. Dla ustalonego $m$ bierzemy $R=\max_{1\le n\le m}R_n$. Na odcinku zaczynającym się w $R$ możemy wtedy wybrać dowolną długość $L$.

Aby wykazać 5 ⇒ 1, ponownie załóżmy, że RH jest fałszywa. Użyjemy $M_*,k,P_*,G$ z §5. Potrzebujemy informacji, jak długo współczynniki $G$ mogą unikać zmiany znaku.

**Dominujące bieguny.** Na okręgu $|z|=M_*$ wszystkie bieguny $G$ są nierzeczywiste. Niech $d$ będzie największą z ich krotności, a $\alpha_1,\ldots,\alpha_q$ wszystkimi różnymi biegunami tej krotności na tym okręgu. Dla $g_r=[z^r]G(z)$ mamy

$$
M_*^r r^{1-d}g_r=U_r+o(1),\qquad
U_r=\sum_{\ell=1}^q c_\ell w_\ell^r,\qquad
w_\ell=M_*/\alpha_\ell. \tag{3}
$$

Po odjęciu wszystkich części głównych na tym okręgu pozostaje funkcja holomorficzna w większym kole. Jej współczynniki po normalizacji z (3) maleją wykładniczo. Składnik $b_\ell(1-z/\alpha_\ell)^{-d}$ wnosi współczynnik $b_\ell\binom{r+d-1}{d-1}\alpha_\ell^{-r}$, więc $c_\ell=b_\ell/(d-1)!\ne0$. Niższe potęgi biegunowe dają po normalizacji $o(1)$. Sprzężenia zapewniają rzeczywistość $U_r$. Liczby $w_\ell$ są różne, mają moduł 1 i żadna nie jest równa 1.

**Oba znaki w każdym dostatecznie późnym bloku ustalonej długości.** Piszmy $C=\sum_\ell|c_\ell|$, $S=\sum_\ell|c_\ell|^2>0$. Niech $\langle u\rangle_{a,B}$ oznacza średnią $u_r$ po $a\le r<a+B$. Ze wzoru na sumę geometryczną, jednostajnie względem $a$, dostajemy

$$
\begin{aligned}
|\langle U\rangle_{a,B}|
&\le \frac2B\sum_\ell\frac{|c_\ell|}{|1-w_\ell|},\\
|\langle U^2\rangle_{a,B}-S|
&\le \frac2B\sum_{\ell\ne h}
\frac{|c_\ell c_h|}{|1-w_\ell\overline{w_h}|}.
\end{aligned} \tag{4}
$$

W drugim wierszu rozwijamy $U_r^2=|U_r|^2$. Wybieramy jedno całkowite $B$ tak duże, aby prawe strony wynosiły odpowiednio najwyżej $S/(4C)$ i $S/2$. Ponieważ $|U_r|\le C$, mamy $|U_r|\ge U_r^2/C$. Zatem dla obu znaków

$$
\left\langle \frac{|U|\pm U}{2}\right\rangle_{a,B}
\ge \frac12\left(\frac{S}{2C}-\frac{S}{4C}\right)
=\frac{S}{8C}.
$$

W każdym bloku istnieją więc wartości $U_r\ge S/(8C)$ i $U_r\le-S/(8C)$. Wybierzmy $r_0\ge1$ tak, by dla $r\ge r_0$ moduł błędu w (3) był mniejszy niż $S/(16C)$. Czynnik normalizujący jest dodatni. Każdy blok długości $B$ rozpoczynający się od $a\ge r_0$ zawiera zatem oba ścisłe znaki $g_r$.

**Powrót do wyznaczników.** W punkcie 5 wybierzmy

$$
m=k+1,\qquad L=(r_0-1)+(k+1)B .
$$

Po odrzuceniu indeksów $r<r_0$ ze wspólnego odcinka pozostanie co najmniej $(k+1)B$ kolejnych rzędów. W pierwszych $k+1$ rozłącznych blokach długości $B$ mamy po jednej lub więcej zmianach znaku $g_r$, nawet po pominięciu zer. Z drugiej strony $g_r$ jest kombinacją $h_r,\ldots,h_{r-k}$ z §4 dla $P=P_*$. Dzięki ścisłym znakom w pierwszych $k+1$ kolumnach możemy na tym samym odcinku zastosować skończoną wersję lematu z §3. Daje ona najwyżej $k$ zmian znaku. Sprzeczność dowodzi 5 ⇒ 1 i kończy dowód równoważności punktów 1–5. Równoważność z punktami 6 i 7 wykazujemy w §8.

## 6. Co można wskazać na mapie D(n,r)

Jeżeli istnieje nierzeczywisty biegun, to wśród **pierwszych $k+1$ kolumn** co najmniej jedna przyjmuje obydwa ścisłe znaki nieskończenie często albo zawiera nieskończenie wiele dokładnych zer. Istotnie, już stabilizacja tych kolumn wystarczyłaby w §4 dla $P_*$. Wniosek nie identyfikuje konkretnej kolumny ani pierwszego ujemnego wyznacznika. Dla ciągu współczynników $P_*H$ sam §5 wymusza nieskończenie wiele zmian znaku nawet po pominięciu zer.

Z §5.1 wynika więcej. Gdyby RH była fałszywa, w **każdym** bloku $(k+1)B$ kolejnych rzędów od $r_0$ wzwyż wśród pierwszych $k+1$ kolumn wystąpiłoby dokładne zero lub zmiana znaku w obrębie jednej kolumny. Kolumna, w której to nastąpi, może zależeć od bloku.

W dowodzie wystarcza badanie wielomianów kasujących początkowe odcinki uporządkowanej listy dodatnich biegunów, z krotnościami i z pustym odcinkiem włącznie. Samo sprawdzenie wielomianów o ograniczonym stopniu daje informację tylko o biegunach, przed którymi i na których okręgu mieści się odpowiednio mało biegunów rzeczywistych.

## 7. Dlaczego lokalna nierówność Tody nie zamyka dowodu

Tożsamość Desnanota–Jacobiego daje przy $D(n,0)=1$

$$
D(n,r)^2-D(n,r-1)D(n,r+1)=D(n-1,r)D(n+1,r).
$$

Dodatniość prawej strony sama nie wymusza stabilizacji. Dla $u_r=\cos(r\pi/3)$ mamy $u_r^2-u_{r-1}u_{r+1}=3/4$, mimo nieskończenie wielu zmian znaku. Przykład dotyczy jednej nierówności i nie odtwarza całej tablicy momentów $\xi$.

## 8. Kryterium Tody dla jednego wspólnego rzędu

Piszmy $D_n(r)=D(n,r)$. Porównamy dwa warunki. W każdym z nich **dla każdego** całkowitego $m\ge1$ wybieramy **jeden** całkowity rząd $r\ge m$. W tym samym rzędzie dla wszystkich $1\le n\le m$ ma zachodzić odpowiednia nierówność

$$
\begin{aligned}
\text{(A)}\qquad r\,|D_{n-1}(r)D_{n+1}(r)|&<D_n(r)^2,\\
\text{(B)}\qquad m\,|D_{n-1}(r)D_{n+1}(r)|&<D_n(r)^2.
\end{aligned}
$$

Każdy z warunków wymaga wartości w kolumnach od $0$ do $m+1$. Ścisłość wyklucza zera w kolumnach $1,\ldots,m$ na wybranym rzędzie. Wystarcza jeden rząd, ponieważ kontrolujemy też względne rozmiary wyznaczników. Pokażemy RH ⇒ (A) ⇒ (B) ⇒ RH.

### 8.1. Odwrócenie osi i normalizacja

Niech $W_n(1/r)=D_n(r)$ i $y=1/r$, gdzie $r\ge2$. Ruch o jeden rząd odpowiada punktom $y_+=y/(1+y)$ i $y_-=y/(1-y)$. Tożsamość Desnanota–Jacobiego daje

$$
\boxed{W_n(y)^2-W_n(y_-)W_n(y_+)=W_{n-1}(y)W_{n+1}(y).} \tag{5}
$$

Odległości do sąsiadów wynoszą $y^2/(1\pm y)$. W fazie $\theta/y$ zmiana przy takim kroku jest dokładnie równa $\pm\theta$. Zastąpienie (5) rozwinięciem Taylora wymagającym regularności przy zerze zakładałoby z góry część tego, co chcemy udowodnić.

Po transpozycji ostatniej macierzy ze wzoru (1) dostajemy dla $n\ge1$

$$
T_n(r):=\frac{4^{nr}}{\beta_0^r}D_n(r)
=\det[h_{r+i-j}]_{0\le i,j<n},\qquad T_0(r)=1. \tag{6}
$$

Czynniki skalujące w (6) skracają się w równaniu Tody i w obu nierównościach. Z iloczynu w §2 mamy $H(z)=\prod_x(1-xz)^{-m_x}$, gdzie $x$ przebiega różne wartości $x_\rho$, a $m_x$ jest krotnością danej wartości.

### 8.2. Krotności i skala wyznacznika

Każdej **różnej** wartości $x$ o krotności $m_x$ przypiszmy $m_x$ par liczb

$$
(|x|,m_x-1),\ (|x|,m_x-3),\ \ldots,\ (|x|,1-m_x).
$$

Porządkujemy wszystkie pary malejąco najpierw według modułu, a przy równym module według drugiej liczby. Wynik zapisujemy jako $(b_i,s_i)$. Dla każdego ustalonego $n$ określamy

$$
\Lambda_n=\prod_{i=1}^n b_i,\quad d_n=\sum_{i=1}^n s_i,\quad
A_n(r)=\frac{T_n(r)}{\Lambda_n^r r^{d_n}},\qquad A_0(r)=1.
$$

Jedna wartość trzykrotna daje drugie współrzędne $2,0,-2$. Dwie różne wartości proste o tym samym module dają $0,0$. Ten szczegół pozwala odróżnić wielokrotne zero na prostej od pary poza nią.

**Lemat.** Dla każdego ustalonego $n$ ciąg $A_n(r)$ jest ograniczony i ma postać $U_n(r)+O_n(1/r)$, gdzie $U_n$ jest skończoną sumą wykładniczą o rzeczywistych częstotliwościach. Jeżeli pary na pozycjach $n,n+1$ są różne, $U_n$ jest ściśle dodatnią stałą. Wówczas od pewnego miejsca $D_n(r)>0$. Dowód podajemy w §§8.3–8.4.

### 8.3. Dowód lematu o skali

Ustalmy $n$. Zachowujemy wszystkie wartości $x$ o $|x|\ge b_n$. Jest ich skończenie wiele dzięki $\sum_\rho |x_\rho|<\infty$. Odejmując części główne $H$ i wybierając $\eta$ między kolejnym mniejszym modułem a $b_n$, dostajemy dla $l\to\infty$

$$
\begin{aligned}
h_l&=\sum_x x^l P_x(l)+O(\eta^l),\qquad c_x=\prod_{v\ne x}(1-v/x)^{-m_v},\\
P_x(l)&=\frac{c_x}{(m_x-1)!}l^{m_x-1}+\text{niższe potęgi}.
\end{aligned}
$$

Iloczyn obejmuje też pominięty ogon i jest niezerowy. Wzór wynika z rozwinięcia $(1-xz)^{-m_x}$. W (6) składnik $x$ macierzy jest równy $x^r V_x B_x W_x^{\mathsf T}$, gdzie dla $0\le p,q<m_x$ mamy

$$
(V_x)_{ip}=x^i i^p,\quad(W_x)_{jq}=x^{-j}(-j)^q,\quad
(B_x)_{pq}=\frac{P_x^{(p+q)}(r)}{p!\,q!}.
$$

Używamy $0^0=1$. Jest to dokładny wzór Taylora wielomianu w $r+i-j$.

**Które potęgi pozostają?**

W dwukrotnym rozwinięciu Cauchy’ego–Bineta wybieramy z każdego bloku po $k_x$ wierszy i kolumn, $\sum k_x=n$. W niezerowym składniku liczba wybranych wierszy i kolumn w każdym bloku musi się zgadzać, ponieważ środkowa macierz jest blokowo diagonalna. Człony z resztą są wykładniczo mniejsze od $\Lambda_n^r$ z dokładnością do wielomianu. Istotnie, resztę można dodać jako blok $I E I$ z wpisami $O(\eta^r)$. Każdy wybór z tego bloku zastępuje co najmniej jeden czynnik o module $\ge b_n$ przez $\eta<b_n$.

Minor $B_x$ ma stopień najwyżej $k_x(m_x-1)-\sum p-\sum q$. Maksimum $k_x(m_x-k_x)$ wymaga dwukrotnie indeksów $0,\ldots,k_x-1$. Dla $k=k_x\ge1$ współczynnik tej potęgi wynosi

$$
c_x^k\det\left[\frac1{p!\,q!\,(m_x-1-p-q)!}\right]_{p,q<k}
=\frac{(-1)^{k(k-1)/2}c_x^k}{\prod_{p=0}^{k-1}p!\,(m_x-1-p)!}.
$$

Odwrotność silni ujemnej oznacza zero. Po wyłączeniu czynników z wierszy i kolumn pozostaje Vandermonde w punktach $m_x-1-p$ zapisany w bazie silni opadających. Przy zwiększeniu liczby wybranych zmiennych z $k$ do $k+1$ stopień zmienia się o $m_x-1-2k$. Stąd reguła sortowania z §8.2 najpierw maksymalizuje moduł iloczynu, a potem stopień.

### 8.4. Współczynniki i równanie po zmianie skali

W każdym wyborze osiągającym oba maksima pozostaje czynnik fazowy $\exp(ir\sum_x k_x\arg x)$. Jego współczynnik, przed ewentualnym dodaniem innych wyborów o tej samej fazie, jest równy

$$
C(k)=
\prod_x\prod_{p=0}^{k_x-1}\frac{p!}{(m_x-1-p)!}
\prod_{x\ne v}(1-v/x)^{-k_x(m_v-k_v)}. \tag{7}
$$

Drugi iloczyn jest po parach uporządkowanych. Dla pominiętych wartości $k_v=0$. Aby to sprawdzić, w wyznaczniku z kolumn $V_x$ zastępujemy potęgi $i^p$ silniami opadającymi bez zmiany wyznacznika. Z różniczkowania zwykłego Vandermonde’a, równoważnie ze zlania węzłów, otrzymujemy czynniki

$$
\prod_x\left(x^{k_x(k_x-1)/2}\prod_{p=0}^{k_x-1}p!\right)
\quad\text{oraz}\quad
\prod_{x\prec v}(v-x)^{k_xk_v},
$$

gdzie $\prec$ jest wspólną kolejnością bloków. Dla $W_x$ występują węzły $1/x$ i dodatkowo znak $(-1)^{\sum_x k_x(k_x-1)/2}$. Znak skraca się z tym z §8.3, a $(v-x)(v^{-1}-x^{-1})=(1-v/x)(1-x/v)$. Po zebraniu potęg z $c_x$ otrzymujemy (7).

Jeżeli pary na pozycjach $n$ i $n+1$ są różne, wybór jest jedyny i zachowuje sprzężenia. Każde rzeczywiste $x$ jest dodatnie, bo $\Im\rho>0$ i $x=-(\rho-1/2)^{-2}$. Zatem czynnik fazowy wynosi 1. W (7) czynniki sprzężone mnożą się do dodatnich kwadratów modułu. Dla rzeczywistych $x,v$ z $x\ne v$, $k_x>0$ i $m_v>k_v$ mamy $x>v>0$. Stąd $C(k)>0$. Pozostałe stopnie dają $O_n(1/r)$, co kończy dowód lematu.

**Równanie po usunięciu skali.**

Niech $a_n(1/r)=A_n(r)$. Z (5) i (6) wynika dokładnie

$$
\begin{aligned}
a_n(y)^2 &-(1-y^2)^{d_n}a_n(y_-)a_n(y_+)\\
&=\left(\frac{b_{n+1}}{b_n}\right)^{1/y}
y^{s_n-s_{n+1}}a_{n-1}(y)a_{n+1}(y).
\end{aligned} \tag{8}
$$

Przy różnych modułach prawa strona zanika wykładniczo w $1/y$. Przy równych modułach i różnych drugich współrzędnych współczynnik zanika potęgowo. Przy remisie obu liczb współczynnik po prawej jest równy 1.

### 8.5. Dowód równoważności

Z definicji skali, dla każdego $n\ge1$ i $r\ge1$ z $D_n(r)\ne0$, bez założenia RH mamy

$$
\frac{|D_{n-1}(r)D_{n+1}(r)|}{D_n(r)^2}
=\left(\frac{b_{n+1}}{b_n}\right)^r
r^{s_{n+1}-s_n}
\frac{|A_{n-1}(r) A_{n+1}(r)|}{A_n(r)^2}.
\tag{9}
$$

**RH ⇒ (A).** Przy RH wszystkie $x$ są dodatnie. Każdy moduł odpowiada jednej wartości, a jej kolejne drugie współrzędne maleją o 2. Z lematu wynika $A_n(r)\to C_n>0$ dla każdego ustalonego $n$. Gdy $b_n=b_{n+1}$, czynnik potęgowy w (9) wynosi $r^{-2}$. Gdy $b_n>b_{n+1}$, czynnik wykładniczy tłumi każdą ustaloną potęgę $r$. W obu przypadkach dla dostatecznie dużego $r$ iloraz (9) jest ograniczony z góry przez $K_n/r^2$ z pewną stałą $K_n>0$. Dla każdego $m$ wystarczy wybrać $r\ge m$ powyżej wszystkich progów dla $n=1,\ldots,m$ oraz większe od wszystkich $K_1,\ldots,K_m$.

**(A) ⇒ (B).** Ten sam rząd działa, ponieważ $m\le r$.

**(B) ⇒ RH.** Gdyby RH była fałszywa, pewne $x,\bar x$ byłyby różne i miałyby te same moduły i krotności. W uporządkowanej liście wystąpiłaby maksymalna grupa identycznych par

$$
(b_{l+1},s_{l+1})=\cdots=(b_{l+q},s_{l+q}),\quad q\ge2.
$$

Na zewnętrznych cięciach $l$ oraz $l+q$ mamy dodatnie granice $A_l\to C_l>0$, $A_{l+q}\to C_{l+q}>0$, z $C_0=1$ w razie potrzeby. W środku wystarcza ograniczoność $A_j$.

Przyjmijmy (B) dla coraz większych $m\ge l+q-1$. Wybrane $r\ge m$ dążą do nieskończoności. Dla $l<j<l+q$ mamy $b_{j+1}/b_j=1$ i $s_{j+1}-s_j=0$, więc oba czynniki skali w (9) wynoszą 1. Wszystkie środkowe wyznaczniki są niezerowe z ostrej nierówności (B). Ponieważ $r$ jest wspólne, możemy pomnożyć $q-1$ nierówności
$m|A_{j-1}(r)A_{j+1}(r)|<|A_j(r)|^2$
i skrócić wspólne niezerowe czynniki. Zostaje

$$
\boxed{m^{q-1}|A_l(r)A_{l+q}(r)|<
|A_{l+1}(r) A_{l+q-1}(r)|.} \tag{10}
$$

Lewa strona dąży do nieskończoności, prawa jest ograniczona. Sprzeczność kończy dowód.

**Otwarte zadanie.** Udowodnić jeden z warunków 3–7 bez założenia RH. Dowód równoważności nie dostarcza tej przesłanki. Samo rozumowanie w §8 nie wymaga obliczeń przedziałowych ani założenia, że zera są proste lub mają różne odległości od środka.
