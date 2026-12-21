# Stabilizacja znaku w kolumnach D(n,r) a hipoteza Riemanna

Projekt „Zrozumienie” · 21 grudnia 2026 · Nota do niezależnego audytu

**Wynik.** W kryterium wyznacznikowym wystarczy wymagać, aby dla każdego ustalonego $n$ znaki wyznaczników od pewnego rzędu były ściśle dodatnie albo od pewnego rzędu ściśle ujemne. Próg i wybór znaku mogą zależeć od $n$. Wystarczą nawet dowolnie długie wspólne odcinki stałego ścisłego znaku dla każdej skończonej liczby początkowych kolumn. Oba warunki są równoważne RH. Bezwarunkowe wykazanie stabilizacji pozostaje otwarte.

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

$
M_*^r r^{1-d}g_r=U_r+o(1),\qquad
U_r=\sum_{\ell=1}^q c_\ell w_\ell^r,\qquad
w_\ell=M_*/\alpha_\ell. \tag{3}
$

Po odjęciu wszystkich części głównych na tym okręgu pozostaje funkcja holomorficzna w większym kole. Jej współczynniki po normalizacji z (3) maleją wykładniczo. Składnik $b_\ell(1-z/\alpha_\ell)^{-d}$ wnosi współczynnik $b_\ell\binom{r+d-1}{d-1}\alpha_\ell^{-r}$, więc $c_\ell=b_\ell/(d-1)!\ne0$. Niższe potęgi biegunowe dają po normalizacji $o(1)$. Sprzężenia zapewniają rzeczywistość $U_r$. Liczby $w_\ell$ są różne, mają moduł 1 i żadna nie jest równa 1.

**Oba znaki w każdym dostatecznie późnym bloku ustalonej długości.** Piszmy $C=\sum_\ell|c_\ell|$, $S=\sum_\ell|c_\ell|^2>0$. Niech $\langle u\rangle_{a,B}$ oznacza średnią $u_r$ po $a\le r<a+B$. Ze wzoru na sumę geometryczną, jednostajnie względem $a$, dostajemy

$
\begin{aligned}
|\langle U\rangle_{a,B}|
&\le \frac2B\sum_\ell\frac{|c_\ell|}{|1-w_\ell|},\\
|\langle U^2\rangle_{a,B}-S|
&\le \frac2B\sum_{\ell\ne h}
\frac{|c_\ell c_h|}{|1-w_\ell\overline{w_h}|}.
\end{aligned} \tag{4}
$

W drugim wierszu rozwijamy $U_r^2=|U_r|^2$. Wybieramy jedno całkowite $B$ tak duże, aby prawe strony wynosiły odpowiednio najwyżej $S/(4C)$ i $S/2$. Ponieważ $|U_r|\le C$, mamy $|U_r|\ge U_r^2/C$. Zatem dla obu znaków

$
\left\langle \frac{|U|\pm U}{2}\right\rangle_{a,B}
\ge \frac12\left(\frac{S}{2C}-\frac{S}{4C}\right)
=\frac{S}{8C}.
$

W każdym bloku istnieją więc wartości $U_r\ge S/(8C)$ i $U_r\le-S/(8C)$. Wybierzmy $r_0\ge1$ tak, by dla $r\ge r_0$ moduł błędu w (3) był mniejszy niż $S/(16C)$. Czynnik normalizujący jest dodatni. Każdy blok długości $B$ rozpoczynający się od $a\ge r_0$ zawiera zatem oba ścisłe znaki $g_r$.

**Powrót do wyznaczników.** W punkcie 5 wybierzmy

$
m=k+1,\qquad L=(r_0-1)+(k+1)B .
$

Po odrzuceniu indeksów $r<r_0$ ze wspólnego odcinka pozostanie co najmniej $(k+1)B$ kolejnych rzędów. W pierwszych $k+1$ rozłącznych blokach długości $B$ mamy po jednej lub więcej zmianach znaku $g_r$, nawet po pominięciu zer. Z drugiej strony $g_r$ jest kombinacją $h_r,\ldots,h_{r-k}$ z §4 dla $P=P_*$. Dzięki ścisłym znakom w pierwszych $k+1$ kolumnach możemy na tym samym odcinku zastosować skończoną wersję lematu z §3. Daje ona najwyżej $k$ zmian znaku. Sprzeczność dowodzi 5 ⇒ 1 i kończy dowód twierdzenia.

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

**Otwarte zadanie.** Udowodnić jeden z warunków 3–5 bez założenia RH. Dowód równoważności nie dostarcza tej przesłanki. Nie wymaga obliczeń przedziałowych ani hipotez o prostocie zer lub rozdzieleniu ich modułów.
