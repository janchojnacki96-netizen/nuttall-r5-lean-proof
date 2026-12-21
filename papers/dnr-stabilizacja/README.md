# Stabilizacja znaku w kolumnach D(n,r) a hipoteza Riemanna

Projekt „Zrozumienie” · 21 grudnia 2026 · Nota do niezależnego audytu

**Wynik.** W kryterium wyznacznikowym wystarczy wymagać, aby dla każdego ustalonego $n$ znaki wyznaczników od pewnego rzędu były ściśle dodatnie albo od pewnego rzędu ściśle ujemne. Próg i wybór znaku mogą zależeć od $n$. Poniżej dowodzimy równoważności tego warunku z RH. Bezwarunkowe wykazanie stabilizacji pozostaje otwarte.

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

W punkcie 3 zera na końcowym odcinku są wykluczone. W punkcie 4 są dozwolone. Dla $n=0$ zawsze mamy $D(0,r)=\beta_0^r$.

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

Jest to sprzeczne z promieniem zbieżności. Dowodzi to 4 ⇒ 1 i kończy dowód twierdzenia.

## 6. Co można wskazać na mapie D(n,r)

Jeżeli istnieje nierzeczywisty biegun, to wśród **pierwszych $k+1$ kolumn** co najmniej jedna przyjmuje obydwa ścisłe znaki nieskończenie często albo zawiera nieskończenie wiele dokładnych zer. Istotnie, już stabilizacja tych kolumn wystarczyłaby w §4 dla $P_*$. Wniosek nie identyfikuje konkretnej kolumny ani pierwszego ujemnego wyznacznika. Dla ciągu współczynników $P_*H$ sam §5 wymusza nieskończenie wiele zmian znaku nawet po pominięciu zer.

W dowodzie wystarcza badanie wielomianów kasujących początkowe odcinki uporządkowanej listy dodatnich biegunów, z krotnościami i z pustym odcinkiem włącznie. Samo sprawdzenie wielomianów o ograniczonym stopniu daje informację tylko o biegunach, przed którymi i na których okręgu mieści się odpowiednio mało biegunów rzeczywistych.

## 7. Dlaczego lokalna nierówność Tody nie zamyka dowodu

Tożsamość Desnanota–Jacobiego daje przy $D(n,0)=1$

$$
D(n,r)^2-D(n,r-1)D(n,r+1)=D(n-1,r)D(n+1,r).
$$

Dodatniość prawej strony sama nie wymusza stabilizacji. Dla $u_r=\cos(r\pi/3)$ mamy $u_r^2-u_{r-1}u_{r+1}=3/4$, mimo nieskończenie wielu zmian znaku. Przykład dotyczy jednej nierówności i nie odtwarza całej tablicy momentów $\xi$.

**Otwarte zadanie.** Wyprowadzić punkt 3 lub 4 bez założenia RH. Dowód równoważności nie dostarcza tej przesłanki. Nie wymaga obliczeń przedziałowych ani hipotez o prostocie zer lub rozdzieleniu ich modułów.
