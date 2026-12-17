# Alfa XXVIII · koszt interpolacji całek i pochodnych

16 grudnia 2026 · [G07](STATUS.md) · [Zastosowanie](ALFA_XXVII.md) · [Testy](check_alfa_xxvii_xxix.py)

**Lemat XXVIII.1 do audytu.** Dla $F,L,r,n,D,J,b_j,I$ z [XXVII §2](ALFA_XXVII.md) istnieje $C$ zależne tylko od ustalonej funkcji takie, że dla wszystkich dostatecznie dużych $r$, $\sqrt r\le n<r$ i $0\le m\le r-n$ zachodzi

$$
e^{-Cr}\max_{-m\le j\le n}|u_j|
\le\left\|\sum_{j=-m}^n u_j b_j\right\|_I
\le e^{Cr}\max_{-m\le j\le n}|u_j| . \tag{28.1}
$$

Norma jest supremum modułu. Kluczowy jest wzrost wykładniczy w $r$. Koszt rzędu $\exp(Cr\log r)$ przekroczyłby zysk z wysokiej pochodnej w (27.7).

**Strategia.** Gdyby kombinacja o największym współczynniku równym 1 co do modułu była nadwykładniczo mała na odcinku, byłaby tak mała na każdym zwartym podzbiorze odpowiedniej dziedziny zespolonej. Po $m$ różniczkowaniach dostalibyśmy $Q(D)F$ z wielomianem $Q$ stopnia najwyżej $r$. Wykorzystamy całkę pomiędzy dwoma różnymi kierunkami zaniku funkcji $\exp(z^k)$. Dla każdego z $r+1$ zakresów parametru wykażemy, że można dobrać punkt, w którym sama transformata nie jest zbyt mała. Otrzymamy stąd sprzeczne oszacowania na $Q$.

## 1. Przeniesienie małości z odcinka

Niech $\Omega=\{z:\Re z^k<1\}$. Jest to otwarty zbiór gwiaździsty względem zera. Na każdym ustalonym zwartym podzbiorze mamy

$$
|F(z)|\le \exp(o(r)),
$$

bo $\Re z^k\le1-\epsilon$ z $\epsilon>0$, $L=\log(n/a)$ i $n\le r$. Po powiększeniu zbioru o mały stały promień $\rho$ w $\Omega$ osłona Cauchy'ego daje dla $0\le j\le r$

$$
|D^j F|\le \exp(o(r))j!/(r\rho)^j\le\exp(C_\rho r).
$$

Dla $1\le l\le r$ mamy najpierw

$$
|J^lF(0)|=\frac{r^l}{(l-1)!}\int_0^\infty x^{l-1}f(Tx)\,dx
\le\exp(Cr).
$$

Istotnie na $[0,2]$ wystarcza ograniczoność $f$ i $(2r)^l/l!\le e^{2r}$. Dla $x\ge2$ i dużego $r$ mamy $a e^{Lx^k}\ge4rx$ jednostajnie, bo $n\ge\sqrt r$, $k\ge2$ i $e^{Lx^k}/x$ rośnie. Wielomian z czynnikiem wykładniczym pochłania połowa zaniku. Pozostaje całka ograniczona przez całkę gamma z czynnikiem $e^{-2rx}$. Na dodatniej półosi $0<J^lF(x)\le J^lF(0)$.

Na ustalonym zbiorze zwartym w $\Omega$ używamy wzoru Taylora z resztą całkową po odcinku od zera. Wyrazy $b_{-l}^{(j)}(0)=r^j b_{-l+j}(0)$ dla $j<l$ kosztują po zsumowaniu najwyżej $\exp(Cr+r|z|)$, a reszta najwyżej $(r|z|)^l/l!$ razy supremum $|F|$ na odcinku. Wszystkie te odcinki leżą w jednym zwartym podzbiorze $\Omega$. To daje osłonę z prawej w (28.1) oraz $\sup_K|B|\le e^{C_Kr}$ dla $B=\sum u_j b_j$, $\max|u_j|=1$.

Przypuśćmy, że lewa nierówność zawodzi dla każdej stałej w dowolnie dużych rzędach. Na pewnym ciągu $r\to\infty$ z tym normowaniem $\|B\|_I^{1/r}\to0$. Wtedy

$$
\sup_K|B|^{1/r}\longrightarrow0
\qquad(K\Subset\Omega). \tag{28.2}
$$

Dla uzasadnienia wybieramy dysk z domknięciem w $\Omega$, którego średnica rzeczywista zawiera się w $I$. W górnym półdysku stosujemy zasadę maksimum do $r^{-1}\log|B|$ z harmoniczną majorantą o wartościach $r^{-1}\log\|B\|_I$ na średnicy i $C_K$ na łuku. Waga średnicy na każdym mniejszym dysku ściśle wewnątrz jest oddzielona od zera. W jednostkowym półdysku jest to $1-2\arg((1+z)/(1-z))/\pi$ po przeskalowaniu. Punkty końcowe nie zmieniają majoranty, co można też uzyskać przez dodanie dodatnich barier logarytmicznych z biegunami w końcach i wysłanie ich współczynnika do zera. Teraz twierdzenie o trzech okręgach przenosi wniosek wzdłuż skończonych łańcuchów dysków, gdyż na większym dysku mamy górną osłonę $e^{Cr}$. Skończone pokrycie daje (28.2).

Przez Cauchy'ego na nieco większym zbiorze (28.2) zachodzi również dla $D^m B$, bo $m!/(r\rho)^m\le e^{C_\rho r}$. Zatem dla

$$
Q(X)=\sum_{j=-m}^n u_j X^{j+m},\qquad \deg Q\le r,\qquad
\max_l |[X^l]Q|=1
$$

funkcja $Q(D)F$ jest nadwykładniczo mała na każdym takim $K$. Poniżej wszystkie argumenty dotyczą tego samego ciągu.

## 2. Dwa ramiona konturu i szereg wykładniczy

Przyjmijmy

$$
\alpha=\begin{cases}\pi/3& k=2,\\ \pi/k& k\ge3,\end{cases}
\qquad \beta=k/(k-1).
$$

W płaszczyźnie $z$ bierzemy drogę od $R e^{-i\alpha}$ do 0, potem do $R e^{i\alpha}$, oznaczoną przez $\Gamma_R$. Oba promienie są w $\Omega$ na całej długości, gdyż $\cos(k\alpha)<0$. Promień $R>1$ ustalimy później. Niech

$$
s=\zeta^{1/\beta},\qquad \zeta=u+iv,\quad 1\le u\le2,\quad |v|\le h,
$$

z potęgą od dodatniej półosi i małym stałym $h>0$ zależnym od $k$. Na całym sektorze $|\arg z|\le\alpha$ mamy $\Re(sz)\ge c_0 |z|$. Na obu promieniach zachodzi $\Re z^k\le-c_0|z|^k$ po ewentualnym zmniejszeniu $c_0$.

Całkujemy przez części na $\Gamma_R$ z wagą $e^{-rs z}$. Dla każdego ustalonego $R$ lewa strona poniżej jest $O_{R,A}(e^{-Ar})$ dla każdego stałego $A>0$ przez (28.2). Prawa strona jest równa

$$
\int_{\Gamma_R} e^{-rs z} Q(D)F(z)\,dz
=Q(s)\int_{\Gamma_R}e^{-rs z}F(z)\,dz
+O\left(\exp(C_0 r-c_0 r R+o_R(r))\right). \tag{28.3}
$$

Istotna jest niezależność $C_0$ od wystarczająco dużego $R$. W punkcie 0 wyrazy brzegowe obu ramion znoszą się. Przy każdym końcu dysk promienia 1 leży w $\Re z^k<0$ dla wszystkich wystarczająco dużych $R$. Tam $|F|\le\exp(O_R(L+1))$, więc $|D^j F|\le\exp(o_R(r))$ dla $j\le r$ z Cauchy'ego. Pozostałe czynniki po częściach to $1/r$ i potęgi $s$ do rzędu $r$ w co najwyżej $r(r+1)$ wyrazach. To uzasadnia (28.3) ze wskazaną niezależnością. Symbol $o_R(r)$ dotyczy granicy przy ustalonym $R$.

Rozwijamy $P(Y)e^{-aY}=\sum_{l\ge0}d_lY^l$. Przy $P(Y)=\sum_{j=0}^N p_jY^j$ mamy

$$
d_l=\frac{(-a)^l}{l!}\sum_{j=0}^N p_j(-a)^{-j} l^{\underline j},
\qquad |d_l|\asymp \frac{a^l}{l!}l^N\quad(l\to\infty).
$$

Iloczyn opadający jest zerem dla $j>l$. Suma po $j$ jest niezerowym wielomianem stopnia $N$, stąd dolna osłona obowiązuje dla wszystkich dostatecznie dużych $l$. Piszemy $F(z)=\sum_l d_l\exp((l+\nu)Lz^k)$. Dla skończonej liczby $l+\nu\le0$ zastępujemy w całce $\Gamma_R$ łukiem $R e^{it}$, $-\alpha\le t\le\alpha$. Funkcje są całkowite, a koszt tych wyrazów na łuku wynosi $O_R(\exp(-c_0rR+O_R(L)))$. W szczególności ujemne $\nu$ nie wymagają zbieżności tamtych całek na nieskończonej drodze.

Dla $l+\nu>0$ można przedłużyć oba promienie do nieskończoności z łącznym błędem $O(e^{-c_0 rR})$, gdyż $\sum|d_l|<\infty$. Otrzymujemy

$$
\begin{aligned}
\int_{\Gamma_R}e^{-rs z}F(z)\,dz
&=\mathcal T(s)+O_R(\exp(-c_0 rR+o_R(r))),\\
\mathcal T(s)&=\sum_{l+\nu>0} d_l I_l(s),\\
I_l(s)&=\int_{\Gamma_\infty}
      \exp((l+\nu)L z^k-rs z)\,dz .
\end{aligned} \tag{28.4}
$$

Sumowanie i całkowanie są dozwolone przez osłonę $e^{-c_0 r|z|}\sum|d_l|$. W szczególności $|I_l(s)|\le 2/(c_0 r)$ bez ograniczenia na $l$.

## 3. Jednostajna całka dla jednego wykładnika

Połóżmy

$$
\rho_l=\left(\frac{r}{k(l+\nu)L}\right)^{1/(k-1)},\qquad
\omega_l=\frac{k-1}{k}r\rho_l,\qquad
A_k(s)=i\sqrt{\frac{2\pi}{k-1}}\ s^{1/(k-1)}\zeta^{-1/2}.
$$

Dla każdego ustalonego $M>0$ i $0<l+\nu$, $l\le M r/L$ zachodzi

$$
I_l(s)=A_k(s)\sqrt{\rho_l/r}\,e^{-\omega_l\zeta}
\left(1+O_M((r\rho_l)^{-1})\right) . \tag{28.5}
$$

Ważna jest jednostajność również po $v$ w małym **stałym** przedziale. Dla $k=2$ mamy dokładnie $I_l=i\sqrt{\pi/((l+\nu)L)}\exp(-r^2s^2/(4(l+\nu)L))$, co zgadza się z (28.5).

**Dowód.** Podstawiamy $z=\rho_l s^{1/(k-1)}w$. Faza staje się $r\rho_l\zeta\,\psi(w)$ dla $\psi(w)=w^k/k-w$. Obracamy ramiona w płaszczyźnie $w$ do kątów $\pm\alpha$. Na łączących łukach w nieskończoności $\Re(\zeta w^k)<-c |w|^k$ dla małego $h$, więc znikają. Dla $k\ge3$ zastępujemy środek drogi pionem $w=1+iy$ dla $|y|\le\tan\alpha$, zachowując po obu stronach dalsze promienie. Na pionie przy $y>0$ pochodna $\Re\psi(1+iy)$ to $-\Im(1+iy)^{k-1}<0$, ponieważ $(k-1)\alpha<\pi$. Dla $y<0$ stosujemy odbicie. Na górnym promieniu przy $w=t e^{i\alpha}$ część rzeczywista to $-t^k/k-t\cos\alpha$, ściśle malejąca. Dolny promień daje tę samą wartość.

Zatem przy rzeczywistym $\zeta>0$ jest jedno ścisłe maksimum w 1. W jego otoczeniu mamy $\psi(1+iy)=\psi(1)-(k-1)y^2/2+O(|y|^3)$. Na stałym krótkim odcinku ubytek w $\Re(\zeta\psi)$ względem wartości w 1 wynosi co najmniej $c y^2$ również po dopuszczeniu $|v|\le h$. Na reszcie zapewniają go zwartość i ujemny wyraz wiodący w nieskończoności, po zmniejszeniu $h$. Dla $k=2$ wystarczy przesunąć drogę na pion przez 1, zamykając ją w sektorach zaniku kwadratowego.

Na pionie $dw=i\,dy$. Piszmy $N_l=r\rho_l\gtrsim_M r$. W oknie $|y|\le N_l^{-2/5}$ rozwijamy wykładnik po wyłączeniu Gaussa. Człon liniowy w poprawce sześciennej jest nieparzysty i całkuje się do zera. Pozostały błąd ogranicza $C(N_l |y|^4+N_l^2|y|^6)$ razy moduł Gaussa. Całka z błędu kosztuje $O(N_l^{-3/2})$, a wartość główna ma moduł porównywalny z $N_l^{-1/2}$ po wyjęciu wykładnika w 1. Reszta drogi jest względnie wykładniczo mała w $N_l^{1/5}$. Odtworzenie skali i orientacji daje (28.5).

## 4. Jak zapobiec skasowaniu sumy

Dla każdego $u\in[1,2]$ wykażemy istnienie $v\in[-h,h]$ z

$$
|\mathcal T((u+iv)^{1/\beta})|\ge e^{-C_1r} . \tag{28.6}
$$

Stała będzie niezależna od $R$. Sam największy wyraz nie gwarantuje takiej osłony, gdyż $d_l$ zmieniają znak.

Zatrzymajmy $l\le M r/L$ i oznaczmy $a_l=d_l\sqrt{\rho_l/r}\exp(-\omega_l u)$ dla $l+\nu>0$. Przy $l=\lfloor r/L\rfloor$ mamy $\rho_l\asymp1$, $\omega_l=O(r)$, $\log l=O(L)$. Wobec osłony $d_l$ z §2 dostajemy $|a_l|\ge\exp(-C_2r)$ z $C_2$ niezależnym od $M\ge2$ i od $u$. Dalej ustalamy $M$ na tyle duże, by

$$
\sum_{l>Mr/L}|d_l|\le e^{-(C_2+2)r}.
$$

Rzeczywiście $\log |d_l|\le-l\log l+O(l+\log(l+1))$, a $\log(r/L)\ge L/2$ od pewnego miejsca, bo $\sqrt r\le n<r$. Dalsze moduły maleją co najmniej geometrycznie. Na podstawie (28.4) wkład odrzucony jest zatem zaniedbywalny.

Niech $l_*$ maksymalizuje $|a_l|$ na zachowanym zakresie. Z (28.5) i oddzielenia $A_k$ od zera

$$
\frac{\mathcal T(s)}{A_k(s)}
=\sum_l a_l e^{-i\omega_l v}+O_M(|a_{l_*}|/L)+O(e^{-(C_2+2)r}).
$$

Koszt pierwszego błędu wynika z $O_M(r/L)$ wyrazów i względnej osłony $O_M(1/r)$ dla każdego z nich. Dla rzeczywistej zmiennej $l$ pochodna $\omega_l$ ma moduł $r\rho_l/(k(l+\nu))$. Jest on co najmniej $c_M L$ na zachowanym zakresie, więc

$$
|\omega_l-\omega_{l_*}|\ge c_M L |l-l_*| .
$$

Mnożymy iloraz przez $e^{i\omega_{l_*}v}$ i uśredniamy z nieujemną wagą $h^{-1}(1-|v|/h)$ na $[-h,h]$, o całce 1. Średnia $e^{i t v}$ ma wartość $(\sin(th/2)/(th/2))^2$ z wartością 1 dla $t=0$. Wkład pozostałych częstotliwości ma więc moduł najwyżej

$$
\frac{C_M |a_{l_*}|}{h^2 L^2}\sum_{j\ge1}j^{-2}.
$$

Moduł średniej wynosi co najmniej $|a_{l_*}|/2$ dla dużego $r$. W pewnym punkcie moduł samego ilorazu osiąga przynajmniej tyle. To dowodzi (28.6), nawet gdy dla rzeczywistego $s$ występuje niemal dokładne kasowanie.

## 5. Powrót do współczynników

Wybieramy $u_j=1+j/r$, $0\le j\le r$ (tutaj są to współrzędne punktów, nie współczynniki z §1). Dla każdego $u_j$ bierzemy $v_j$ z (28.6), $s_j=(u_j+i v_j)^{1/\beta}$. Punkty mają wspólne ograniczenie $|s_j|\le S$ oraz

$$
|s_j-s_l|\ge c_1 |j-l|/r.
$$

Wynika to z ograniczonej pochodnej $s^\beta$ na wypukłej otoczce małego sektora zawierającego te punkty. Interpolacja Lagrange'a dla stopnia $\le r$ daje

$$
\max_i |[X^i]Q|
\le \max_j |Q(s_j)|\,(1+S)^r (r/c_1)^r
 \sum_{j=0}^r\frac{1}{j!(r-j)!}
\le e^{C_3 r}\max_j |Q(s_j)|. \tag{28.7}
$$

W liczniku stosujemy sumę modułów współczynników iloczynu, a w mianowniku wszystkie odstępy. Stała $C_3$ nie zależy od $R$.

Teraz wybieramy **jedno** dostatecznie duże $R$ tak, by $c_0 R>C_0+C_1+C_3+5$, zwiększając $C_0$ do nieujemnej liczby w razie potrzeby. Przez (28.4) i (28.6) całka z $F$ w (28.3) ma moduł co najmniej $\tfrac12 e^{-C_1r}$ w każdym $s_j$ dla dużego $r$. Po lewej w (28.3) wybieramy $A>C_1+C_3+5$. Dostajemy $\max_j |Q(s_j)|\le e^{-(C_3+1)r}$. Z (28.7) wszystkie współczynniki mają moduł mniejszy od 1, wbrew normowaniu. Dowodzi to (28.1).

**Rola wykładnika $k$.** Wspólne ramiona z $\Re z^k<0$ oraz $\Re(sz)>0$ pozwalają oddzielić wkład siodła od końców obcięcia. Dla $k=1$ konstrukcja dwóch ramion otaczających dodatnią półoś z tymi warunkami nie działa. Samo zastosowanie Cauchy'ego do pochodnych dawałoby tylko prawą nierówność (28.1). W dowodzie nie korzystamy z RH ani z regularności znakowej żadnego modelu odniesienia.
