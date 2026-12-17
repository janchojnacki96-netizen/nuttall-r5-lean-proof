# Alfa CXIII · pięć pochodnych przy przecięciu progów

17 grudnia 2026 · [Punkty 4 i 7](STATUS.md#kolejnosc) · [Trzy okna](ALFA_XLVII.md) · [Pas błędu](ALFA_L.md) · [Kryterium](ALFA_CXIV.md)

**Projekt lematu.** Przyjmujemy rodzinę XLVII.1, (50.1) oraz $|m-X_J(r,k)|\le A_0$, $p=r-l$, $0\le l\le L_0$, dla dowolnych stałych ograniczeń. Wszystkie dane w (36.1), (47.5) ustalamy przy $\theta=0$, w tym $e=\varepsilon(q,0)$, $q=m/2$ i $T_0$. Używamy nowej zmiennej czasu
$$
 v=q t/T_0,\qquad 0\le v\le D/e
$$
przy dowolnym stałym $D>0$. Jest to inna zmienna niż $v$ w (50.6). Mnożymy dokładne wagi momentów $M$ i $M^\circ$ z XLVII przy zerze przez $e^{-v w}$ na ich własnych drogach. Otrzymane macierze oznaczamy $M(v)$ i $M^\circ(v)$. Dla ilorazu $\mathcal F(v)=\det M(v)/\det M^\circ(v)$ zachodzi przy pewnym $\alpha>0$
$$
\begin{aligned}
 \mathcal F(v)&=A_1(v)+\lambda e^{-\tau v} A_2(v)+E(v),\\
 A_1(v)&=Q(z e^{-\zeta v}),\qquad A_2(v)=Q(t_+^2 z e^{-\zeta v}),\\
 \lambda&=(-1)^p\sigma Z(p,q),\qquad
 \zeta=T(w_+),\quad\tau=T(u_*),\\
 &\max_{0\le j\le5}\sup_{0\le v\le D/e}|E^{(j)}(v)|\le q^{-\alpha}.
\end{aligned}\tag{113.1}
$$
Tutaj $T(w)=\sqrt{(w-a)^2+b^2}\sim w$ z cięciem po $K$ i $Q(z)=1+2\Re z+(1-\beta_s^2)|z|^2$. Wartości $z,t_+,\beta_s$ zachowują pełną dokładność modeli XLVII, $Z$ pochodzi z (38.4). Z (50.5), XVIII §3 i (38.2)
$$
 \begin{gathered}
 |z|=1+O(e),\quad t_+^2=1+O(e),\quad \beta_s=O(e),
 \quad |\lambda|\le(\log q)^C,\\
 \zeta=2iB e+O(e^2),\quad B=\log(a_J/a_1)>0,\qquad
 \tau\sim1/s,\quad s=1-p/q\sim e/\log(1/e).
 \end{gathered}\tag{113.2}
$$
W szczególności $\tau$ jest dodatnie. Wzór na $\zeta$ używa $T(A+i\xi^2)=i\xi\sqrt{2b+\xi^2}$ dla $\xi=B e+O(e^2)$, $b=2+O(e)$. Iloraz jest rzeczywisty i ma znak $T_{p,m}(t)$, także w zerze.

## 1. Przesunięcie dokładnej macierzy

W odwrotnej transformacie z XXXVI §1 czynnik $\exp(qwx-vw)$ daje potęgę dodatniej części $x-v/q$. Dla momentu o indeksie $i+j$ jest to $(x-v/q)_+^{m-1-i-j}$ z tymi samymi dodatnimi czynnikami co przy zerze. Zatem po uwzględnieniu znaku $(-1)^{p(p-1)/2}$ otrzymujemy właściwy test w fizycznym czasie $t$. Mamy $m-2p=2qs\to\infty$, co daje na pionie zbieżność bezwzględną również po pięciu pochodnych.

Wszystkie deformacje z XXXVII i XLI wykonujemy przy parametrach z zera. Występujący po obu stronach odejmowania na tej samej drodze czynnik jest identyczny. Zostaje dokładnie miara perturbacji z zerowego czasu pomnożona przez $e^{-v w}$. W szczególności skok nie wymaga przesuwania końca całki. Na półprostych w prawej półpłaszczyźnie dla rzeczywistego $v\ge0$ czynnik ma moduł najwyżej 1. Różniczkowanie wprowadza co najwyżej $|w|^5$. Na pionach stosujemy wykładnicze ogony XXXVI §4 i XLI §2, na promieniach XXXVII §§3–4 spadek liniowy w promieniu z czynnikiem co najmniej stała razy $q e^2$, na rzeczywistym ogonie skoku za $2u_*$ nierówność $uD_0'\le-cs$ z XXXVIII §1. Łączniki w nieskończoności nadal znikają. Stąd poza trzema oknami każda z tych wariacji jest $O_N(q^{-N})$ dla dowolnego stałego $N$. Na zbiorach ograniczonych wystarcza też pomnożenie przez ustaloną potęgę $q$.

## 2. Kontrola modelu odniesienia do czasu rzędu log q

Stosujemy [XX.2](ALFA_XX.md) i [XXIII](ALFA_XXIII.md) z $d_0=(\log q)^{-8}$, $\rho=(\log q)^{-10}$. Ważna jest zmiana osłony w porównaniu z [LXIX](ALFA_LXIX.md), gdzie dopuszczono krótszy czas. Na **skończonej** drodze odniesienia wolno wziąć zespolone $v$ w odległości do 1 od rozpatrywanego odcinka. Nie przenosimy tego rozszerzenia na nieograniczone drogi perturbacji.

Niech $f^\circ$ oznacza dokładną amplitudę odniesienia z (36.8), $f_v=f^\circ e^{-v w}$. Przez (69.1)
$$
 D_v=D[f^\circ]\exp(-v(w-T(w))/2).
$$
W macierzy błędu XX §3 stosujemy stałe sprzężenie $R\mapsto D_v(\infty)^{-\sigma_3}R D_v(\infty)^{\sigma_3}$, gdzie $\sigma_3=\operatorname{diag}(1,-1)$. Przy skokach modelu zewnętrznego zostaje $N_0D_v^{-\sigma_3}$ z macierzą hiperboliczną $N_0$ z XX. Na brzegach dysków Airy'ego w (20.4) sprzężenia błędu są przez $N_0D_v^{-\sigma_3} f_v^{\sigma_3/2}$ i odwrotność. Występuje tylko
$$
 f_v^{1/2}/D_v=(f^\circ)^{1/2}D[f^\circ]^{-1}\exp(-v T/2).
$$
Tutaj $|T|=O(\sqrt\rho)$, więc ostatni czynnik i odwrotność są ograniczone. Osłona skoku pozostaje $O_{\log}(q^{-1})$. Na pozostałych częściach soczewki i wyjść koszt $q^{O(1)}$ jest pochłonięty przez $\exp(-c q\chi\rho^{3/2})$ z $\chi\gtrsim1/\log q$ i silniejsze osłony XXIII. Odbicie w dolnej karcie używa parametru $\bar v$ jak w LXIX §2. Z niezmienionej normy Cauchy'ego i argumentu dla wiersza z zerem w nieskończoności dostajemy odwracalność $M^\circ(v)$, a dla sprzężonej macierzy tę samą osłonę błędu w $L^2$ co w (69.3). Stała diagonalna jest odwracalna dla każdego parametru. Przy rzeczywistym $v$ wyznacznik odniesienia pozostaje rzeczywisty i ma znak z XLVII §1 w zerze.

W pierwszej kolumnie po zdjęciu lewej stałej i pomnożeniu przez $D_v(w)$ przybliżamy więc $N_0(w)e_1$. Na wyjściu sprzężony skok błędu pomniejszony o identyczność zeruje dokładnie $N_0(w)e_1$, bo pominięty prawy czynnik na tej kolumnie był skalarem. W (23.3) odejmujemy zatem wartości tej właśnie kolumny w dwóch punktach. Koszt jej pochodnej w odległości $\ge d_0/2$ od $K$ jest wielomianowy w $\log q$. Argument działa na przedłużeniach wyjść. Przy przekątnej bierzemy pochodną ilorazu jak w XXIII §4. Lewa stała ma wyznacznik 1. Przez $D[f^\circ]/\mathcal D=1+O_{\log}(q^{-1/5})$ dostajemy dla znormalizowanego jądra (36.9)
$$
 e^{-v(w+z')/2}K_{q,v}(w,z')
 = e^{-v(T(w)+T(z'))/2}
 \left(K_*(w,z')+O_{\log}(q^{-1/5})\right).\tag{113.3}
$$
Błąd **w nawiasie** zachowuje osłonę po pięciu pochodnych po $v$ przez wzór Cauchy'ego. Wszystkie jądra w nawiasie używają tylko skończonej drogi. Pochodne przestrzenne na mniejszych dyskach kosztują potęgi $\log q$.

## 3. Powrót do trzech okien

W szeregu Fredholma rozkładamy czynnik $e^{-vw}$ po połowie na wiersz i kolumnę, stosując (113.3) przy rzeczywistym $v$. W oknach zespolonych $\Re T=O(e^2)$ z (113.2) i średnic okien, w rzeczywistym $\Re T>0$. Wykładniki mają moduły ograniczone. Ich pochodne przestrzenne i czasowe kosztują tam najwyżej potęgi $\log q$. Poza oknami $\Re T\ge -C$ na używanych drogach przez ograniczenie $w-T$ i dolną granicę $\Re w$. Koszt otrzymuje się osobno na każdy punkt zewnętrzny, najwyżej $q^{O(1)}(1+|w|)^5$, co pochłania §1.

W rozwinięciu z XLVII §2 odejmujemy wiersze z tego samego okna przed różniczkowaniem. Pochodne tych różnic zachowują czynnik $O_{\log}(q^{-2/5})$, a rozdzielenie co najwyżej pięciu pochodnych w wyrazie rzędu $n$ kosztuje dodatkowo $O((1+n)^5)$ w szeregu geometrycznym. Pozostają trzy punkty jak w (47.5), z iloczynami diagonalnymi $z e^{-v\zeta}$, jego sprzężeniem i $\lambda e^{-v\tau}$. Błędy mas w zerze mnożymy przez te same wykładniki i potęgi ich parametrów, co pozwala zmniejszyć $\alpha$. Dopełnienie Schura z XLVII daje (113.1). Pochodne w $v=0$ są prawostronne.

Ten krok wymaga osłon konturowych XLVII, w szczególności XX.2 i XXIII. Samo oszacowanie wartości w (47.5) bez kontroli pochodnych nie uzasadnia [liczenia punktów krytycznych](ALFA_CXIV.md).
