# Alfa XCIX · stały podział dla rzadkich szeregów i kryterium istnienia granicy

17 grudnia 2026 · [Punkty 2, 4 i 5](STATUS.md#kolejnosc) · [Dane](ALFA_XCI.md) · [Minimum](ALFA_XCIII.md) · [Następna skala](ALFA_C.md)

**Wynik.** W klasie (91.5) można określić koszt każdej grupy raz, bez znajomości rzędu $r$. Ponadto w obu klasach XCIII samo kryterium istnienia granicy $E_r$ da się sformułować bez zakładania (35.2). Dowody o grupach i potęgach w zerze w §§1–2 są niezależne od analizy macierzowej. W §3 korzystamy z projektu (93.1).

## 1. Podział niezależny od rzędu

Przy (91.5) uporządkujmy po usunięciu zer liczby $v_j=\log(a_j/a_1)>0$ dalszych wag. Ustalmy dowolne $0<\alpha<1$. Kończymy grupę po $v_j$, jeżeli
$$
 v_{j+1}-v_j\ge e^{-\alpha v_j}.
\tag{99.1}
$$
Są to grupy skończone. Istotnie od początkowej pozycji $u$ do $u+1$ jest $e^{o(u)}$ wag. Wewnątrz nieprzerwanej grupy każdy krok, również ewentualny ostatni przekraczający $u+1$, jest mniejszy od $e^{-\alpha u}$. Dla dużego $u$ suma wynosi co najwyżej $\exp(-\alpha u+o(u))<1$. Argument można rozpocząć też od dowolnego dostatecznie późnego wyrazu jednej hipotetycznej nieskończonej grupy. Otrzymujemy zatem
$$
 w_n\le \exp(-\alpha u_n+o(u_n)),\qquad \log N_n=o(u_n).
$$
Dla każdej grupy z początkiem $u_n$ obliczamy $D_n$ z (78.2), bez znaku narzuconego na współczynniki. Nazwijmy $M(r)$ wynik (77.5) na tych stałych danych.

Przy $v_j\le\log r$ prawa strona (99.1) jest co najmniej $r^{-\alpha}>1/r$. Na każdym zwartym zakresie $0<u_n/\log r<1$ podział stosowany w XCIII tylko rozdrabnia te grupy. Poszczególne nowe części dzieli w logarytmie co najmniej $1/r$. Stąd (91.3) stosowane w podstawie starej grupy daje $D_n=\min_{i\subset n}D_i+O(r^{o(1)})$ po przejściu do kosztów. Nowe położenia różnią się od starego w skali $1/\log r$ o $o(1)$. Zatem
$$
 M(r)=\widetilde M(r)+o(1).
\tag{99.2}
$$
Rzeczywiście poza zwartym zakresem nie ma żadnego kandydata z wartością $\ge B_k+\eta$ przy stałym $\eta>0$. Na zwartym zakresie porównujemy tylko ograniczone $D_i\log r/r$ i używamy ciągłości. Ostatnia grupa przecięta przez $\log r$ pozostaje poza nim. Wysyłamy $\eta$ do 0. To jest też dowód niezależności profilu z dokładnością $o(1)$ od wyboru $\alpha$. Nie twierdzimy, że koszty pojedynczych grup są takie same.

## 2. Kiedy pierwsza niecałkowita potęga jest automatyczna

Dalej bierzemy albo (99.1) w klasie (91.5), albo stałe grupy z pierwszej klasy XCIII. Kładziemy
$$
 \Gamma=\liminf_n\frac{\log(1+D_n)}{u_n}.
$$
Jeżeli $\Gamma>1$, to
$$
 g(Y)=P_1(Y)e^{-a_1Y}+\sum_n e^{-A_nY} B_n(A_nY)
\tag{99.3}
$$
po połączeniu grup definiuje funkcję całkowitą. Co więcej dla każdego $1<\gamma<\Gamma$ istnieje stała $K_\gamma$ taka, że
$$
 \log^+|g(Y)|\le K_\gamma(1+|Y|^{\gamma/(\gamma-1)}).
\tag{99.4}
$$
Z (78.4) po zsumowaniu po stopniu oraz z $E_n^*\le\exp(-D_n+O(1+u_n))$ dostajemy dla dowolnego $1<\gamma<\gamma'<\Gamma$ i wszystkich dużych $n$
$$
 |e^{-A_nY}B_n(A_nY)|
 \le\exp(-e^{\gamma u_n}+K e^{u_n}|Y|).
\tag{99.5}
$$
Istotnie $D_n\ge e^{\gamma' u_n}-1$, a koszt $O(N_n(1+\log(N_n+1)+u_n^2))$ jest $o(e^{\gamma u_n})$ przez (78.2) lub $N_n=d_0+1$ w osłonie dla (78.3). Stałe $A_n=a_1 e^{u_n}$ włączamy do $K$. Połowę ujemnego wyrazu zostawiamy do sumowania przez XXXV, resztę maksymalizujemy po $e^{u_n}$ jak w (83.3). Mamy zbieżność normalną na każdym dysku i (99.4). Nie jest konieczna zbieżność po modułach przed połączeniem.

Dla każdego niecałkowitego $k$ z rozważanego zakresu zachodzi wtedy (35.2). Dla niewymiernego $k$ wynika to z niestałości $F(v)=e^{cv}g(e^{b_0v})$. Dla wymiernego $k=a/b$ w postaci nieskracalnej brak (35.2) wymuszałby $F(\omega v)=F(v)$ dla każdego pierwiastka $\omega^b=1$ przez szereg w zerze i całkowitość. Wybierzmy $\Re\omega<0$. Ponieważ $g\not\equiv0$, ma w zerze skończony rząd $j$ z niezerowym współczynnikiem $g_j$. Wtedy dla rzeczywistego $v\to+\infty$
$$
 \log|F(\omega v)|=(c+b_0 j)v\Re\omega+\log|g_j|+o(1).
$$
Natomiast $\log F(v)=-a_1 e^{b_0v}+O(1+v)$ przez dominację pierwszej wagi. Jest to sprzeczność. Ten argument nie wymaga wiedzy, który współczynnik Taylora będzie pierwszy.

## 3. Klasyfikacja granicy

Dla $s_*=\min(\sigma_k,1/\Gamma)$ i $C_*=\max(0,R_k(s_*))$ z umowami LXXVII w obu klasach otrzymujemy projekt
$$
 \boxed{\limsup E_r=C_* .}
\tag{99.6}
$$
Gdy $C_*>B_k$, granica istnieje dokładnie wtedy, gdy jest podciąg stałych grup z
$$
 u_{n_{j+1}}/u_{n_j}\to1,\qquad
 \limsup_j\frac{\log(1+D_{n_j})}{u_{n_j}}\le 1/s_* .
\tag{99.7}
$$
Gdy $C_*=B_k$, granica istnieje zawsze i jest równa $B_k$.

Istotnie przez LXXVII §3 $\limsup M=C_*$. Jeżeli $C_*>0$, na podciągu realizującym granicę górną stosujemy (93.1), w drugiej klasie także (99.2). Gdy $C_*=B_k>0$, sam profil zbiega przez jego dolną granicę $B_k$. Jeżeli $C_*=0$, mamy $\Gamma>1$, gdyż dla $\Gamma\le1$ otrzymalibyśmy $\mathcal C(k)>0$. Stosujemy §2 i przypadek zerowy XCIII. Przy $C_*>B_k$ argument LXXXII §2 stosuje się do stałego podziału, ponieważ korzysta tylko z maksymalizatorów profilu, jego górnej granicy i (93.1) na ciągach z dodatnią granicą profilu. W szczególności gdy $E_r\to C_*>0$, wymusza to $M(r)\to C_*$ przez górne oszacowanie na $E_r$.

**Czego nie rozstrzyga ta klasyfikacja.** Przy $C_*>0$ i oscylacjach z $\liminf M=0$ bez (35.2) nie uzyskujemy tu ogólnego wzoru na granicę dolną. Wniosek o nieistnieniu granicy w tym przypadku wynika już z górnej osłony na takim podciągu. Warunek (91.5) dotyczy liczby wag, a nie odległości między nimi. Nie obejmuje wszystkich szeregów z XXXV.
