# Alfa LXXXIII · dokładna stała po przekroczeniu progu i zmiana skali

17 grudnia 2026 · [Punkt 2](STATUS.md#kolejnosc) · [Rodzina](ALFA_LXXVI.md) · [Klasyfikacja](ALFA_LXXXII.md) · [Testy](check_alfa_lxxxi_lxxxv.py)

**Projekt twierdzenia.** Dla $0<k<1/2$, $\gamma>0$, $Y=e^{t^k}$ oraz
$$
 f_-(t)=e^{-Y}+\sum_{n\ge1}
 \left(e^{-e^nY}-e^{-e^{n+\exp(-\exp(\gamma n))}Y}\right)
$$
przy przesłankach LXXIX–LXXXI otrzymujemy
$$
 \boxed{\quad\lim_{r\to\infty}\frac{k\log r}{2r}\big(m_{f_-}(r)-2r\big)
       =\max(0,R_k(\min(\sigma_k,1/\gamma))).\quad}
\tag{83.1}
$$
Tutaj $R_k$ jest jawne w (77.3). Dla dodatnich znaków pozostaje $\mathcal C(k)$ w całym zakresie. Dla przeciwnych znaków zmienia się miejsce maksimum.

| Warunek | Wynik w skali $E_r$ |
|---|---|
| $\gamma\le 1/\sigma_k$ | $\mathcal C(k)$ |
| $\gamma>1/\sigma_k$ oraz $R_k(1/\gamma)>0$ | $R_k(1/\gamma)$, ściśle malejące z $\gamma$ |
| $k>1-2/\pi$ i $\gamma\ge 1/\sigma_z$ | 0, z następnym wyrazem (83.2) |

**Dowód (83.1).** W (78.1) mamy $u_n=n$, $B_n(z)=1-e^{-w_n z}$ i $w_n=\exp(\exp(-\exp(\gamma n)))-1$. Dwa pierwsze współczynniki to $0,w_n$. Zatem $D_n=e^{\gamma n}+o(1)$ i obie przesłanki (80.1), (80.3) zachodzą. Ujemna pochodna po $t^k$ w zerze została sprawdzona w LXXVI. Z (77.7) i LXXXI mamy (83.1), bo przy dodatniej wartości i każdym skończonym $\gamma$ maksimum jest ściśle większe od $B_k$. Maksymalizator w zmiennej $\sigma$ w środkowym wierszu to $1/\gamma$, a w zerowym czasie odpowiada mu $X=(1-1/\gamma)^{1/k}$. Nie oznacza to, że pojedynczy indeks dokładnie w tym punkcie przechodzi test. Dochodzimy do granicy z lewej. Przy dodatnich znakach wyraz stały grupy wynosi 2, zatem $D_n=0$.

Dla $k=1/4$ próg wynosi około $2.282249$. Przy $\gamma=3$ współczynnik $E_r$ wynosi około $0.263706$, przy $\gamma=5$ około $0.246589$. Gdy $\gamma\to\infty$ **po granicy w rzędach**, pozostaje $3\pi/8-1$. W skali $(m-2r)\log r/r$ daje to $3\pi-8$, czyli współczynnik z XLI dla skończonych sum co najmniej dwóch wag. Dla $k=2/5$ są dwa progi, około $1.085308$ i $6.400870$.

## 1. Kiedy znika wyraz rzędu $r/\log r$

Dla $k_c<k<1/2$ i $\gamma\ge1/\sigma_z$ proponujemy wzmocnienie przy dodatkowych przesłankach XXXVI–XXXVIII
$$
 \boxed{\quad m_{f_-}(r)-2r\sim \frac{2}{k}\frac{r}{\log r\,\log\log r}.\quad}
\tag{83.2}
$$
Sam wzór (83.1) nie daje tej skali. Uzasadnimy przejście przez punkt krytyczny $\gamma=1/\sigma_z$, gdzie ścisły zapas na nieruchomym wykresie mógłby zniknąć.

**Wzrost zespolony.** Z $\gamma>1$ wynika, że po połączeniu par funkcja $g(Y)=f_-(t)$ jest całkowita w $Y$ i
$$
 \log^+|g(Y)|\le C(1+|Y|^\rho),\qquad \rho=\gamma/(\gamma-1).
\tag{83.3}
$$
Istotnie z całki różnicy składnik jest ograniczony przez $C e^n|Y|\exp(-e^{\gamma n}+C e^n|Y|)$. Zostawiamy połowę ujemnego wykładnika do sumowania, a maksimum $C x|Y|-x^\gamma/2$ po $x\ge0$ wynosi $O(|Y|^\rho)$. Mamy zbieżność normalną i osłonę. Nie stosujemy tej argumentacji do sumy modułów przed połączeniem.

## 2. Wykres z malejącym zapasem

Zachowujemy dokładnie (36.1), $\theta\le\theta_c<1$, $c_-/(\log q\log\log q)\le s\le c_+/\log q$. Wtedy $S=s/\varepsilon\ge c/\log L$. Ponieważ $P(1-k)<1$, odcięcie (36.5), interpolacja, osłony odniesienia i (36.9) działają dla szeregu. Na dysku przy $X_c$ mamy $R_c<P X_c^{1-k}$, a w krótkiej rurze w XXXVI §4 dodatni zapas przez $P(1-k)<1$. Są to te same osłony co w XLIV §2, gdzie tutaj wolno dopuścić $S\to0$, bo wybieramy $P(1-k)<d_0<1$. Na dodatniej części od $X_c$ działa pierwotna osłona (35.3).

W (37.2) zachowujemy parabolę do małego stałego $X_m$, a na $[X_m,X_c]$ używamy wykresu
$$
 x=X+i\varepsilon V(X),\qquad
 V(X)=\alpha_X-\lambda/\log L,\qquad \alpha_X=\arccos(1-X).
\tag{83.4}
$$
Stałą $\lambda>0$ dobieramy małą po $X_m,X_c$. Łączymy wysokości pionowo w obu końcach. Przy $X_m$ wysokość paraboli jest większa przez $2d_{\rm par}>\sqrt 2$, a przy $X_c$ mamy $Y_c>\alpha_{X_c}$ z (36.5). Wykres jest dodatni dla dużego $q$.

Na przedziale zwartym piszemy $Z=\theta+(1-\theta)X$, $s_c=1/\gamma$, $\sigma=1-Z^k$. Przy $\sigma\le s_c$ mamy $\alpha_X\le P Z^{1-k}$. Rzeczywiście $R_k(\sigma)\le0$ i $\alpha_X\le\arccos(1-Z)$. Przez ograniczone pochodne na zwartym zakresie ta nierówność z błędem $\le\lambda/(2\log L)$ działa również przy $\sigma\le s_c+c_1/\log L$ dla odpowiednio małego $c_1>0$. Wtedy
$$
 |\Im z|\le V(X)Z^{k-1}+O(1/L)\le P-c_2/\log L
$$
na wykresie i poniżej. Część rzeczywista $e^{L+z}$ dąży do nieskończoności, więc wystarcza (35.3). W pozostałym zakresie $Z^k\le1-1/\gamma-c_1/\log L$. Mamy $\Re(L+z)\le LZ^k+O(1/L)$. Przez (83.3)
$$
 \log^+|h(x)|\le C+C\exp(L-c_1\rho L/\log L)
          =o(q\varepsilon/\log L).
\tag{83.5}
$$
Na pionie w $X_c$ działa (36.5). Przy małych $X$ pod parabolą i na jej końcowym pionie dla $\theta$ poniżej małej stałej $\theta_b>0$ wybieramy $\theta_b,X_m$ tak, by $|\theta+(1-\theta)x|^k$ pozostawało z zapasem poniżej $1-1/\gamma$. Przy $\theta\ge\theta_b$ wystarczy zmniejszyć $X_m$, gdyż $|\Im z|\le C_{\theta_b}(\sqrt{X_m}+\varepsilon)$ i $\Re(L+z)$ rośnie. To zapewnia holomorficzność po właściwej stronie cięcia i potrzebne osłony na całej deformacji.

## 3. Koszt w drugiej zmiennej

Powtarzamy XXXVII §3. W (44.5) przy $l=l_X$ koszt główny to
$$
 l_X(\alpha_X-V(X))-S v_X
 \le (l_X\lambda-c v_X)/\log L\le-c_3/\log L
$$
dla małego $\lambda$, bo $v_X/l_X$ ma dodatnie minimum na $[X_m,X_c]$. Na pionie przy $l\ge l_X$ z $H_1=0$ po podzieleniu przez $l$ część $(U(l)+X)/l$ jest malejąca przez (37.4). Na małym stałym odcinku przy $l_X$ zachowujemy ujemny wyraz $-S(1+A_3(l)-X)/l$ z jednostajną dolną granicą współczynnika, zmniejszając $\lambda$. Dalej wystarczy stały zapas i ogon z (36.4). Przy $1\le l\le l_X$ wybieramy duże stałe $H_1>0$. W otoczeniu $l_X$ wyraz $H_1(X-X_l)/2$ pochłania ewentualny wzrost części bez $S$ przez ograniczone pochodne i $-X_l'$ oddzielone od 0. Z dala od $l_X$ działa stały zapas po zwiększeniu $H_1$.

W obszarze malejącego zapasu $l$ jest oddalone od 1. Dlatego w (44.5) po podzieleniu przez $2\varepsilon$ błąd to $O(\varepsilon)$, przez (36.2) i analityczność po przesunięciu poziomym daleko od końca. Na poziomym powrocie przy $l_X$ wyraz z $H_1$ znika, z tą samą dokładnością. W samym końcu wystarcza $o(1)$ przy stałym zapasie. Wyższe pionowe połączenia w $x$ poprawiają wykładnik. Parabola korzysta bez zmian z XXXVII §4. Tak więc w (37.1) uzyskujemy
$$
 \|\mu_e\|_{\rm TV}\le \exp(-c_4 q\varepsilon/\log L).
$$
Strata nadal pochłania (83.5) i dowolne potęgi $q$.

## 4. Powrót do skoku

Przy $\theta/(1-\theta)\le B\varepsilon^2$ na krótkiej ujemnej części mamy $|L+z|=O(L\varepsilon^{2k})=o(L)$, stąd (83.3) daje $|h_+|\le\exp(q^{o(1)})$ jak w XXXVII §5. Pierwsza potęga to $\mu=k$ z niezerowym współczynnikiem. Błąd w (37.5) jest $O(q^{-1/10})$ przez $k>k_c$. Stosujemy XXXVIII §§1–4, gdzie jedynym użyciem zaniku reszty jest jej małość względem każdej odwrotnej potęgi $q$. Przy $\theta\to1$ używamy dodatniej części szeregu w sensie argumentu $Y$ z (35.3), z $qs\to\infty$ jak w XXXVIII §4. Zatem (38.7) z dokładnym progiem dla tej funkcji daje (83.2).

**Zakres i audyt.** Projekt (83.2) wymaga dodatkowo sprawdzenia osłon przy malejącym zapasie i znaku skoku. Nie wpływa na argument (83.1). W §1–4 po ustaleniu $k>k_c$ wykorzystaliśmy jedynie (35.2), założenia XXXV oraz przedłużenie w $Y$ z (83.3) przy $1-1/\rho\le\sigma_z$ i $\rho>1$ dla sumy bez $e^{ct^k}$. Dodatkowy czynnik $e^{ct^k}$ kosztuje na drogach co najwyżej potęgę $q$. Pozwala to stosować tę samą redukcję również do grup z [LXXXIV](ALFA_LXXXIV.md) po sprawdzeniu wzrostu.
