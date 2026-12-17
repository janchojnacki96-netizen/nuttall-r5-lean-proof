# Alfa CCXXIII · kontrola trzech przypadków i próg jednej kosztownej grupy

17 grudnia 2026 · [B1, B3, B7](PLAN_ABC_PO_CXCVIII.md) · [Dane](ALFA_CXC.md) · [Znaki](ALFA_CXCI.md) · [Obie osłony](ALFA_CCXII.md)

**Zakres kontroli.** Sprawdzamy przejście od skalarnej analizy dróg CLXIII–CLXVI, CLXXI–CLXXIV oraz wejść CXIX, XCII–XCIII i CCXVII do (192.1) przy (190.1), (91.5), $k_c\le k<1/2$. Przy kosztach bez ostatniej osłony (190.1) kontrolujemy osobno jedną grupę o skończonym dodatnim koszcie względnym w obu skalach CCXI. Nie używamy CCXX w żadnej z tych dwóch kontroli.

## 1. Lokalne równania bez ceny w jakobianie

Przy $p=r$, rzeczywistym $q(h)$ i $z>0$ pracujemy w małym stałym otoczeniu z $m=\ell-z>0$. Cenę oznaczamy $\delta=D'_i/L_r$. Rozwiązujemy $P_r=\delta$ po wyznaczeniu siodła. Używamy kolejno $\rho=b,b,c$, $N=q\rho$, $D=T\rho^{2k}$. W pierwszych dwóch wierszach wykluczamy $m=1/2$.

| Przypadek | Granica $v$ | Granica $P_r=N\Re S/L_r$ | Pochodna graniczna po $m$ |
|---|---|---|---|
| $0<m<1/2$ | $(1+\sqrt{1-2m})/m$ | $2\Psi(m)-2h$ | $v$ |
| $m>1/2$ | $(1+i\sqrt{2m-1})/m$ | $2\Psi(m)-2h$ | $1/m$ |
| $c/b\to\infty$ | $i\sqrt{2/m}$ | $\log m+2h$ | $1/m$ |

W dwóch pierwszych wierszach drugie równanie (166.1) ma w granicy pochodną $k\ell^{k-1}>0$ po $X$ i zerową po $v$. Pierwsze ma pochodną $2(v-2)/v^3\ne0$ po $v$. Wartość graniczną działania daje (164.1) po wstawieniu $X=m$, $e^g=v/g'=O(1/D)$ i $q/r\to1$. Dwie pochodne po parametrach wynikają z (36.3) na stałym dysku i niezerowego wyznacznika. Różniczkując $\Re H_0(v_*)$ z (219.1) po $m$ dostajemy $\Re v_*$, w pierwszym wierszu $v'(m)=-v^3/(2(v-2))<0$.

W ostatnim wierszu nie dzielimy $O(c^2)$ przez $\tau$. Wstawiamy $v=\tau a+it$, $X=x+iy/D$, $\tau=s/c$, $s=1-r/q$. Dla pierwszego równania z (166.1) bierzemy część rzeczywistą i urojoną dzieloną przez $\tau$, dla drugiego rzeczywistą i urojoną mnożoną przez $D$. W porządku niewiadomych $x,t,a,y$ bierzemy równania drugie rzeczywiste, pierwsze rzeczywiste, pierwsze urojone i drugie urojone. Graniczna macierz jest dolnotrójkątna z przekątną
$$
 k\ell^{k-1},\quad 4/t^3,\quad -4/t^3,\quad k\ell^{k-1}.
$$
Rzeczywiście części urojone po przeskalowaniu dążą do $2/t-4a/t^3$ i $k(z+x)^{k-1}y-\pi/2$. W pierwszej z nich pochodna nieparzystej reszty $R_0$ jest rzeczywista na osi urojonej, różnica od osi kosztuje $O(\tau c^2)$. Wyraz od $\Im X$ kosztuje po podzieleniu $O(1/(D\tau))$. W drugiej całkujemy po odcinku długości $y/D$. Różniczkowanie do dwóch razy nie zmienia zaniku, bo $\partial_h^j\tau=O(\tau)$ dla $j=1,2$ oraz $\varepsilon/\tau=O(cU)$, $1/(D\tau)=O(Uc^{1-2k})$. Otrzymujemy $a\to t^2/2=1/m$. W (172.2) człony $-2a/t^2+ax$ kasują się, $\log2-2\log t=\log m$. Zmiana od $\Im X$ i $e^g$ po podzieleniu jest $O(1/(D\tau))$, $N\tau/L_r=U/(U+h)\to1$. To daje trzeci wiersz w $C^2$. Argument działa na każdym zwartym przedziale $m>0$ i ograniczonym przedziale $h$, także dla dodatniej ceny. Dla dróg z CLXXIV przy dowolnym środku $\ell_0$ używamy $1/(\ell_0-z)$ zamiast $1/(1-z)$ i dobieramy łuk po ustaleniu dolnej granicy $m$.

## 2. Rozdzielenie i odzyskanie

Niech $F(m)+\alpha h$ będzie wysokością w tabeli, $\alpha=\pm2$. Z $z=\ell-F^{-1}(\delta-\alpha h)$ wynika
$$
 z_\ell=1,\quad z_\delta=-1/F',\quad z_h=\alpha/F',\qquad
 \det\partial_{(\ell,\delta)}(z,z_h)=-\alpha F''/(F')^3 .
$$
We wszystkich wierszach wyznacznik jest różny od zera. Wybieramy kartę tak, by odchylenie macierzy od środkowej było mniejsze od jednej czwartej jej najmniejszej wartości szczególnej. Scałkowanie po odcinku i wybór większej współrzędnej dają dla pary progów stały znak oraz dolne ograniczenie dla różnicy albo dla jej pochodnej po podzieleniu przez $|\Delta\ell|+|\Delta\delta|$. Zły zbiór szerokości $2r^{-1/20}$ w tej normalizacji ma długość $O(r^{-1/20})$. Liczba par jest $r^{o(1)}$. Na promieniu $2r^{-1/5}$ od dobrego środka zapas maleje co najwyżej o $O(r^{-1/5})$. To sprawdza (190.3). Dla $|\Delta u|>r^{-7/8}$ dostajemy stratę $\gtrsim L_r r^{-1/20-7/8}/D\gg r^{1/16}$.

Dla reszty przy wspólnym $z_*(h)$ pochodna po $u$ działania w wykładniku to $-Y_*$ z CXCI §1, druga kosztuje $O_{\log}(r)$ przez tabelę. Reszta w porównaniu cen ma wielkość $O_{\log}(r^{-3/4})$. Połączenie poprzedza szacowanie modułu. Koszt cofnięcia **tylko zwycięskiej części** w (91.1) jest $\exp(r^{o(1)})$ przez szerokość $r^{-1+o(1)}$ i odległość $O(r)$. Cofnięcie całej listy szerokości $r^{-7/8}$ nie dawałoby tego wyniku. Projekcja tej części w (91.2) ma logarytm kosztu $O(n^2 T+n\log(n+1))$ lub mniejszy przy liczności $n=r^{o(1)}$, bo przerwy do dopełnienia wynoszą $\gtrsim1/r$. Przy zmianie podstawy argumenty i pochodne do rzędu $n$ kosztują najwyżej $\exp(r^{o(1)})$. Dostajemy (191.1).

Na progu pochodna granicy $Y_*/R_0=v(m)/(k\ell^{k-1})$ po $h$ jest niezerowa przez tabelę i $m_h=-\alpha/F'$. Tu $\ell,\delta$ są ustalone dla wybranej części. W drugim wierszu wystarcza $\Re v=1/m$, w trzecim $\Im v=\sqrt{2/m}$. Dokładna lokalna odwrotność ma stały promień z zespolenia równań z §1. Rachunek na dysku $r^{-1/6}$ z CCXX §2 można tu przeprowadzić z ograniczonymi stałymi. Wykładniki błędów to $1/8-1/6<0$ dla wzrostu i $2/100+1/5-1/3<-1/11$ dla zmiany w otoczeniu maksimum. Współczynniki odzyskane w (191.1) kosztują w logarytmie $r^{o(1)}$, mniej niż $r^{1/100}\log r$ w błędzie obcięcia. To sprawdza (191.2).

## 3. Zmiana na dane całkowite

Przy $p=r$ lub $r-1$ i $|\Delta q|\le1$ mamy $|\Delta s|+|\Delta L|=O(1/r)$ w czasie $\theta$ stałym. Zmiana $h$ kosztuje $O(T(W^2+U^2)/r)$, z pominięciem nieużywanej skali. Z §1, z $1/\tau$ najwyżej wielomianowym w $T$ na ostatniej karcie, środki i znormalizowane argumenty zmieniają się o $O_{\log}(1/r)$, wykładnik o $O_{\log}(1)$. Na przedziale $|z-z_*|\le r^{-1+1/100}$ środki zmieniają się o $O_{\log}(r^{-1+1/100})$. Okno $r^{-7/20}$ mieści się po normalizacji w promieniu $r^{-1/3}$ z (191.2). Poza nim strata $\gtrsim r^{3/10}/T^C$ pochłania $O(r^{1/8})+r^{o(1)}$. Na ostatniej karcie wolno użyć takiego okna, bo $1/D\gg r^{-7/20}$ i $\tau\gg1/D$. Lewy odcinek z możliwym ujemnym cosinusem w CLXXIV §2 ma przy odległości $d'\ge\gamma\tau$ iloraz niekorzystnego wkładu do straty $\le C/(D\tau)+C/(Dd')=o(1)$. Dla dodatniej ceny poza lokalną drogą konieczna jest poprawka CCXII §4 z (212.2).

Po zaokrągleniu logarytm modułu masy z przekątną ma w środku wielkość $r^{o(1)}$, pochodna działania rzeczywistego po $z$ wynosi $\le-c L_r$. Zmiana do końca przedziału jest więc większa od logarytmu modułu i kosztu prefaktora. W pierwszym wierszu bierzemy $(-1)^p\mathcal B_0>0$ i moduł 2, następnie prawy koniec. W pozostałych ustawiamy moduł 1 i zmieniamy $z$ o $-y/N$. Przez stacjonarność $\partial_z S\to-v$ w obu wierszach, $\Im v$ jest oddalone od 0, $\Re v\ge0$. Na ustalonym pełnym obrocie obie osie rzeczywiste osiągamy z modułem $\ge1-o(1)$ i ograniczonym z góry. Z (217.1) współczynnik kwadratowy znika, błędy wariacji i jądra po odjęciu wierszy są $o(1)$. Zatem przy tej samej parze całkowitej otrzymujemy oba znaki z zapasem. Dla skoku parzystość zależy od $(-1)^{p+1}\beta\sin(\pi\mu)$ jak w CXCII, po wyłączeniu początku cięcia przed porównaniem względnym. Koszt w $E_r$ od całkowitego zaokrąglenia to $O(T/r)$.

## 4. Domknięcie obu porównań

**B1.** Przy $M\to0$ warunek (190.1) wymusza $c\to0$. Na każdym zwartym zakresie $d\le u/T\le d'<1$ cena w (77.5) jest $O(T^{C+1}r^{d'-1})$ i $R_k$ ma dodatnie minimum. Gdy $\lambda_r\to\lambda>0$, w tym $\infty$, dla pierwszej usuniętej grupy $T c^{2k}/W\to\infty$, więc jej koszt względny jest mniejszy od każdej ujemnej potęgi $T$. Pozostałe grupy przy tej skali nie mogą podnieść granicznego maksimum przez spadek $R_k$ i nieujemność cen. CXCII §§1–2 daje z §§1–3 powyżej
$$
 E_r=Q_r+o(H_r^2)
$$
z tym samym $Q_r$ co w (192.1). Dla $\lambda<c_{\rm v}$ działa CLVII, dla $\lambda=c_{\rm v}$ skok przy $h<0$, dla $c_{\rm v}<\lambda\le1/2$ rzeczywista karta w czasie dodatnim, dla większej skończonej granicy karta sprzężona, dla $\infty$ trzeci wiersz. W dwóch punktach przejścia najpierw ustalamy dodatnie przesunięcie od granicy, potem wysyłamy je do 0. Zbieżność z obu stron wystarcza. Przy remisie do $o(V^{-2})$ stosujemy (171.1), gdyż w tym przypadku $M_d\gtrsim1/V$. Przy $M\to m_0>0$ wystarcza dokładność $o(1)$ z XCIII i XCIX. Przez wybór dalszych podciągów pokrywa to także oscylacje, włącznie z $k=k_c$, gdzie dla małych $x$ używa się $R_k(x)=O(x)$ w CXIX §1. To wewnętrzna kontrola argumentu przy wskazanych wejściach.

**B3.** W danych CCXI z $M_d,c\to0$ niech poza częścią zatrzymaną będzie jedna grupa z $Z_i>0$ i $\delta_i=D_i/L_r\to\delta\in(0,\infty)$. Przy ograniczonej skali $L_r=rb$ reguła to
$$
 E_r=\max\{M_d,J+(\Psi(\ell_i)-\delta_i/2)_+/W^2\}+o(W^{-2}).
$$
Dla $\ell_i\to0$ pozostaje skok. Przy $\ell_i\to\ell>0$ próg grupy w zerze to $h_g=\Psi(\ell)-\delta/2$. Czas $z=\ell-\Psi^{-1}(h+\delta/2)$ jest dodatni dokładnie dla $h<h_g$. Gdy $h_g=0$, porównanie w dodatnim czasie daje skok przy $\ell\le1$ oraz grupę przy $\ell>1$ przez CCXI §1. Przy $\ell=1$ potrzebna jest ścisła nierówność $\log(1-z)<-z<G_0(z)$. Wybieramy czas unikając pojedynczego połączenia. Przy rosnącej skali $\ell_i=1$, $L_r=r/(kTU)$ i
$$
 E_r=\max\{M_d,1/(U+\delta_i/2)\}+o(U^{-2}).
$$
Czas $1-e^{\delta-2h}$ jest dodatni dokładnie dla $h>\delta/2$. Dla obu wzorów górę daje CCXII §2 i dolną granicę CCXII §§3–4 z kontrolą powyżej. Przy rozdrobnieniu jednej grupy może powstać wiele części, ale z tą samą graniczną pozycją, a zwycięski koszt jest najmniejszy z błędem $r^{o(1)}/L_r$. Nie trzeba zakładać obecności jednego dominującego współczynnika.

**Pozostały zakres.** Gdy ceny względne nie są ograniczone, (213.2) wymaga własnych warunków. Nie usuwamy ich przez wybór podciągu. Kontrola B1 i B3 nie jest niezależnym odbiorem CCXX ani dowodem dla wielomianów B5.
