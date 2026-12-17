# Alfa LXX · jedna droga dla całego okna czasowego

17 grudnia 2026 · [Przesunięte jądro](ALFA_LXIX.md) · [Próg](ALFA_LXV.md) · [Wypukłość](ALFA_LXXI.md) · [Testy](check_alfa_lxx_lxxii.py)

**Projekt twierdzenia.** Jedna waga z XL.1, $k\ge2$ ustalone całkowite, rzeczywiste parametry $m_0,q_0,B_0$ z (65.2). Wybieramy całkowite poziomy $m=m_0+O(1)$, $q=m/2$ i rozmiary $p=r+O(1)$, $p\le r$. Wszystkie dane z XXXI i LXIII–LXV w tej notatce obliczamy przy **$\theta=0$**, także $T_0=(L/b_0)^{1/k}$. Nie zmieniamy ani końców, ani potencjału z czasem. Badamy
$$
 t=v T_0/q,\quad 0\le v\le C B,\qquad
 Z=(-1)^p q^{-1/2}D_*e^{qF_*},\quad T_*=T(w_*),\quad \delta_*=1-\beta^2.
$$
Litera $T$ bez indeksu oznacza pierwiastek z LXIX, $T_{p,m}$ podpisany wrońskian. Stała $C$ jest dowolna ustalona. Z (65.5) mamy $|\log|Z||=O(B)$ i $q\Re F_*=O(\log q)$.

## 1. Przeniesienie punktu odwrócenia

Nie można bez uzasadnienia mnożyć starej transformaty przez $e^{-v w}$ i zamykać jej po lewej. Wzdłuż tamtych promieni wykładnik rośnie. Dla rzeczywistego $y=v/q$ definiujemy od nowa przedłużenie w XXXI, tym razem wielomianem $B_y$ Taylora $\mathfrak h$ w $y$ do stopnia $N-1$, $N>2p-2-m$. Używamy
$$
 J_y(w)=\int_{-\infty}^y B_y(x)e^{qw(x-y)}dx+
           \int_y^\infty\mathfrak h(x)e^{qw(x-y)}dx .
$$
Na pionie jest to transformata przesuniętej funkcji. Odwrócenie (31.1) zachowuje ten sam dodatni czynnik niezależny od $v$ przy przejściu od wyznacznika momentów $M(v)$ do $T_{p,m}(vT_0/q)$, poza znakiem $\epsilon_p$. Ponieważ rozwinięcia zgadzają się w $y$, domknięcie w $\Re w\le c_0$ ma osłonę z końca XXXI §4 po zamianie $x$ na $x-y$.

Odejmujemy od $J_y$ całkę od $x_b$ do nieskończoności równą $e^{-vw}L_b(w)$ z LVI. W dowodzie (56.2) zewnętrzne łuki znikają jak poprzednio. Na promieniach od $y$ do $x_b$ zachodzi $\Re(e^{i\psi}(x_b-y))\le-r_b+|y|<-1/2$ dla dużego $q$. Pochodna po $x_b$ daje tylko dawny wyraz pomnożony przez $e^{-v w}$. W ten sposób przy tej samej mierze $\mu$ z LVI i z poprawką odniesienia z LVI §3 otrzymujemy dokładnie
$$
 M(v)-M^\circ(v)
 =\int v_p(w)v_p(w)^{\mathsf T}e^{-q(2G(w)-\ell)}e^{-v w}\,d\mu(w).
\tag{70.1}
$$
Na drodze przesuniętej do $W(x)$ w LXIV czynnik $e^{-vw}$ wstawiamy **przed** deformacją i obliczamy w nowym punkcie $w$. Tak samo dla różnicy $L_b$ i odniesienia na $K'$ po przesunięciu holomorficznej części. Rozdzielenie $M_b-M^\circ$ i korekta Cauchy'ego–Greena mogą pozostać dokładnie takie jak przy $v=0$.

Na nieograniczonych promieniach osłona wykładnicza $e^{-c q|w|}$ przy dużym $|w|$ pochłania $e^{|v||w|}$. Pozostała część jest ograniczona w $w$. Obie strony (70.1) mają więc kontynuację holomorficzną na $|v|\le (C+2)B$ dla dużego $q$. Po lewej używamy całkowitych funkcji pierwotnych do definicji momentów przez (31.1), a równość wynika z tożsamości na rzeczywistym przedziale. Nie odwracamy transformaty na pionie dla zespolonego $y$.

## 2. Zależność od czasu w parze siodeł

Przyjmijmy oszacowania miar z LXIII–LXIV i wynik LXIX. W oknie mnożnik $e^{-vw}$ można zastąpić przez $e^{-v w_*}$ z błędem względnym $O_{\log}(q^{-1/2})$. Wariacje w oknach mają osłonę $O_{\log}(1)$ przez (69.5) i $|\log |Z||=O(B)$. Koszt na pozostałej części ograniczonej to co najwyżej potęga $\log q$. W (69.4) dwa czynniki modelu na przekątnej dają $e^{v(w_*-T_*)}$, więc cały wkład liniowy to $Z e^{-v T_*}$. Na drugiej przekątnej jest $\bar Z e^{-v\bar T_*}$, także przy zespolonym $v$. W iloczynie mieszanym otrzymujemy iloczyn tych samych mnożników. Z różnic wierszy i kolumn w XVIII §3 jak w (64.7) mamy
$$
 Q(v)=\frac{\det M(v)}{\det M^\circ(v)}
 =1+Z e^{-v T_*}+\bar Z e^{-v\bar T_*}
  +\delta_*|Z|^2 e^{-2v\Re T_*}+O_{\log}(q^{-1/5}).
\tag{70.2}
$$
Współczynniki sprzężone są danymi w zerze, nie sprzęgamy $v$. Dla każdej ustalonej liczby pochodnych po $v$ zachodzi taka sama osłona błędu przez wzór Cauchy'ego na okręgach promienia 1. W szczególności nie różniczkujemy niejednostajnego błędu po $\theta$.

## 3. Zmienność wyznacznika odniesienia

Niech
$$
 G(w)=\lambda\log w+G_1/w+O(w^{-2}),\qquad
 \log\mathcal D(w)=d_\infty+d_1/w+O(w^{-2}),\qquad \alpha_p=qG_1-d_1 .
$$
Dwa współczynniki $G_1,d_1$ są rzeczywiste z symetrii. Dla monicznego wielomianu ortogonalnego $P_p(w)=w^p+c_{p-1}(v)w^{p-1}+\cdots$ z XX §3 mamy tożsamość
$$
 \frac{(\det M^\circ(v))'}{\det M^\circ(v)}=c_{p-1}(v).
$$
Różniczkując macierz momentów po wierszach otrzymujemy ujemny następny wiersz. Zostaje tylko ostatni, a ortogonalność pozwala zastąpić $-w^p$ przez kombinację niższych potęg z ostatnim współczynnikiem $c_{p-1}$. Nie potrzeba odwracalności mniejszego bloku.

W pierwszym wpisie znormalizowanej kolumny $P_p e^{-qG}$ współczynnik $1/w$ to $c_{p-1}-qG_1$. W $N_{11}$ czynnik $\cosh g$ nie ma wyrazu liniowego w $1/w$. Z (69.1), $w-T=a-b^2/(2w)+O(w^{-2})$, dostajemy współczynnik $-d_1-vb^2/4$ z błędem $O_{\log}(q^{-1/5})$ przez (69.2), liczonym na stałym dużym okręgu. Macierz błędu z LXIX §2 wnosi $O_{\log}(q^{-1})$. Po całkowaniu w $v$
$$
 \frac{\det M^\circ(v)}{\det M^\circ(0)}
 =\exp(\alpha_p v-b^2v^2/8)\big(1+O_{\log}(q^{-1/5})\big).
\tag{70.3}
$$
Również tu błąd po wyłączeniu wykładnika ma osłonę z pochodnymi. Znak wyrazu kwadratowego jest ujemny.

**Model kontrolny.** Dla całki po okręgu wokół zera z wagą $e^{(q-v)w}/w^{2q}$ i miarą $dw/(2\pi i)$, $q$ całkowite oraz $1\le p<2q$, moment stopnia $i+j$ to $(q-v)^{2q-1-i-j}/(2q-1-i-j)!$ z zerem dla ujemnego indeksu. Przy $v=0$ po wyłączeniu potęg $q$ i pomnożeniu wiersza $i$ przez $(2q-1-i)!$ otrzymujemy wielomiany $z(z-1)\cdots(z-j+1)$ stopnia $j$ (dla $j=0$ stałą 1) w różnych punktach $2q-1-i$, zatem wyznacznik jest niezerowy. Z wyłączenia potęg po wierszach i kolumnach iloraz wyznaczników wynosi dokładnie $(1-v/q)^{p(2q-p)}$. W logarytmie współczynnik kwadratowy to $-\lambda(2-\lambda)/2=-b^2/8$ przy $b^2=4\lambda(2-\lambda)$, $\lambda=p/q$. Jest to kontrola znaku i skali w prostym modelu.

## 4. Powrót do rzeczywistych znaków

Dla $U=U_r$ z (65.3) weźmy $U-3\le m\le U$. Oznaczmy
$$
 \ell_0=\left.2\log\left|(w_*-a+T_*)/b\right|\right|_{(r,q_0,0)}.
$$
Z (65.4) mamy $\ell_0=B_0+\log B_0+O(1)$. Na każdym ograniczonym zakresie $m-m_0,p-r$ przy zerowym czasie
$$
 \log|Z|=\ell_0(m_0-m+p-r)+o(1).
\tag{70.4}
$$
Istotna jest dokładność $o(1)$, nie tylko $O(1)$. Zmiana wzoru dla $\Re F_{*,\lambda}$ w (65.4) jest $o(1)$ przez wspólną granicę $hB/\varepsilon$. W pochodnej po $m$ czynnik $\lambda/2=1+O(\varepsilon)$ kosztuje $O(\varepsilon B)$, a pozostałe wyrazy są $o(1)$ jak w (65.5). To uzasadnia całkowanie po obu parametrach.

**Lokalizacja.** Dla $m=U-j$, $j=0,1,2,3$ wszystkie $p\le r-j$ mają ścisły znak na półosi. Dla pozostałych $p\le r$ mamy ścisły znak przy $v\ge 20B$. Istotnie przy $p=r-j$ wzór (70.4) daje $\log|Z|\le-2+o(1)$, przy $p=r$ daje $\le(3+o(1))B$. Ewentualny ciąg zer redukujemy jak w LXV §2 do $hB/\varepsilon\to H_k$, $\theta=o(\varepsilon)$. Uwzględnienie $m-m_0=O(1)$ nie zmienia tej granicy początkowej. W tym zakresie pochodna po $p$ jest dodatnia, a po $\theta$ co najwyżej $-2q$ z (65.4)–(65.5), włącznie z drogą od większego rozmiaru i zerowego czasu. W zmiennych ruchomych z LXIII przy $\theta=o(\varepsilon)$ mamy $q\theta=v(1+o(1))$ z $t=\theta(L(\theta)/b_0)^{1/k}$. Zatem poza oknem również otrzymujemy $\mathcal L_*\le-2+o(1)$ i (64.7) wyklucza zero. Pozostałe granice wyklucza LXIII §2 wraz ze starszymi redukcjami. Znak bierze się z dodatniego ogona.

Dla każdego z pozostałych rozmiarów $\epsilon_p\det M^\circ(0)>0$, ponieważ przy $v=20B$ iloraz (70.2) jest dodatni przez $\Re T_*\to 2(1+\cos\phi)\ge3$, a macierz odniesienia pozostaje rzeczywista i odwracalna przez całe okno. Przez (31.1) istnieje więc stała $C_p>0$, niezależna od $v$, taka że
$$
 e^{-\alpha_p v+b^2v^2/8} T_{p,m}(v T_0/q)
 = C_p\left[1+2\Re(Z e^{-v T_*})+\delta_* |Z|^2e^{-2v\Re T_*}
                   +O_{\log}(q^{-1/5})\right].
\tag{70.5}
$$
W (70.5) $v$ jest rzeczywiste, a osłona obejmuje dwie pochodne. Ten krok wiąże analizę macierzową z nierównością z [LXVII](ALFA_LXVII.md). [LXXI](ALFA_LXXI.md) używa dokładnej lewej strony do testu minimum.
