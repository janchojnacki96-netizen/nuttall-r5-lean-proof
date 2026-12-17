# Alfa LXXXI · od profilu grup do rzeczywistego minimum

17 grudnia 2026 · [Punkty 2, 4 i 5](STATUS.md#kolejnosc) · [Wybór](ALFA_LXXX.md) · [Klasyfikacja](ALFA_LXXXII.md) · [Testy](check_alfa_lxxxi_lxxxv.py)

**Projekt twierdzenia.** Przyjmujemy [LXXVIII](ALFA_LXXVIII.md) i oszacowania analityczne wskazane w [LXXIX](ALFA_LXXIX.md), w tym XX.2 i XXIII. Dla dowolnego ciągu $r\to\infty$ z $M(r)\to M_*$ mamy następujące wnioski.

1. Jeżeli $M_*>B_k$ i zachodzą (80.1), (80.3), to $E_r\to M_*$. Nie wymagamy (35.2).
2. Jeżeli $M_*=0$ i zachodzi (35.2), to $E_r\to0$. W tej części nie wymagamy (80.1) ani (80.3).

Przypadek $M_*=B_k>0$ pozostaje poza dolnym oszacowaniem. Chodzi o zbliżenie kontaktu do końca $X=1$, gdzie zanika zapas w (44.2).

## 1. Jeden rozmiar i jeden indeks

W pierwszym przypadku ustalamy $\eta$ i przedział z LXXX, bierzemy
$$
 q=\left\lfloor r+\frac{r}{k\log r}(M_*-3\eta)\right\rfloor,\qquad
 m=2q .
$$
Wybieramy $\theta_*$ z LXXX. Niech $n$ realizuje najwyższy próg $C_*$ z (80.2) w tym punkcie. Przy $L_*=L(q,\theta_*)$ bierzemy
$$
 p=\lfloor q(1-C_* /(kL_*))\rfloor .
$$
Mamy $1\le p\le r$ dla dużych $r$, bo $C_*\ge M_*-\eta$ i $L_*/\log r\to1$. Po zaokrągleniu $H_n=O(1)$ z (79.2), a wszystkie inne grupy w prostokącie z LXXX mają $H_i\le-c q^{3/4}/L$ przez $G_{q,C}\le-c$. Spoza prostokąta w $I_0$ mamy zapas rzędu $q/L$. Dla indeksów spoza zbioru kandydatów z (80.3) można również stosować zapas rzędu $q/L$, przez wybór $\theta_1$ tak małego, aby zmiany progów z §1 LXXX były mniejsze niż $\eta$.

Pracujemy odtąd przy **tych samych całkowitych** $p,q$. W przedziale
$$
 |\theta-\theta_*|\le W_q=A q^{a-1}\log^2 q,\qquad a<a'<1/2
\tag{81.1}
$$
z dowolnym stałym $A>0$ zmiana $H_i$ na kartach wynosi $O_A(q W_q/L)$ przez (79.2), gdyż $D_i$ jest stałe. Zachowujemy zatem rozdzielenie i $H_n=O_A(q^a\log q)$. Stosujemy LXXIX na małym stałym otoczeniu parametrów granicznych, w razie potrzeby po wyjęciu podciągu. Wybrany indeks musi leżeć we wnętrzu $I_0$, gdyż poza nim przy wysokości $P$ byłby ścisły ubytek, a $D_n\ge0$. Przy innych kandydatach używamy w (79.4) kosztu $O(J\log q)$, gdzie $J=\lceil q^a\rceil$. Cała wariacja poza wybraną parą jest mniejsza od każdej potęgi $1/q$. Nie wymagamy, aby $p=r$.

## 2. Dopasowanie modułu

Używamy (61.4) z amplitudą z (79.3). Piszemy $K_*$ dla jądra odniesienia z LIV §2, a $\mathcal D_n$ dla prawego współczynnika $D_j$ z (61.4) z czynnikiem
$$
 B_j(u_*)=\frac{e^{(c/b_0)(u_*-u_n)}}{c_1e^{n_1L}}\, Q_n(q\varepsilon e^{u_*}).
$$
Wielomian ma stałe współczynniki na całym (81.1). Moglibyśmy użyć także dokładnej funkcji $B_n$ przez (78.6). Niech
$$
 Z_n=q^{-1/2}\mathcal D_n K_*(w_*,w_*)\exp(q F_{*,n}).
$$
Zmiana względna argumentu wielomianu od środka z (80.7) jest $O(L/q+W_q)$, przez zaokrąglenie i regularność siodła. Iloczyn tej liczby przez $q^{a'}$ dąży do zera. Zatem wartość wielomianu zmienia się o czynnik $1+o(1)$ i nie znika. Suma odwrotności odległości względnych ma nadal osłonę $O(q^{a'})$. Z (78.4), (80.7) i §1 mamy $\log|Z_n(\theta_*)|=O(q^a\log q)$. Pozostałe czynniki poza wykładnikiem i wielomianem mają logarytmy modułów $O(\log q)$ oraz ograniczone pochodne logarytmiczne z LII i LIV na zwartej karcie.

Różniczkując rzeczywiste działanie w (79.2) przy stałych $p,q,n$ mamy $\partial_\theta C=O(1/L)$, $\partial_\theta(u_n/L)=O(1/L)$. Na karcie działanie $G_q$ jest ograniczone, a więc
$$
 \frac{d}{d\theta}\log|Z_n|
 =\frac{2q}{kL}\big(G_\theta+o(1)\big),\qquad
 \frac{d}{d\theta}\arg Z_n
 =q\left(-\frac{2l(1-X)}{1-\theta}+o(1)\right).
\tag{81.2}
$$
W pierwszym wzorze używamy pochodnej przy stałym $\sigma$ z (77.2), również gdy $T_X\ne0$. Drugi wynika z $B'(X)=2il+o(1)$ i $X'=-(1-X)/(1-\theta)+O(1/L)$ jak w (52.8). Obie pochodne od wielomianu kosztują $O(q^{a'})$. Oba główne współczynniki są ujemne z jednostajnym zapasem. W szczególności nie różniczkujemy przybliżenia masy.

Dobieramy $A$ dostatecznie duże. Na środkowej połowie (81.1) jest punkt o module 1, a w odległości $O(1/q)$ dwa czasy z $Z_n=1+o(1)$ i $Z_n=-1+o(1)$. Zmiana logarytmu modułu na tak krótkim odcinku to $O(1/L)$.

## 3. Wariacja i znak

W tych dwóch czasach na gaussowskich odcinkach z LIII §5 mamy przyrosty zmiennej $u$ rzędu $(q\varepsilon)^{-1/2}\log^2 q$ i zmiennej $w$ względem $w(x)$ rzędu $q^{-1/2}\log^2 q$. Z (80.6) zmiana względna wielomianu jest $o(1)$, ponieważ $a'<1/2$. Przy większym $|t|=|\Re(u-u_*)|\le t_0$ iloraz modułów wielomianów względem siodła kosztuje co najwyżej $\exp(Cq^{a'}|t|)$, co pochłania połowa ubytku $cq\varepsilon t^2$ już od granicy okna. Reszta (78.6) jest wszędzie na tym odcinku pomijalna względem wartości w siodle z (80.7). Na pozostałych częściach drogi działają bezwzględne osłony z LXXIX §2. To uzasadnia względną wersję (61.4) z wariacją $O(1)$ przy obu czasach. Sama osłona wykładnicza (79.4) byłaby tu za słaba.

Zostają dwie sprzężone miary, z masami $Z_n/K_*(w_*,w_*)$ i sprzężoną z błędem $o(1)$. Na tych dyskach $K_*$ i pochodne są ograniczone, wartości diagonalne oddzielone od zera jak w LIV §2. Lemat XVIII §3 i (54.5) dają
$$
 \frac{\det M}{\det M^\circ}=|1+Z_n|^2-\beta^2|Z_n|^2+o(1),
 \qquad \beta^2=\tanh^2 v+o(1).
$$
Tutaj $M$ oznacza macierz, a $M(r)$ profil. Mamy $\tanh v$ oddzielone od 0 i 1. Dla obu czasów znaki ilorazu są przeciwne. Wyznacznik odniesienia jest rzeczywisty, ciągły i niezerowy między nimi przez XLIV §2, z interpolacją (36.6). Zatem w jednym z czasów $T_{p,m}<0$, co wyklucza $SR_r$ oraz wszystkie niższe poziomy. Dostajemy $\liminf E_r\ge M_*-3\eta$ na ciągu. Wysyłamy $\eta$ do zera i stosujemy (79.1).

## 4. Gdy profil dąży do zera

Teraz $B_k=0$. Dla dowolnego $\eta>0$ bierzemy na rozważanym ciągu
$$
 q=\left\lfloor r-\frac{4\eta r}{k\log r}\right\rfloor,\quad
 m=2q,\quad s_0=\left\lfloor q-\frac{3\eta q}{k\log q}\right\rfloor .
$$
Mamy $T_{s_0,m}(0)>0$ przez wersję z końca LXXIX, bo $kL(q,0)(1-s_0/q)\to3\eta$ i $M(r)\to0$. Stosujemy teraz [XXXIII](ALFA_XXXIII.md) i [XXXIV §3](ALFA_XXXIV.md) przy (35.2) z pierwszą niecałkowitą potęgą $\mu$. Przy pewnym rozmiarze
$$
 p\le 2q+\lfloor\mu\rfloor-s_0+4
 \le q+\frac{3\eta q}{k\log q}+O_f(1)\le r
$$
podpisany wrońskian jest ujemny tuż na prawo od zera. Zatem $\liminf E_r\ge -4\eta$. Zmniejszamy $\eta$ i używamy (79.1). Nie było potrzeby stosowania redukcji LIII przy $S=0$. Dokładniejszy wyraz dla szczególnej rodziny zawiera [LXXXIII](ALFA_LXXXIII.md).

**Status.** Jest to projekt dowodu zależny od wcześniejszej analizy odniesienia. Obejmuje zmienne położenie maksimum i zerową wartość graniczną na wskazanych ciągach. Nie zapewnia jeszcze efektywnego rzędu początkowego ani kontroli przy braku separacji (80.1).
