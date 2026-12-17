# Alfa LXXVI · próg kasowania w dodatnim szeregu z parami przeciwnych znaków

17 grudnia 2026 · [Punkt 2](STATUS.md#kolejnosc) · [Pary](ALFA_LXXV.md) · [Warunek konieczny](ALFA_LXII.md) · [Kontrole](check_alfa_lxxv_lxxvi.py)

**Projekt twierdzenia.** Ustalamy $0<k<1/2$, $\gamma>0$, piszemy $Y=e^{t^k}$ oraz
$$
 \delta_n=\exp(-\exp(\gamma n)),\qquad
 f_\pm(t)=e^{-Y}+
 \sum_{n\ge1}\left(\exp(-e^nY)\ \pm\ \exp(-e^{n+\delta_n}Y)\right).
\tag{76.1}
$$
Oba szeregi są ściśle dodatnie na półosi. Mają te same parametry $u_j$, te same moduły wszystkich współczynników i $u_{j+1}/u_j\to1$. W (35.2) można wziąć $j_0=1$, bo przy różnicy pochodna po $t^k$ w zerze każdej pary jest ujemna przez ścisły spadek $a e^{-a}$ dla $a>1$. Liczba wyrazów do $a$ jest $O(1+\log a)$ dla $a\ge1$. Zatem obie funkcje należą do XXXV i w tym projekcie mają $m_f(r)/r\to2$.

Przyjmijmy oszacowania XXXV–XXXVIII, XLIV, LII–LIV, LX–LXII użyte w [LXXV](ALFA_LXXV.md). Dla $E_r(f)=k(\log r)(m_f(r)-2r)/(2r)$, $\sigma_k$ z (60.3) otrzymujemy
$$
 \begin{aligned}
 &E_r(f_+)\longrightarrow\mathcal C(k) &&\gamma>0,\\
 &E_r(f_-)\longrightarrow\mathcal C(k) &&\gamma\sigma_k\le1,\\
 &\limsup E_r(f_-)<\mathcal C(k) &&\gamma\sigma_k>1 .
 \end{aligned}
\tag{76.2}
$$
Pierwszy wiersz wynika od razu z LXXV. Dwa pozostałe dają próg dla konkretnej rodziny. Nie obliczamy wartości mniejszego współczynnika. W szczególności (62.1) wraz z jednostkowymi modułami współczynników nie wystarcza do odwrotnej implikacji w całej klasie szeregów.

## 1. Wyłączenie małego czynnika przed przybliżeniem

W (36.1) dla pierwszej wagi pary $n$ używamy $u=z+n$, $D_n=\exp(\gamma n)=-\log\delta_n$, $b_n=e^{\delta_n}-1$. Mamy dokładnie
$$
 e^{-q\varepsilon e^u}-e^{-q\varepsilon e^{u+\delta_n}}
  = e^{-D_n}\,q\varepsilon\, e^u\, e^{-q\varepsilon e^u}
      \frac{b_n}{\delta_n}
      \int_0^1\exp(-s b_n q\varepsilon e^u)\,ds .
\tag{76.3}
$$
Wyłączamy $e^{-D_n}$ z całej pary. Dla $n/\log q$ w dowolnym zwartym podprzedziale $(0,\infty)$ i $u$ w ograniczonej karcie całka wraz z czynnikiem $b_n/\delta_n$ to $1+O_N(q^{-N})$ dla każdego stałego $N$, również z ustaloną liczbą pochodnych po $u$. W karcie siodła pozostały mnożnik $q\varepsilon e^u$ jest wielomianowy w $q$ z odwrotnością o takim samym ograniczeniu. To pozwala zastosować skalowanie Gaussa z (61.4) **po** wyłączeniu $e^{-D_n}$, bez dzielenia błędu dwóch odrębnych przybliżeń przez $\delta_n$.

Wystarczy użyć (76.3) na centralnej części deformacji z LIII §3, gdzie rozdzielamy skończenie wiele składników. Indeksy z $X_n$ w małej karcie kontaktu obejmujemy razem z ich sąsiadami $n+\delta_n$, powiększając nieznacznie kartę w obrębie obszaru ścisłej wklęsłości. Na tej samej drodze w $z$ i $w$ możemy najpierw połączyć składniki. Na ograniczonej części po wyjęciu $e^{-D_n}$ zachowujemy osłony wykładnicze z LIII z mnożnikiem $q^A$. Na odcinkach poza kartą siodła, gdzie $\Re u=O(L)$, $q\varepsilon|e^u|$ jest co najwyżej potęgą $q$, zatem także tam $b_n q\varepsilon|e^u|=O_N(q^{-N})$. Dalej, na niezmienionych ogonach i odcinkach z zapasem niezależnym od kontaktu, wystarczą pierwotne osłony bez wyłączania $\delta_n$. W szczególności nie przedłużamy szeregu przez potencjalną granicę zbieżności.

## 2. Strata powyżej progu

Stosujemy argument sprzeczności z [LXII §1](ALFA_LXII.md) do $f_-$. Dla ciągu niepowodzeń przy współczynnikach dążących od dołu do $\mathcal C(k)$ jedyny pozostały przypadek ma $\theta\to0$, $C\to\mathcal C(k)$. Mamy $q\sim r$. Przy $\gamma\sigma_k>1$ wybieramy tak małą kartę wokół $X_k$, aby wszystkie pary w niej miały $\gamma n/\log q>1+\eta$ z pewnym stałym $\eta>0$. Wolno to zrobić przez (52.4) i $L/\log q\to1$. Zatem $D_n\ge q^{1+\eta}$. W karcie $F_{*,n}$ jest ograniczone, a nawet $\Re F_{*,n}=O(\varepsilon)$. Cała wariacja tej części pary ma przez §1 osłonę
$$
 q^A\exp(-D_n+O(q))\le\exp(-q^{1+\eta}/2).
$$
Sumujemy po $O(\log q)$ parach. Wszystkie pozostałe części mają zwykły ścisły zapas LIII i LXI §1. Jak w LXII §1 iloraz wyznaczników dąży do 1. Eliminuje to ostatni możliwy ciąg zer, czyli daje ścisłą stratę w (76.2).

## 3. Odzyskanie współczynnika do progu włącznie

Przy $\gamma\sigma_k\le1$ najpierw ustalamy małe $\theta_0>0$ i $\sigma_0=\sigma(\theta_0)<\sigma_k$ z (60.3). Dla każdego dużego $r$ bierzemy $n=\lfloor\sigma_0\log r\rfloor$. Z LXI §2 mamy $Q\sim r$ oraz $\theta_n(q)$, $q=\lfloor Q\rfloor$, $p=\lfloor p_0(q,\theta_n(q))\rfloor=r+O(1)$, $p\le r$. Na tym etapie dla pewnego stałego $\eta>0$
$$
 D_n=q^{\gamma\sigma_0+o(1)}\le q^{1-\eta}.
\tag{76.4}
$$
Ścisła nierówność $\gamma\sigma_0<1$ działa również w przypadku równości $\gamma\sigma_k=1$. Nie bierzemy tu od razu $\theta_0=0$.

Po wyłączeniu czynnika z (76.3) w amplitudzie (61.4) używamy $B_n(u)=q\varepsilon e^u$. Piszmy $\widetilde D$ dla odpowiedniego współczynnika $D_j$ z (61.4). Przy $p,q,n$ ustalonych definiujemy
$$
 Z(\theta)=e^{-D_n} q^{-1/2}\widetilde D K_*(w_*,w_*)
              \exp(q F_{*,n}),\qquad
 W_q=A(D_n+\log q)/(q\varepsilon_n),
 \quad\varepsilon_n=\varepsilon(q,\theta_n(q)).
$$
Tu $A$ jest dostatecznie dużą stałą. Mamy $W_q=o(L^{-N})$ dla każdego ustalonego $N$ przez (76.4). Początkowo $\log|Z|=-D_n+O(\log q)$ przez dopasowanie i zaokrąglenie rozmiaru. W całym $|\theta-\theta_n(q)|\le W_q$ pochodne logarytmu modułu i argumentu mają odpowiednio postać $-(c_1+o(1))q\varepsilon_n$ i $-(c_2+o(1))q$, $c_1,c_2>0$. To (52.8) na ciągu z tą samą granicą parametrów, z ograniczoną pochodną logarytmu dodatkowego czynnika $q\varepsilon e^{u_*}$. Nie różniczkujemy reszty przybliżenia. W środkowej połowie okna jest czas z $|Z|=1$. Dwa czasy odległe od niego o $O(1/q)$ dają $Z=\pm1+o(1)$, jak w (54.4).

**Sprawdzenie innych par w większym oknie.** Mamy $T_X(X_n)=O(W_q+L/q)=o(1/L)$. Każdy inny indeks poza parą $n$ na obszarze kontaktu ma $|X_j-X_n|\gtrsim 1/L$, ponieważ odstępy między parami są oddzielone od zera. Ścisła wklęsłość z (52.7) daje
$$
 q\Re(F_{*,j}-F_{*,n})\le-c q\varepsilon_n/L^2 .
$$
Jednocześnie $q\Re F_{*,n}=O_A(D_n+\log q)=o(q\varepsilon_n/L^2)$ w całym oknie. Nawet przed skasowaniem pozostałych par otrzymujemy więc błąd mniejszy od każdej potęgi $1/q$. W samej wyróżnionej parze obie części łączymy przed oszacowaniem zgodnie z §1. Przy dwóch wybranych czasach wariacja jest ograniczona, gdyż (61.4) liczymy z tym samym dokładnie wyłączonym czynnikiem. Poza oknem Gaussa ubytek $c\log^4 q$ odnosi się do wykładnika z uwzględnionym $-D_n$.

Stosujemy (54.5) w tych dwóch czasach. Otrzymujemy przeciwne znaki, zatem $m_{f_-}(r)>2q$. Z LXI §4 wynika $\liminf E_r(f_-)\ge C_{\theta_0}$. Dopiero teraz wysyłamy $\theta_0\downarrow0$ i używamy XLIV. Kończy to projekt dowodu (76.2).

**Granica wyniku.** Kryterium dotyczy właśnie (76.1). W przypadku straty powyżej progu nowy kontakt może wystąpić gdzie indziej. Potrzebne są osobne oszacowania jego położenia. Próg nie daje jeszcze warunku koniecznego i wystarczającego dla dowolnych grup wag.
